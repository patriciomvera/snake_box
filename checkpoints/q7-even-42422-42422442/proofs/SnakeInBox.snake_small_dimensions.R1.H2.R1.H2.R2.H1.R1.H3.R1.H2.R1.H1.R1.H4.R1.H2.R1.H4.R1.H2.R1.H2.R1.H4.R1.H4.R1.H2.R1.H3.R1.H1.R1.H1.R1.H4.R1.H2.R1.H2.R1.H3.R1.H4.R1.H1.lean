import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s30356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 303139) (lf 7822320290746845429784) (lf 303139) (lf 303139)) (node (lf 8389091357) (lf 950340894362599432) (lf 8389091357) (lf 8389091357)) (node (lf 16040911015) (lf 8781505944386189901844) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869319544422404) (lf 810737553727979550) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716705222793) (lf 1135012667535654940) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111747322053) (lf 1044951123838697520) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007157) (lf 7010555475006696325162) (lf 2007157) (lf 2007157))) (node (node (lf 113809185431687) (lf 7379382255796850196496) (lf 113809185431687) (lf 113809185431687)) (node (lf 11142328842870677880846) (lf 9298086841542593069086) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 112713499443340) (lf 828755799051681800) (lf 112713499443340) (lf 112713499443340)) (node (lf 3178761) (lf 104460853051454) (lf 3178761) (lf 3178761))) (node (node (lf 7822230218758660702340) (lf 7600959357463881646096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 7527109350565335220276) (lf 134702591025301) (lf 134702591025301)) (node (lf 679963) (lf 1071957875780075532) (lf 679963) (lf 679963)) (lf 3309885))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 954849988058529820) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592315) (lf 1071933684510777356) (lf 4362592315) (lf 4362592315)) (node (lf 128108541313192) (lf 765702103854563364) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7379454313395251101828) (lf 107213927465004) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578930204834) (lf 6641584558137745408030) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893181639) (lf 116011228299326) (lf 13893181639) (lf 13893181639)) (node (lf 1135041812513980596) (lf 93465736773674) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 44533509398543) (lf 79173293146128) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416572945) (lf 837761898123837480) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465229) (lf 101164197216264) (lf 5436465229) (lf 5436465229)) (lf 3277077)) (node (node (lf 1253401) (lf 837753097467166744) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 7084387493895012302902) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241755165) (lf 747675610717143054) (lf 6241755165) (lf 6241755165)) (lf 3408201))) (node (node (node (lf 9463472261) (lf 89620398440472) (lf 9463472261) (lf 9463472261)) (node (lf 819747502366670982) (lf 900814488306286620) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8523341879) (lf 116010825973780) (lf 8523341879) (lf 8523341879)) (node (lf 8523735119) (lf 1071957877390688292) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624500363) (lf 900825483422728227) (lf 13624500363) (lf 13624500363)) (node (lf 3020201997) (lf 774706005782396958) (lf 3020201997) (lf 3020201997)) (node (lf 99135754527527676485861384) (lf 6493884492663606050824) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 206715971502168) (lf 855780693471903792) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 9731940489) (lf 9297915697060171284496) (lf 9731940489) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 810742499382820908) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632900) (lf 1044909887589253128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3490079)) (node (node (lf 1269787) (lf 6346436649659320827928) (lf 1269787) (lf 1269787)) (node (lf 106115288703145) (lf 9298023806540972556346) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892547) (lf 8781505941087655018510) (lf 1892547) (lf 1892547)) (lf 3490133))) (node (node (node (lf 10134560903) (lf 100066497314844) (lf 10134560903) (lf 10134560903)) (node (lf 10920940892388331913224) (lf 900819985864507420) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1581247) (lf 950367284655325222) (lf 1581247) (lf 1581247)) (node (lf 7315726385) (lf 792724801130463270) (lf 7315726385) (lf 7315726385))) (node (node (lf 112709673787525) (lf 954875284275494988) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485355) (lf 819742002056183838) (lf 7449485355) (lf 7449485355)) (node (lf 13893197963) (lf 6567779555349635563528) (lf 13893197963) (lf 13893197963)) (node (lf 16980590836) (lf 1098979476094484530) (lf 16980590836) (lf 16980590836))) (node (node (lf 46731190542357) (lf 6863008529720864587792) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187621) (lf 7822284272944942678060) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038938879508502) (lf 738667311950757900) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3260715)) (node (node (lf 10551960982613777399822) (lf 7527082313574408159256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001260109995) (lf 7822338327135587500096) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 8781397857995132813332) (lf 16443580645) (lf 16443580645)) (lf 3342701)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 9298113859841822457880) (lf 1351843) (lf 1351843)) (node (lf 4362444829) (lf 950367282642059272) (lf 4362444829) (lf 4362444829)) (node (lf 1908841) (lf 81371108868116) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370119) (lf 918841536971112478) (lf 110511187370119) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 954873077803057180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111478853765) (lf 116010826219570) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564565) (lf 792727000153718826) (lf 7852564565) (lf 7852564565))) (node (node (lf 711647915559436422) (lf 711647907975233552) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450033) (lf 6641602578033813061672) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 765686710691774472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 3178765) (lf 9003056047545201262654) (lf 3178765) (lf 3178765))) (node (node (lf 2080579607) (lf 9298077826646756917264) (lf 2080579607) (lf 2080579607)) (node (lf 1098979476296319124) (lf 7379562419573154644020) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608356753915930) (lf 882782500026875916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408193))) (node (node (node (lf 1597587) (lf 79169333723152) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 810740295393411100) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356211743) (lf 950350790370050062) (lf 35738356211743) (lf 35738356211743)) (node (lf 16846282987) (lf 792723699739787300) (lf 16846282987) (lf 16846282987))) (node (node (lf 1138699) (lf 98966986276916) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 1098994320709419076) (lf 13893165191) (lf 13893165191)) (node (lf 2023543) (lf 1071950177185398826) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 6715326490739862650896) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766697) (lf 7822284270745919422504) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465169) (lf 1098979473275912200) (lf 5436465169) (lf 5436465169)) (lf 3424537)) (node (node (lf 1261056275853262856) (lf 954846689523630104) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 100617327796375) (lf 7527136373262611120182) (lf 100617327796375) (lf 100617327796375)) (node (lf 778271) (lf 765690009226657806) (lf 778271) (lf 778271)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 878307490654584856) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1135001672419213340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015911309471) (lf 116008409726996) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407344877774) (lf 855774096402137124) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 24740957921293) (lf 918841539252813888) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 7379508364282998194206) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 630578721870413832) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523833451) (lf 8781532981377116962864) (lf 8523833451) (lf 8523833451))) (node (node (lf 792713258540826760) (lf 7822194185559232315408) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 102816485367955) (lf 7527091331768779194412) (lf 102816485367955) (lf 102816485367955)) (node (lf 134154714497220) (lf 828740406157099020) (lf 134154714497220) (lf 134154714497220)) (lf 3227941)) (node (node (lf 10671579283) (lf 9297915701458217795608) (lf 10671579283) (lf 10671579283)) (node (lf 833265998702641304) (lf 9298077849736501100602) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1925283) (lf 1044913186124136462) (lf 1925283) (lf 1925283)) (lf 3473751))) (node (node (node (lf 11208351879) (lf 105564055535644) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 100064014286876) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581233) (lf 950357389318963242) (lf 1581233) (lf 1581233)) (node (lf 1657385143260479536) (lf 1044936279760633894) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 918813498284261508) (lf 113262784921678) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259855) (lf 837756400565698590) (lf 4228259855) (lf 4228259855)) (node (lf 59928820162635) (lf 8560027915313891016712) (lf 59928820162635) (lf 59928820162635)) (node (lf 14093884494345342271550) (lf 1071961177267748926) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 83418980840614172431630340) (lf 819734305474789392) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3557072917) (lf 7822338316140471222316) (lf 3557072917) (lf 3557072917)) (node (lf 2023623) (lf 8560054939110678544396) (lf 2023623) (lf 2023623)) (lf 3457327)) (node (node (lf 12819095707) (lf 7084369463003828371480) (lf 12819095707) (lf 12819095707)) (node (lf 1126004372998013082) (lf 927847084810944576) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547813) (lf 828759098391920660) (lf 16443547813) (lf 16443547813)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 774706000279355420) (lf 1351717) (lf 1351717)) (node (lf 8389042205) (lf 950340894631034892) (lf 8389042205) (lf 8389042205)) (node (lf 7047028777) (lf 6567788577942053109796) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187370117) (lf 107212987940894) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034107016) (lf 954875276826345500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670172896167502018) (lf 116010422992946) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104664576213) (lf 101166479147050) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927828394321764486) (lf 819734300642738192) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288670225) (lf 7822194198753371848744) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 792708306576998408) (lf 113813078204559) (lf 113813078204559)) (node (lf 3326221) (lf 127550597431376) (lf 3326221) (lf 3326221))) (node (node (lf 10268893319) (lf 9298113855443775946768) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544503578646) (lf 9298023803242437673012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 1044912086612508684) (lf 2056395) (lf 2056395)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 864780748316999696) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 900812289282998300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956063) (lf 950367283044712462) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772246187) (lf 828760198977306660) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 1135014320695902262) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 6715389548831227346974) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 130856044576848) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577880247) (lf 801737497943359536) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389090457605750792) (lf 9297870661063897497616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318323159184) (lf 7822320299542938452008) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436416017) (lf 9002866866674037407752) (lf 5436416017) (lf 5436416017)) (lf 3375389)) (node (node (lf 101715094462613) (lf 6346391613663047041048) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 918834387998048310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 106994141370981130044981282) (lf 792711606990929934) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440975))) (node (node (node (lf 13221666949) (lf 1135014318682636312) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 864790088797028380) (lf 57727112241189) (lf 57727112241189)) (node (lf 105565935550622) (lf 950356289404665892) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040902862) (lf 90167201890340) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 954870336271843392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 9297969747952281223198) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 127556839325832) (lf 639585921125171208) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980598971) (lf 1098975073886928944) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 6862999522521609830416) (lf 10403094675) (lf 10403094675)) (node (lf 133603213631667) (lf 819749698637578284) (lf 133603213631667) (lf 133603213631667)) (node (lf 729159) (lf 6493920523659648335884) (lf 729159) (lf 729159)) (lf 3162407)) (node (node (lf 12550627467) (lf 6862963498122637312024) (lf 12550627467) (lf 12550627467)) (node (lf 4228341811) (lf 954865384040333370) (lf 4228341811) (lf 4228341811)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 113260637044764) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 927843783054671900) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630403) (lf 116009885892650) (lf 1630403) (lf 1630403)) (node (lf 1990771) (lf 9002866883166711824422) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 684626310076760080) (lf 1171471) (lf 1171471)) (node (lf 2886000655) (lf 7822284265248361283614) (lf 2886000655) (lf 2886000655)) (node (lf 59928820162573) (lf 6494001586253917896712) (lf 59928820162573) (lf 59928820162573)) (node (lf 3162371) (lf 12348915792) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283283) (lf 837748703984304144) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740197) (lf 954857687458938924) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385289) (lf 792710505600253964) (lf 5973385289) (lf 5973385289)) (lf 3277107)) (node (node (lf 855771350710796430) (lf 9297996766251510611992) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362559533) (lf 7822338331533634011208) (lf 4362559533) (lf 4362559533)) (node (lf 7449927719) (lf 828760197903564820) (lf 7449927719) (lf 7449927719)) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 864777994168942620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658900732827557789724) (lf 116010825908236) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 128108541542600) (lf 6494019616045590200356) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 110512261177481) (lf 878307491996762156) (lf 110512261177481) (lf 110512261177481)) (node (lf 102815948431499) (lf 1135023662652096540) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670172895966150788) (lf 127557510299752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104664461493) (lf 855777394937020458) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26939175854093) (lf 918813493921284112) (lf 26939175854093) (lf 26939175854093)) (node (lf 401425) (lf 9297978760649094119464) (lf 401425) (lf 401425)) (node (lf 130855776895118) (lf 828760197098258440) (lf 130855776895118) (lf 130855776895118)) (node (lf 3457297) (lf 134148204101712) (lf 3457297) (lf 3457297))) (node (node (lf 10671546503) (lf 756688302966538264) (lf 10671546503) (lf 10671546503)) (node (lf 101717107957911) (lf 927840487741177908) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 666610815545278478) (lf 6241820749) (lf 6241820749)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 954870333050617872) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 810742494416699420) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228341791) (lf 950350790772703252) (lf 4228341791) (lf 4228341791)) (node (lf 7315497005) (lf 9002812838871671652388) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 954870335869190202) (lf 10403045515) (lf 10403045515)) (node (lf 3288703013) (lf 7527046288075924013086) (lf 3288703013) (lf 3288703013)) (node (lf 99135754527527676485877828) (lf 1099005866588143720) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 206716105818216) (lf 101166881800240) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 97316511015053) (lf 6862945479326081286160) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 6715425585324827770924) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1044909887320621064) (lf 1990867) (lf 1990867)) (lf 3359007)) (node (node (lf 12416393365) (lf 7084261376612771282968) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 7379562422871689527354) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876163) (lf 101164600098830) (lf 1876163) (lf 1876163)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 92369915805724) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 1135006070465789980) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691389105) (lf 950352991003951142) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449944145) (lf 1071946878650515492) (lf 7449944145) (lf 7449944145))) (node (node (lf 95117487743115) (lf 107215269642304) (lf 95117487743115) (lf 95117487743115)) (node (lf 96768634421388) (lf 7527091324072197799966) (lf 96768634421388) (lf 96768634421388)) (node (lf 13893214411) (lf 8781316786604770230280) (lf 13893214411) (lf 13893214411)) (node (lf 2072701) (lf 1071953475720282160) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 7600869285471334072336) (lf 12013756563) (lf 12013756563)) (node (lf 8929043885775664726162) (lf 837764097147093036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 679959) (lf 6493992581253686394892) (lf 679959) (lf 679959)) (lf 3457321)) (node (node (lf 10478164980977407000588) (lf 774702707247513624) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911276699) (lf 7822320312737077985344) (lf 105015911276699) (lf 105015911276699)) (node (lf 7315693605) (lf 738671708118220820) (lf 7315693605) (lf 7315693605)) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 138549404860444) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289445) (lf 900825483422728220) (lf 128104984289445) (lf 128104984289445)) (node (lf 46734412128261) (lf 950357389721616432) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443662515) (lf 8781695105466144456742) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301854223) (lf 6641512492847125954576) (lf 5301854223) (lf 5301854223)) (node (lf 4228177935) (lf 7822338308443889827870) (lf 4228177935) (lf 4228177935)) (node (lf 112713566560397) (lf 8560036922513145774088) (lf 112713566560397) (lf 112713566560397)) (node (lf 3318163) (lf 130854232637548) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283269) (lf 7822284257551779889168) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573477) (lf 9297978767246163886132) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973286937) (lf 9002803818478277361676) (lf 5973286937) (lf 5973286937)) (lf 3424567)) (node (node (lf 1253521) (lf 7600923333064909127704) (lf 1253521) (lf 1253521)) (node (lf 3959857181) (lf 1135019264740130892) (lf 3959857181) (lf 3959857181)) (node (lf 15638257863) (lf 9002812830075578630164) (lf 15638257863) (lf 15638257863)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 319523) (lf 9298059816646293913624) (lf 319523) (lf 319523)) (node (lf 4362510381) (lf 950352988990685192) (lf 4362510381) (lf 4362510381)) (node (lf 16577781927) (lf 8781532965983954173972) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454791) (lf 864780749256523806) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521225897) (lf 105561572507676) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907840344261) (lf 116010288775216) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852679253) (lf 7231916403891613597738) (lf 7852679253) (lf 7852679253))) (node (node (lf 113810124972175) (lf 7822104113566684741648) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328850567661961230) (lf 9298113863140357341214) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 13758922892) (lf 7231889363602151653384) (lf 13758922892) (lf 13758922892)) (node (lf 3211529) (lf 1071961172301447230) (lf 3211529) (lf 3211529))) (node (node (lf 954862087049461892) (lf 7822320286348798918672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 7822257255745224917044) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007691) (lf 855760900383555596) (lf 1007691) (lf 1007691)) (lf 3326269))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 125906229469349) (lf 1134993975837704220) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244511) (lf 1071972719187050508) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108407095464) (lf 828759099465662500) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7379454317793297612932) (lf 837768497676632116) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053936882281627786) (lf 6715371534432717832222) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503794375) (lf 1071972722542493758) (lf 15503794375) (lf 15503794375)) (node (lf 1135041812513849524) (lf 1071950177185169450) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 26939175837705) (lf 6198817656675055681552) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477609) (lf 7379562412976084877352) (lf 4362477609) (lf 4362477609)) (node (lf 44535523155985) (lf 1044936277747367944) (lf 44535523155985) (lf 44535523155985)) (lf 3293461)) (node (node (lf 1261021641035644936) (lf 864774695634042904) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015642841255) (lf 9297996782744185028662) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389369885) (lf 8781397854696597929998) (lf 8389369885) (lf 8389369885)) (lf 3424585))) (node (node (node (lf 10000343173) (lf 107212584484888) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981128999074) (lf 918828887084204060) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216672799) (lf 950367283447365652) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040495) (lf 1098979475154960420) (lf 1040495) (lf 1040495))) (node (node (lf 7453250302387237781643) (lf 900825489529700416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234853) (lf 6715425577628246376478) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147973) (lf 828739306377019400) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056315) (lf 8781505959779352690736) (lf 2056315) (lf 2056315))) (node (node (lf 97316510998665) (lf 756683910691487760) (lf 97316510998665) (lf 97316510998665)) (node (lf 102816619602099) (lf 6863008545114027376684) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762089264516544363790356) (lf 8781695088973470040072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3522847)) (node (node (lf 2080612379) (lf 6715371531134182948888) (lf 2080612379) (lf 2080612379)) (node (lf 101716973658265) (lf 864793391492759610) (lf 101716973658265) (lf 101716973658265)) (node (lf 1892515) (lf 1044913185855504398) (lf 1892515) (lf 1892515)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 107214597963804) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824421) (lf 918834384642424860) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953526449) (lf 116009617686566) (lf 12953526449) (lf 12953526449)) (node (lf 7315529777) (lf 8781442903887011250214) (lf 7315529777) (lf 7315529777))) (node (node (lf 112711552868493) (lf 1135019269370642508) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259879) (lf 7084387480700872769566) (lf 4228259879) (lf 4228259879)) (node (lf 15772246155) (lf 828752500516749320) (lf 15772246155) (lf 15772246155)) (node (lf 14093884496544902529118) (lf 8560145031993947045938) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801155093) (lf 7084369458605781860368) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 864785694911365164) (lf 3557187605) (lf 3557187605)) (node (lf 1728711) (lf 747674509326467084) (lf 1728711) (lf 1728711)) (lf 3326251)) (node (node (lf 10551960982613777367054) (lf 9297969744653746339864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 855786745484361882) (lf 9298077853035035983936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241477) (lf 6494019607249497178132) (lf 15638241477) (lf 15638241477)) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 1368227) (lf 954846692342661144) (lf 1368227) (lf 1368227)) (node (lf 8389140525) (lf 116007604191240) (lf 8389140525) (lf 8389140525)) (node (lf 860261) (lf 1071938082557263892) (lf 860261) (lf 860261))) (node (node (lf 110512261111943) (lf 927848736225869854) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034123428) (lf 1135017065582231580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377247941) (lf 950367285460631602) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852433461) (lf 8781442906086034505770) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600770206283894702214) (lf 756683904920027152) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477613) (lf 6715389554328785485864) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465358) (lf 8781415865796572561416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 3244301) (lf 1071961172301676606) (lf 3244301) (lf 3244301))) (node (node (lf 3691192343) (lf 918813497277120528) (lf 3691192343) (lf 3691192343)) (node (lf 1098977826827436180) (lf 7527136372163099492404) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 1044912086343876620) (lf 1728715) (lf 1728715)) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 107212047613968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 819747494782369820) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 69823350956087) (lf 950352989393338382) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040943819) (lf 8560081973902582349860) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 107214464335924) (lf 1006739467) (lf 1006739467)) (node (lf 3288703019) (lf 9297915704756752678942) (lf 3288703019) (lf 3288703019)) (node (lf 15503777927) (lf 127557509644368) (lf 15503777927) (lf 15503777927)) (node (lf 1040503) (lf 1098971775352274986) (lf 1040503) (lf 1040503))) (node (node (lf 10035244958226898321416) (lf 6862900443329807499280) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318390276241) (lf 9298023796645367906344) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436448841) (lf 7231979435594699227144) (lf 5436448841) (lf 5436448841)) (lf 3473689)) (node (node (lf 1261056275853246472) (lf 1134990677302804504) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 7010591510958326464662) (lf 7600923349557583544374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 828759097989267470) (lf 843877) (lf 843877)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 900827138058944536) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 94566456066076) (lf 1384489) (lf 1384489)) (node (lf 864796144299327646) (lf 1071972719723921428) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040935654) (lf 9002866882067200196644) (lf 16040935654) (lf 16040935654))) (node (node (lf 42333143965709) (lf 927847087293972544) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292621) (lf 7527082316872943042590) (lf 97318390292621) (lf 97318390292621)) (node (lf 127556839325892) (lf 8781280757807751200776) (lf 127556839325892) (lf 127556839325892)) (node (lf 8523833403) (lf 1044931877553176624) (lf 8523833403) (lf 8523833403))) (node (node (lf 1204243) (lf 9297933711458680799248) (lf 1204243) (lf 1204243)) (node (lf 133603213615283) (lf 7600878308063751618604) (lf 133603213615283) (lf 133603213615283)) (node (lf 117112082825364) (lf 639588118269378572) (lf 117112082825364) (lf 117112082825364)) (lf 3260709)) (node (node (lf 10671579275) (lf 756688308737998872) (lf 10671579275) (lf 10671579275)) (node (lf 864792845495894168) (lf 918836587021303866) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990851) (lf 8781695092272004923406) (lf 1990851) (lf 1990851)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 107215269134364) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222823) (lf 864793387331960860) (lf 101716705222823) (lf 101716705222823)) (node (lf 565315) (lf 116010826154026) (lf 565315) (lf 565315)) (node (lf 1657385143260282928) (lf 1071957877524906022) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 918828891648401546) (lf 1135023667417153620) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600049) (lf 7379562407478526738462) (lf 7449600049) (lf 7449600049)) (node (lf 42336231399437) (lf 738665112927502344) (lf 42336231399437) (lf 42336231399437)) (node (lf 115457101795695841518534718) (lf 107764488208452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 83418980840616371454885892) (lf 7084387473004291375120) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7852171301) (lf 918828890439909420) (lf 7852171301) (lf 7852171301)) (node (lf 1630359) (lf 765688909715030028) (lf 1630359) (lf 1630359)) (lf 3162419)) (node (node (lf 10671546511) (lf 9297978751853001097240) (lf 10671546511) (lf 10671546511)) (node (lf 1126002723126591642) (lf 9298113881832055013440) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369543845) (lf 792714903646765076) (lf 15369543845) (lf 15369543845)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 810734797835190300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8388976669) (lf 950352989259120652) (lf 8388976669) (lf 8388976669)) (node (lf 7047028777) (lf 828753601907441700) (lf 7047028777) (lf 7047028777))) (node (node (lf 110512261111941) (lf 774711505823563816) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400875) (lf 1135019264605519900) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 1098994319501459506) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104664576181) (lf 1071957877793341482) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927828394254614662) (lf 837748699420655632) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 401449) (lf 9297933724652820332584) (lf 401449) (lf 401449)) (node (lf 131405532717199) (lf 8560081958509419560968) (lf 131405532717199) (lf 131405532717199)) (node (lf 3375377) (lf 1071984262045827152) (lf 3375377) (lf 3375377))) (node (node (lf 12282175639) (lf 954842294296150032) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503480342) (lf 864790092957876276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1663131) (lf 8781695091172493295628) (lf 1663131) (lf 1663131)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 878307490117713936) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 918826688060915740) (lf 1368103) (lf 1368103)) (node (lf 4228341815) (lf 1044951121556996110) (lf 4228341815) (lf 4228341815)) (node (lf 1126030764498567338) (lf 7010564478907416199204) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10403029131) (lf 107214598553654) (lf 10403029131) (lf 10403029131)) (node (lf 3020251149) (lf 6862963501421172195358) (lf 3020251149) (lf 3020251149)) (node (lf 44535120437257) (lf 134154579509328) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781943) (lf 855785096081817648) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389090457605734408) (lf 711647914417700880) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995944592) (lf 9298059825442386935848) (lf 105564995944592) (lf 105564995944592)) (node (lf 696403) (lf 882780299124572168) (lf 696403) (lf 696403)) (lf 3391773)) (node (node (lf 10268893321) (lf 6641539518842936737816) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 9298113876334496874550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 8781442890692871716878) (lf 1892581) (lf 1892581)) (lf 3457359))) (node (node (node (lf 13221798021) (lf 107212585287704) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 900818886352863260) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 950363985986175012) (lf 1581121) (lf 1581121)) (node (lf 7449976937) (lf 1071946878650286116) (lf 7449976937) (lf 7449976937))) (node (node (lf 81000834017453136398098442) (lf 1135012670153392192) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768634470564) (lf 810734802801426462) (lf 96768634470564) (lf 96768634470564)) (node (lf 127556839309448) (lf 8781289765007005958152) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846315707) (lf 1044931877821808688) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 7084360451406527102992) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 7084387488397454164012) (lf 133603213598867) (lf 133603213598867)) (node (lf 974937) (lf 666609716033650700) (lf 974937) (lf 974937)) (lf 3211559)) (node (node (lf 837756402512576650) (lf 7084324427007554584600) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341803) (lf 1135009369135480890) (lf 4228341803) (lf 4228341803)) (node (lf 7047258149) (lf 6567779561946705330196) (lf 7047258149) (lf 7047258149)) (lf 3514795))) (node (node (node (lf 1122313) (lf 113262784528412) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 954865381221548060) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663171) (lf 1044951123436044330) (lf 1663171) (lf 1663171)) (node (lf 7852679219) (lf 1044926379995037734) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080514063) (lf 5829855753602429288464) (lf 2080514063) (lf 2080514063)) (node (lf 7449436199) (lf 9298023791147809767454) (lf 7449436199) (lf 7449436199)) (node (lf 59928551661581) (lf 6567788562548890320904) (lf 59928551661581) (lf 59928551661581)) (node (lf 3187075) (lf 130854232637520) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190661) (lf 7379562399781945344016) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 1135001672554086444) (lf 101716973740181) (lf 101716973740181)) (node (lf 729173) (lf 8560081960708442816524) (lf 729173) (lf 729173)) (lf 3309875)) (node (node (lf 1302681) (lf 837753102030815256) (lf 1302681) (lf 1302681)) (node (lf 4362559517) (lf 9298077857433082495048) (lf 4362559517) (lf 4362559517)) (node (lf 108203214782563847118569510) (lf 7010564470111323176980) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 900806791724777500) (lf 99517413531813) (lf 99517413531813)) (node (lf 11658900736126092673052) (lf 950367282910494732) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 128108541542568) (lf 828755800930730020) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 110512261243017) (lf 1135001675037114412) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167038635) (lf 116556688949276) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630279) (lf 14161477740) (lf 1630279) (lf 1630279)) (node (lf 139104664330421) (lf 8781505956480817807402) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898509) (lf 927820693310242832) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288703017) (lf 819747499614322728) (lf 3288703017) (lf 3288703017)) (node (lf 130855776862350) (lf 801715505831755784) (lf 130855776862350) (lf 130855776862350)) (node (lf 3490065) (lf 1071984262045859944) (lf 3490065) (lf 3490065))) (node (node (lf 12282224791) (lf 774702701744455704) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669491) (lf 9298113875234985246772) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 8559955861018387841038) (lf 8389369941) (lf 8389369941)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 1135014318145765392) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 819749693805658140) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341883) (lf 950352989795991572) (lf 8523341883) (lf 8523341883)) (node (lf 68726792233005) (lf 101166076264484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 1135014320964337722) (lf 11476787339) (lf 11476787339)) (node (lf 3288702989) (lf 7600833264370896437278) (lf 3288702989) (lf 3288702989)) (node (lf 99135164195684672269221896) (lf 130856044576876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 206716105818200) (lf 1071957878195994672) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 9731956873) (lf 7084306408210998558736) (lf 9731956873) (lf 9731956873)) (node (lf 92484965266054652776169490) (lf 6862999537914772619308) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728659) (lf 74774039101448) (lf 1728659) (lf 1728659)) (lf 3408159)) (node (node (lf 101715094446217) (lf 7822131139562495524888) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 7527136375461634375738) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876131) (lf 1071957875914293262) (lf 1876131) (lf 1876131)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 94568939094044) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128485) (lf 98964502642716) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575609) (lf 950357389050527782) (lf 12953575609) (lf 12953575609)) (node (lf 7449944113) (lf 828759099599880230) (lf 7449944113) (lf 7449944113))) (node (node (lf 112709673787531) (lf 954873085252239432) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288686631) (lf 7600878300367170224158) (lf 3288686631) (lf 3288686631)) (node (lf 15772262603) (lf 6125057697579801018376) (lf 15772262603) (lf 15772262603)) (node (lf 8389566573) (lf 1098975073887158320) (lf 8389566573) (lf 8389566573))) (node (node (lf 7748434236364146507923) (lf 7822230214356251344912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061900174174208146) (lf 7379562415175108132908) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974919) (lf 828752500785184780) (lf 974919) (lf 974919)) (lf 3522857)) (node (node (lf 1302559) (lf 6862999526919656341528) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 9298059838636526469184) (lf 105015911211163) (lf 105015911211163)) (node (lf 7852564549) (lf 8560027921910960783380) (lf 7852564549) (lf 7852564549)) (lf 3195245))) (node (node (node (lf 40134926016521) (lf 138551552344092) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168319113) (lf 918839882200645660) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681079912863791333380) (lf 116010826203184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577880243) (lf 1071947978162143270) (lf 16577880243) (lf 16577880243))) (node (node (lf 87420906365067) (lf 6715299469142098378768) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449600039) (lf 9298077834343338311710) (lf 7449600039) (lf 7449600039)) (node (lf 13758972100) (lf 747672312182259720) (lf 13758972100) (lf 13758972100)) (node (lf 3350935) (lf 882809985938522174) (lf 3350935) (lf 3350935))) (node (node (lf 810731505810817156) (lf 9298023783451228373008) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573461) (lf 819754096684089396) (lf 134702322573461) (lf 134702322573461)) (node (lf 729113) (lf 882806691430170636) (lf 729113) (lf 729113)) (lf 3506487)) (node (node (lf 1581209) (lf 7822284261949826400280) (lf 1581209) (lf 1581209)) (node (lf 8389091381) (lf 954876379156611150) (lf 8389091381) (lf 8389091381)) (node (lf 15638257831) (lf 101165002522644) (lf 15638257831) (lf 15638257831)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 352291) (lf 7822338305145354944536) (lf 352291) (lf 352291)) (node (lf 4362510365) (lf 116010825875464) (lf 4362510365) (lf 4362510365)) (node (lf 15503777959) (lf 9002893894868871446548) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499207) (lf 878307491057238046) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289417) (lf 918844280247222300) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713432342661) (lf 1071972721602969648) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389566549) (lf 792726998274670634) (lf 8389566549) (lf 8389566549))) (node (node (lf 113810124955787) (lf 9297843639466133225488) (lf 113810124955787) (lf 113810124955787)) (node (lf 11142328850567661928462) (lf 954849990877544478) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1695823) (lf 765686708812726280) (lf 1695823) (lf 1695823)) (node (lf 3227913) (lf 1044939574403203134) (lf 3227913) (lf 3227913))) (node (node (lf 954862087250813060) (lf 9298059812248247402512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 828761849185206420) (lf 9297996781644673400884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 614427) (lf 8781505939988143390732) (lf 614427) (lf 614427)) (lf 3350935))) (node (node (node (lf 1597579) (lf 878285499884830736) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 86869874556956) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823350956091) (lf 1098994316951322636) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925227) (lf 7010555471708161441828) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793767399558) (lf 864790095440904244) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 6862945487022662680606) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512007) (lf 116011630723140) (lf 13490512007) (lf 13490512007)) (node (lf 1103514964915290292) (lf 1044928579286925354) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 44531361882121) (lf 6346391609265000529936) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288670225) (lf 7527136365566029725736) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 101164197445640) (lf 5436465225) (lf 5436465225)) (lf 3375385)) (node (node (lf 10330573011789929414664) (lf 918817891967795224) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642841239) (lf 837769594705231926) (lf 105015642841239) (lf 105015642841239)) (node (lf 778319) (lf 6494019603950962294798) (lf 778319) (lf 778319)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 878304192119652376) (lf 11074084997) (lf 11074084997)) (node (lf 1035920284480454790) (lf 927836086473162780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8523341855) (lf 116008409497620) (lf 8523341855) (lf 8523341855)) (node (lf 909391) (lf 855774094523088932) (lf 909391) (lf 909391))) (node (node (lf 1155085) (lf 900825483422752832) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 6862999530218191224862) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 7231754255613330292744) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523849851) (lf 9002866888664269963312) (lf 8523849851) (lf 8523849851))) (node (node (lf 11879456909) (lf 6715389541134645952528) (lf 11879456909) (lf 11879456909)) (node (lf 100617462112403) (lf 7084369473998944649260) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632852) (lf 1071931485487726600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178789)) (node (node (lf 3959660571) (lf 7084306412609045069848) (lf 3959660571) (lf 3959660571)) (node (lf 864792845495992488) (lf 9298059835337991585850) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990891) (lf 1071934784022380558) (lf 1990891) (lf 1990891)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 102265520603164) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 954863182198259740) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953526449) (lf 1098994318696153126) (lf 12953526449) (lf 12953526449)) (node (lf 7047094321) (lf 855785095410728998) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552835717) (lf 954876383787122766) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288653839) (lf 7822257243650597011486) (lf 3288653839) (lf 3288653839)) (node (lf 8634004080183119200394) (lf 7231862342004387381256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 14093884496544902398014) (lf 1071954575231909938) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46732801187861) (lf 7822239221555506102288) (lf 46732801187861) (lf 46732801187861)) (node (lf 7852171315) (lf 7822320301741961707564) (lf 7852171315) (lf 7852171315)) (node (lf 2023635) (lf 6494019602851450667020) (lf 2023635) (lf 2023635)) (lf 3359023)) (node (node (lf 10671579287) (lf 810731504266543128) (lf 10671579287) (lf 10671579287)) (node (lf 1126004372998078634) (lf 918839885556187200) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241445) (lf 8560054943508725055508) (lf 15638241445) (lf 15638241445)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1134990677437808664) (lf 1400995) (lf 1400995)) (node (lf 8389140509) (lf 116007604420616) (lf 8389140509) (lf 8389140509)) (node (lf 860233) (lf 8781695095570539806740) (lf 860233) (lf 860233))) (node (node (lf 110510650499205) (lf 1135014319085289502) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118005452542083208) (lf 109959619084316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111747289221) (lf 116010422763570) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727329169461) (lf 9002803834970951778346) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927820697673220230) (lf 774698303697944592) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 401453) (lf 6862963506918730334248) (lf 401453) (lf 401453)) (node (lf 100949364644900102929432590) (lf 6567833598545164107784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 3260685) (lf 107759387934788) (lf 3260685) (lf 3260685))) (node (node (lf 3691241495) (lf 7822347307946563190800) (lf 3691241495) (lf 3691241495)) (node (lf 1098979476296204436) (lf 7600923348458071916596) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2056403) (lf 76973062357004) (lf 2056403) (lf 2056403)) (lf 3473729))) (node (node (node (lf 1089541) (lf 878288798419763216) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 837761893560287260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 116010825924622) (lf 4362592287) (lf 4362592287)) (node (lf 16040943787) (lf 792723701618835492) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 864791194952532022) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 756691607272882206) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 14160855120) (lf 1646665) (lf 1646665)) (node (lf 974903) (lf 828760199782613040) (lf 974903) (lf 974903))) (node (node (lf 10035389073414974177288) (lf 7084261372214724771856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 864788446778294416) (lf 864783495888109608) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535388905489) (lf 855758701360300040) (lf 44535388905489) (lf 44535388905489)) (lf 3490073)) (node (node (lf 10268893333) (lf 83571339657240) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 7822284278442500816950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 7010555459613533536270) (lf 942181) (lf 942181)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 927848735823216664) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 819754091852234780) (lf 26940786663461) (lf 26940786663461)) (node (lf 105565935583414) (lf 1098994317488193556) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407344877774) (lf 882795694166409252) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 42334217707533) (lf 927848738507571264) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 7600869293167915466782) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514207752328) (lf 6493893499862860808200) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980599027) (lf 96764271657008) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 774698309201002512) (lf 3422724115) (lf 3422724115)) (node (lf 133602810945683) (lf 7822239236948668891180) (lf 133602810945683) (lf 133602810945683)) (node (lf 134154714497172) (lf 639588120148426764) (lf 134154714497172) (lf 134154714497172)) (lf 3309861)) (node (node (lf 12550660251) (lf 6641602569237720039448) (lf 12550660251) (lf 12550660251)) (node (lf 864792845361676440) (lf 927843786276061242) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1990819) (lf 1071934784022609934) (lf 1990819) (lf 1990819)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 109962102112284) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824393) (lf 900822184887795740) (lf 97318121824393) (lf 97318121824393)) (node (lf 581699) (lf 950363986388828202) (lf 581699) (lf 581699)) (node (lf 1657385142991847472) (lf 855775195913764902) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 918828891447050372) (lf 116561319805012) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449485327) (lf 7527136360068471586846) (lf 7449485327) (lf 7449485327)) (node (lf 59928820162629) (lf 8781388844198808289288) (lf 59928820162629) (lf 59928820162629)) (node (lf 2072769) (lf 107764488437828) (lf 2072769) (lf 2072769))) (node (node (lf 99516071190675) (lf 7822257235954015617040) (lf 99516071190675) (lf 99516071190675)) (node (lf 7852171285) (lf 927836089694666796) (lf 7852171285) (lf 7852171285)) (node (lf 2023575) (lf 828759097855049740) (lf 2023575) (lf 2023575)) (lf 3195187)) (node (node (lf 12819095695) (lf 819738703521300504) (lf 12819095695) (lf 12819095695)) (node (lf 9224227823600260169882) (lf 954868682575216704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 792714905525813268) (lf 1892455) (lf 1892455)) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 819741997224149020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11658630516849915559964) (lf 950356287794053132) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 128108608430249) (lf 8560036937906308562980) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 92919001391241) (lf 864783498371137576) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959791659) (lf 112158642372636) (lf 3959791659) (lf 3959791659)) (node (lf 8412634141899923931268) (lf 116011631575108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706483601589) (lf 855777393057972266) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1187857) (lf 864770297587531792) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 774711503340535848) (lf 4362477585) (lf 4362477585)) (node (lf 130855776895174) (lf 792708308456046600) (lf 130855776895174) (lf 130855776895174)) (node (lf 3408145) (lf 1099005860212703312) (lf 3408145) (lf 3408145))) (node (node (lf 10671546515) (lf 1134986279391297552) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091763) (lf 900818889976905780) (lf 105015777091763) (lf 105015777091763)) (node (lf 2056347) (lf 1071933684510982156) (lf 2056347) (lf 2056347)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 900827137522073616) (lf 1409392645) (lf 1409392645)) (node (lf 3691323431) (lf 1134999473395925020) (lf 3691323431) (lf 3691323431)) (node (lf 34638576148511) (lf 116008007073806) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389501005) (lf 801730898994544676) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 864793393975787578) (lf 11476770955) (lf 11476770955)) (node (lf 7315234859) (lf 7084324430306089467934) (lf 7315234859) (lf 7315234859)) (node (lf 57729259970569) (lf 127557509677160) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805928259766) (lf 101166881570864) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 79724190736521) (lf 6346436645261274316816) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995911824) (lf 9298077839840896450600) (lf 105564995911824) (lf 105564995911824)) (node (lf 1745107) (lf 882780301003620360) (lf 1745107) (lf 1745107)) (lf 3440925)) (node (node (lf 12416393367) (lf 6715326495137909162008) (lf 12416393367) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 954863185017077814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 855785093800116238) (lf 1925349) (lf 1925349)) (lf 3490127))) (node (node (node (lf 7231862348606289805445) (lf 89620801110044) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 918833285130780700) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592305) (lf 116009483239460) (lf 4362592305) (lf 4362592305)) (node (lf 7449976913) (lf 1044925280752042020) (lf 7449976913) (lf 7449976913))) (node (node (lf 81000834017453136196747268) (lf 1135014321366990912) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96768634470540) (lf 6863008537417445982238) (lf 96768634470540) (lf 96768634470540)) (node (lf 1663051) (lf 828743704423596040) (lf 1663051) (lf 1663051)) (node (lf 16846250171) (lf 8781695110963702595632) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403111059) (lf 7379508356586416799760) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 7822257251347178405932) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729111) (lf 666609717912698892) (lf 729111) (lf 729111)) (lf 3227943)) (node (node (lf 1946329101) (lf 7822194189957278826520) (lf 1946329101) (lf 1946329101)) (node (lf 3959840811) (lf 7527172407557188288576) (lf 3959840811) (lf 3959840811)) (node (lf 7852630117) (lf 828752501322055700) (lf 7852630117) (lf 7852630117)) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 116559171977244) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716705222821) (lf 1135009369000722460) (lf 101716705222821) (lf 101716705222821)) (node (lf 1613893) (lf 116009886122026) (lf 1613893) (lf 1613893)) (node (lf 16577896691) (lf 1071947978161913894) (lf 16577896691) (lf 16577896691))) (node (node (lf 43432789811215) (lf 6198790635077291409424) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228210703) (lf 864777998329970718) (lf 4228210703) (lf 4228210703)) (node (lf 100344237589254090412032012) (lf 828753600028393480) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 3252619) (lf 127555697737832) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235077) (lf 7527136352371890192400) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025331) (lf 6863008549512073887796) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973385241) (lf 792710507479302156) (lf 5973385241) (lf 5973385241)) (lf 3326259)) (node (node (lf 1302673) (lf 7379562404179991855128) (lf 1302673) (lf 1302673)) (node (lf 8389140539) (lf 9298113888429124780108) (lf 8389140539) (lf 8389140539)) (node (lf 16040927463) (lf 801722102901522452) (lf 16040927463) (lf 16040927463)) (lf 3309941)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 918821190502694940) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 116007872626700) (lf 1564735) (lf 1564735)) (node (lf 1049465172316979368) (lf 7231889378995314442276) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6198790635083801870468) (lf 1135014320024813612) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167022219) (lf 138546921832476) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302198343) (lf 134154580066420) (lf 5302198343) (lf 5302198343)) (node (lf 134705544077493) (lf 8560172049193664806954) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 26939175854089) (lf 954842291477118992) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477613) (lf 7084387486198430908456) (lf 4362477613) (lf 4362477613)) (node (lf 1071970524325265550) (lf 801715507710803976) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3522833)) (node (node (lf 12282159239) (lf 810731499300290584) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091751) (lf 954862085505450036) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820701) (lf 8781388847497343172622) (lf 6241820701) (lf 6241820701)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 89619862372368) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 837764092583575580) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823216705567) (lf 950356288330924052) (lf 69823216705567) (lf 69823216705567)) (node (lf 110016824868412175078228012) (lf 1044936279626416164) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624270987) (lf 102265521160250) (lf 13624270987) (lf 13624270987)) (node (lf 7315267629) (lf 7822194193255813709854) (lf 7315267629) (lf 7315267629)) (node (lf 99135754527523827993837576) (lf 134154579509356) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1693418338862825560) (lf 855780691592855600) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 97316511015049) (lf 7527028265980833103888) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031319406406334308386) (lf 7084360466799689891884) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1744981) (lf 1071931485487497224) (lf 1744981) (lf 1744981)) (lf 3440927)) (node (node (lf 12416393353) (lf 9297870665461944008728) (lf 12416393353) (lf 12416393353)) (node (lf 106115288719513) (lf 7600923351756606799930) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 855761999895183374) (lf 1925351) (lf 1925351)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 107213926793244) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 837769590141796380) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575601) (lf 116010826121254) (lf 12953575601) (lf 12953575601)) (node (lf 7449747505) (lf 792724799251415078) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552835723) (lf 1135017070347386952) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259883) (lf 7822239229252087496734) (lf 4228259883) (lf 4228259883)) (node (lf 13758980235) (lf 6272631650169745866760) (lf 13758980235) (lf 13758980235)) (node (lf 14020088513050675347548) (lf 101167016017970) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1220629) (lf 9297969740255699828752) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7527136367765052981292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 738667310071709708) (lf 581655) (lf 581655)) (lf 3162411)) (node (node (lf 10551960965571011592206) (lf 7084360455804573614104) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528610987) (lf 900825487046672448) (lf 138001528610987) (lf 138001528610987)) (node (lf 7852564517) (lf 9002749779680795328532) (lf 7852564517) (lf 7852564517)) (lf 3244397))) (node (node (node (lf 40134926082057) (lf 10939777052) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 927847081589604380) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115941660810297348) (lf 950367285326413872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846315699) (lf 6567833617236861780010) (lf 16846315699) (lf 16846315699))) (node (node (lf 113809185431691) (lf 6862873421732043227152) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449403407) (lf 918821193858514974) (lf 7449403407) (lf 7449403407)) (node (lf 112713499443340) (lf 8781397851398063046664) (lf 112713499443340) (lf 112713499443340)) (node (lf 3514795) (lf 8560172060188781084734) (lf 3514795) (lf 3514795))) (node (node (lf 954846693886673028) (lf 864770301748576272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973625493) (lf 7084387492795500675124) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007709) (lf 101164465651724) (lf 1007709) (lf 1007709)) (lf 3178813)) (node (node (lf 1581201) (lf 9298023787849274884120) (lf 1581201) (lf 1581201)) (node (lf 3959791645) (lf 1135020364251758670) (lf 3959791645) (lf 3959791645)) (node (lf 16577847527) (lf 1098979474081218580) (lf 16577847527) (lf 16577847527)) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3539321) (lf 90119) (lf 90119)) (node (lf 417827) (lf 918817895323631640) (lf 417827) (lf 417827)) (node (lf 8389140533) (lf 950363984107126792) (lf 8389140533) (lf 8389140533)) (node (lf 9076870068535266164902) (lf 1044916484390387732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325703) (lf 900827138461597726) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 927851479636181020) (lf 128105521160329) (lf 128105521160329)) (node (lf 125908377215173) (lf 1098994319367241776) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389566517) (lf 8560081977201117233194) (lf 8389566517) (lf 8389566517))) (node (node (lf 113810124955783) (lf 684626316653428752) (lf 113810124955783) (lf 113810124955783)) (node (lf 11142328850567259275278) (lf 1134993975972691998) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 100949364644900102929465414) (lf 8560054936911655288840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 3293449) (lf 8781695118660283990078) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 7600977371862391160848) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319140) (lf 837768495193604148) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1007643) (lf 882782498147827724) (lf 1007643) (lf 1007643)) (lf 3375425))) (node (node (node (lf 1335443) (lf 89619861569552) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 774711497837576220) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 950340894765252622) (lf 4362592311) (lf 4362592311)) (node (lf 7315742763) (lf 7231916400593078714404) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793767399556) (lf 918841538447507508) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1053944578863022218) (lf 7084306415907579953182) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503843527) (lf 116011630952516) (lf 15503843527) (lf 15503843527)) (node (lf 1135041811574325428) (lf 8781695107665167712298) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 44533509398541) (lf 6641539514444890226704) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 7600923341861002149928) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 1071957875511640072) (lf 44535523123217) (lf 44535523123217)) (lf 3408153)) (node (node (lf 1261056275853262868) (lf 927825091356753944) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 135802505322675) (lf 7379562420672666271798) (lf 135802505322675) (lf 135802505322675)) (node (lf 1040479) (lf 765690007347609614) (lf 1040479) (lf 1040479)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 864780748853870616) (lf 13221568645) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 954857684640038940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405495) (lf 1044951121959649300) (lf 106115691405495) (lf 106115691405495)) (node (lf 8523735119) (lf 8560145024297365651492) (lf 8523735119) (lf 8523735119))) (node (node (lf 42332338626565) (lf 900827140743299136) (lf 42332338626565) (lf 42332338626565)) (node (lf 7315234829) (lf 7084360459103108497438) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147913) (lf 630578719991365640) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389615675) (lf 882802291236175920) (lf 8389615675) (lf 8389615675))) (node (node (lf 11879456905) (lf 7084324422609508073488) (lf 11879456905) (lf 11879456905)) (node (lf 133602945179827) (lf 7379517379178834346028) (lf 133602945179827) (lf 133602945179827)) (node (lf 134704470204565) (lf 6493893502061884063756) (lf 134704470204565) (lf 134704470204565)) (lf 3195173)) (node (node (lf 3959676955) (lf 7822176175558769311768) (lf 3959676955) (lf 3959676955)) (node (lf 864792845495992472) (lf 900822188511789114) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925315) (lf 1098956382189256718) (lf 1925315) (lf 1925315)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 107214866432028) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 1135007169977434140) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581241) (lf 950356289807319082) (lf 1581241) (lf 1581241)) (node (lf 1657385143260479568) (lf 101166210482214) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 774698310208405636) (lf 1135020368882270286) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485351) (lf 9297996769550045495326) (lf 7449485351) (lf 7449485351)) (node (lf 1679437) (lf 738665111048454152) (lf 1679437) (lf 1679437)) (node (lf 14093884496544365527102) (lf 104465953325118) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 83417800140907063963435012) (lf 9297978747454954586128) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412501) (lf 900814491930394668) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 765688907835981836) (lf 1728663) (lf 1728663)) (lf 3440943)) (node (node (lf 10671579279) (lf 6863008534118911098904) (lf 10671579279) (lf 10671579279)) (node (lf 1126004372998078618) (lf 7822347334334842257472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 765693307761541140) (lf 16443547845) (lf 16443547845)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 756691601501437980) (lf 1466531) (lf 1466531)) (node (lf 3557138461) (lf 1098994316682887176) (lf 3557138461) (lf 3557138461)) (node (lf 860201) (lf 6494001601647080685604) (lf 860201) (lf 860201))) (node (node (lf 92919001325701) (lf 89620801896478) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 927853678659469340) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125907840311429) (lf 1044951123972915250) (lf 125907840311429) (lf 125907840311429)) (node (lf 112434676543674628493180980) (lf 101166478917674) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 927828394321764490) (lf 810727101253779472) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477609) (lf 7084324435803647606824) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644899552838074382) (lf 828759097586614280) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 3293453) (lf 1044942872938086468) (lf 3293453) (lf 3293453))) (node (node (lf 10268893331) (lf 9298086833846011674640) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 7822284277342989189172) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 1071933684510752780) (lf 1728667) (lf 1728667)) (lf 3522881))) (node (node (node (lf 872488965) (lf 878304191582781456) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 864783491727163420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 950363984509779982) (lf 8523358271) (lf 8523358271)) (node (lf 16846250155) (lf 8781442902787499622436) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 878307492667850806) (lf 2885804043) (lf 2885804043)) (node (lf 3020251173) (lf 6641602572536254922782) (lf 3020251173) (lf 3020251173)) (node (lf 40136939708425) (lf 130849266360400) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800631) (lf 801737496064311344) (lf 8523800631) (lf 8523800631))) (node (node (lf 10035389090457605750796) (lf 7822131135164449013776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105564995944616) (lf 7600959370658021179432) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436448785) (lf 8560145008904202862600) (lf 5436448785) (lf 5436448785)) (lf 3522841)) (node (node (lf 84122774184073) (lf 6198817661073102192664) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 864791192469504054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 792711605111881742) (lf 942183) (lf 942183)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 954870333587488792) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 837768490630152220) (lf 22542605918217) (lf 22542605918217)) (node (lf 105565935583390) (lf 950352990869733412) (lf 105565935583390) (lf 105565935583390)) (node (lf 16040935630) (lf 1044925280483409956) (lf 16040935630) (lf 16040935630))) (node (node (lf 42334217805837) (lf 954868685058244672) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 7822230222052832739358) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 639585919246123016) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980599019) (lf 1071953475720052784) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 6715425569931664982032) (lf 10134659219) (lf 10134659219)) (node (lf 102816619585683) (lf 9297978762848117375020) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098995421161226388) (lf 8781289767206029213708) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326245)) (node (node (lf 12550627475) (lf 6715389545532692463640) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 9298113878533520130106) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 9003083042754686468110) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 109964249595932) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289447) (lf 918836583665713180) (lf 128104984289447) (lf 128104984289447)) (node (lf 1614019) (lf 950367284923760682) (lf 1614019) (lf 1614019)) (node (lf 1657384043480219696) (lf 8781505954281794551846) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 918828891648401540) (lf 138551552360572) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228210727) (lf 7600923336363444011038) (lf 4228210727) (lf 4228210727)) (node (lf 44535388872717) (lf 6272640657369000624136) (lf 44535388872717) (lf 44535388872717)) (node (lf 2064576) (lf 127555697705040) (lf 2064576) (lf 2064576))) (node (node (lf 117108257235091) (lf 9297996761853464100880) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 9298113870836938735660) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254024700054) (lf 7231916387398939181068) (lf 135254024700054) (lf 135254024700054)) (lf 3227955)) (node (node (lf 105014032031887) (lf 7084387477402337886232) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362559541) (lf 7600977402648716738632) (lf 4362559541) (lf 4362559541)) (node (lf 7047274535) (lf 8781442893991406600212) (lf 7047274535) (lf 7047274535)) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 837756396002066460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658900736126495391788) (lf 950357387305697292) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 128108474212521) (lf 8781397866791225835556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110511187435657) (lf 864785697394393132) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884532266470469812234) (lf 113258154016796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670170696942895236) (lf 14161477712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104664461525) (lf 8560145027595900534826) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9346855575561) (lf 900799095143366672) (lf 9346855575561) (lf 9346855575561)) (node (lf 532529) (lf 810740300359565352) (lf 532529) (lf 532529)) (node (lf 113813011087502) (lf 8781442887394336833544) (lf 113813011087502) (lf 113813011087502)) (node (lf 3440913) (lf 130849266565200) (lf 3440913) (lf 3440913))) (node (node (lf 12282159251) (lf 711652306021744664) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 918833288486420532) (lf 101717107957927) (lf 101717107957927)) (node (lf 137453047988378) (lf 1098955282677858316) (lf 137453047988378) (lf 137453047988378)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 927848735286345744) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 92367432777756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 1098994317085540366) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389500973) (lf 801730900873592868) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 927848738104918074) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 7379472335485979164702) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 1071984262045827155) (lf 57729796874249) (lf 57729796874249)) (node (lf 1693418338862825560) (lf 1044936280431722544) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 9731956877) (lf 6715371526736136437776) (lf 9731956877) (lf 9731956877)) (node (lf 864788446778294416) (lf 1134999473530830888) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728707) (lf 9002893888271801679880) (lf 1728707) (lf 1728707)) (lf 3522845)) (node (node (lf 10268876937) (lf 6862900447727854010392) (lf 10268876937) (lf 10268876937)) (node (lf 106115288719541) (lf 1135007170112225334) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990885) (lf 101164599869454) (lf 1990885) (lf 1990885)) (lf 3539279))) (node (node (node (lf 1105927) (lf 107212987154460) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 927840484519739420) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028272) (lf 116009483468836) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449976881) (lf 8781695104366632828964) (lf 7449976881) (lf 7449976881))) (node (node (lf 81000834017453136398098436) (lf 105564056043584) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 95119165653132) (lf 7084369466302363254814) (lf 95119165653132) (lf 95119165653132)) (node (lf 5302231115) (lf 666607517010395144) (lf 5302231115) (lf 5302231115)) (node (lf 1135045111048913082) (lf 9003056039848619868208) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 12013723795) (lf 7527082309176361648144) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 9297996777246626889772) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 680007) (lf 6272631652368769122316) (lf 680007) (lf 680007)) (lf 3309863)) (node (node (lf 6241361941) (lf 9297933715856727310360) (lf 6241361941) (lf 6241361941)) (node (lf 105015911276715) (lf 7600959383852160712768) (lf 105015911276715) (lf 105015911276715)) (node (lf 7315693637) (lf 7010501419716539875348) (lf 7315693637) (lf 7315693637)) (lf 3424615))) (node (node (node (lf 22541666230281) (lf 116561319460892) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 102263037575196) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412161093) (lf 1098994318964588586) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846332147) (lf 1044926380263669798) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 6346364587667236257808) (lf 5301739535) (lf 5301739535)) (node (lf 7449436175) (lf 9298059819944828796958) (lf 7449436175) (lf 7449436175)) (node (lf 100344827939109294114947084) (lf 747672310303211528) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 3285391) (lf 1071984267011932264) (lf 3285391) (lf 3285391))) (node (node (lf 117110136316053) (lf 7600923328666862616592) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7822239241346715402292) (lf 99517816152213) (lf 99517816152213)) (node (lf 729161) (lf 8781442889593360089100) (lf 729161) (lf 729161)) (lf 3359031)) (node (node (lf 1581215) (lf 7527136356769936703512) (lf 1581215) (lf 1581215)) (node (lf 3959857197) (lf 954875279644983372) (lf 3959857197) (lf 3959857197)) (node (lf 16577798375) (lf 801722104780570644) (lf 16577798375) (lf 16577798375)) (lf 3342709)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 927828389891653660) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 116007872856076) (lf 35738356244535) (lf 35738356244535)) (node (lf 1049465172316979368) (lf 8560054952304818077732) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379382255801213173892) (lf 94568939765804) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837764100167843978) (lf 6346436652957855711262) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 98531217785703672605851654) (lf 1044951124778221630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135041812513980628) (lf 882798992701292586) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44531361898505) (lf 1134986279256293392) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288702993) (lf 9297996775047603634216) (lf 3288702993) (lf 3288702993)) (node (lf 44535523156041) (lf 882806691161735176) (lf 44535523156041) (lf 44535523156041)) (lf 3178773)) (node (node (lf 6715326495144419672198) (lf 819738698689249304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 1135006070600597556) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389369933) (lf 747675608838094862) (lf 8389369933) (lf 8389369933)) (lf 3375433))) (node (node (node (lf 4630814725) (lf 107212048416784) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298439) (lf 864785690750451740) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228309023) (lf 950357387842568212) (lf 4228309023) (lf 4228309023)) (node (lf 1957999) (lf 101166076493860) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 107214866989114) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416781) (lf 9297933719155262193694) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877768) (lf 5239505895649074839560) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 206716105719896) (lf 8560145030894435418160) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 11879456911) (lf 7822176171160722800656) (lf 11879456911) (lf 11879456911)) (node (lf 92487031301390908245950482) (lf 9297969755648862617644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 1098953083654373384) (lf 64327135043605) (lf 64327135043605)) (lf 3473695)) (node (node (lf 828746454143238280) (lf 711652312464211992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 7822284280641524072506) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990887) (lf 855762001774231566) (lf 1990887) (lf 1990887)) (lf 3473749))) (node (node (node (lf 9597689991) (lf 98966985670684) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 864791188308672540) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575601) (lf 950363986120392742) (lf 12953575601) (lf 12953575601)) (node (lf 7315726417) (lf 8560081975002093977638) (lf 7315726417) (lf 7315726417))) (node (node (lf 95117487743109) (lf 109964250038344) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288686607) (lf 9297978755151535980574) (lf 3288686607) (lf 3288686607)) (node (lf 15772278987) (lf 6493992579054663139336) (lf 15772278987) (lf 15772278987)) (node (lf 16980599029) (lf 1071957878330212402) (lf 16980599029) (lf 16980599029))) (node (node (lf 29139004497941) (lf 810727106220032016) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 7600923344060025405484) (lf 1482805) (lf 1482805)) (node (lf 974871) (lf 8560027917512914272268) (lf 974871) (lf 974871)) (lf 3244331)) (node (node (lf 10551960982613777399830) (lf 7379508360984463310872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 7600977398250670227520) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 8560036929110215540756) (lf 6778560549) (lf 6778560549)) (lf 3309933))) (node (node (node (lf 79791760605864921497911300) (lf 13087260700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 954868679756480540) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115943859833552900) (lf 116010288545840) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224480056519836713138) (lf 828759099868315690) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87420906365063) (lf 7084234350616960499728) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600015) (lf 7822347315643144585246) (lf 7449600015) (lf 7449600015)) (node (lf 13758972044) (lf 6494019600652427411464) (lf 13758972044) (lf 13758972044)) (node (lf 3547567) (lf 1044939574134571070) (lf 3547567) (lf 3547567))) (node (node (lf 954862087250813074) (lf 7527172381168909221904) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702591025317) (lf 7379535397975390371892) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007699) (lf 101164465881100) (lf 1007699) (lf 1007699)) (lf 3244349)) (node (node (lf 105563720712336) (lf 864774699795087384) (lf 105563720712336) (lf 105563720712336)) (node (lf 8389091373) (lf 1135023662786642004) (lf 8389091373) (lf 8389091373)) (node (lf 16040911047) (lf 8560145015501272629268) (lf 16040911047) (lf 16040911047)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p30356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec10c87490ff21c2c7ee80d509ce12642d9876a869b1c8c2df85c5069a0a0c69c876b8ed634ea7eec0a9015a3f727f2c2cb05491dae329864b1a790d36391835f06e6335c1ba8d3f068e1bcc67382010bba00ec10c87490ff21d2c3f187f31ef611941e581a1069a19f433885cb0b6e1c84385820f18161dac347853d0a7e34cc7f48fe5198d3fa6026849709a23c8c7f3c4a500553f960ea81670012034408a83349ef716fc2db861a88fb34cc235853f08f91c8e68887231ef60e5c1078fe50492180469e82e11a0a0f5c1758d2c9fcb01a466782df1a0a0f5c1748d2c9ef71c8c1cb8d11041e3dec00c8021049216fc1ae4f7b841e3dec124801b00d20d7466785c505be3f727bdc5bd0c020a9c69e82e11a091c8e688820f19ee0b947bd82e705c6333c69e8d2d01761c8a7f1c2010bba0dac10a4fe181760a9a7efc0ab023203427eec2a71a093f6e2f183c507320e6c30fcf710ade17e430f4f6380a2151c0c1461d9ee2187268dc0511ec51fde1af820b0de6339c4c0836106d6346c69f83970cf23c8237dc6fb0fed3f660e881cf00553f5e69d86db0c791bc62e2864a801b1bc400646f38de63482453ccc71a7611bc699850309e6229a7dfc1cf07cd3c9633c8d3e8de73c9413e8d390de63efc6884fd58c5e165a3b5c6db1a751cbe404876a8dff1bfc3974fd38b2213fa7e8c68f02d61fd637c87f49f9f06e41e64fcd80d615ba7e5c46f09313f0e2fa861c9e4b3f0c69d86f31e493f2627380e89f8f01a412247e18df61f827e2c8090ea13f0e69d86f31a2217943308d389f83082402985eb045d3c9668886611e4a34e43aac5f50c351bd637a87549f7f198469d4fbd8b9e00ac11f85cf00561acc7ddc19d07653ee6010829906b51fc636c86a08de71bcc3f88d209f37098c1048fb9045a16cc2da8f9a9f73003c00882450b7a0a8a7ccc5fb0c351dc61778f991a091bde37b87709f330bec17c8f989f6f3e743be4fb588de014c2f584949f5711bc02985eb092d1c8e1eb86508df31be43914f9d90121d723b6c80b0ed93e6e122801905451bce10482cf059234ec6638d051f563e6c69985eb0de63e741174fb389ba13fa7d6c4a509a11bce7cd8d330bd634ec1678cc7059234147d5862705520d7c7d68cd70de6346c1b88d209f6318f406a8faf8fbe1c3e3e8870e8de700d40ea846f015a08141ea814d052e1d7437987090e3e03540b584e70a7a12627d6c37d1a413e6e1678cc7059234140568d3b0c4e081415485d709e600e47cd8fad1a360f5414b875d0de61c243ec80d50c7a075436d8cd7070634fa7d6c03908d60ddc1bc8cd71a7e075429f80d508fe1e5638587f90f293e6e1678cc7007234ec27985d708d60b246828fab015a189c10282a904123e7411785b70bd234fc36d863d0fb21f7437986f50eba1e5414b847f079e0f5429f8d1b1f36335a7d5c0ad0c4e08141548209002600b40298225009e34cc66b846b0bae13cc0ea80d50e121c2c37986f50eba1e5414b847f079e0f5429f8d1b1a7e3ea633c835a8fe309d41048fa71a661fc4008802d0096013c6638cd71f5208ac1af837106fe346c69f8207029a19cc29f81d502d61c7c379876b06820f3c1ea829f1a093ea60278cd70096331c016801108d608242da85d10bd234ec69f84f30a7e11fc3ca86f50e160a8c68280ad056e075406a47f184ea3e9c6998209045208b41af837d06e20dfc2da85d119ae346c69f8d3b029a14fc10386730db61a3c3f886f30ed60d041e783d5054234127d3c20900a617ac1164fa58fba3e8e3fc87489f43176401d82189f3f18c406082a49f3b09d46904f9b82a60d6a7cccccf1a7a02ec7cbc62d05453e563898f9390321ce27c8c5f50c313e3e2f186188223158439e88010f8d043e087801902213e3633c8bef86f21a924c3c375072a0f1a4c0cce706d2335a4bfc9810a6214ac4bf4981930e25fc2908980930f14bc2948bee92ff261c292897e9bb70dac1b68dda9a6f11ac01f847f08f634dc258853f19ad34de69f84b11a6d3e2e14782890bca18627c4c0c10b2d3e1e33c85e10d3d3e1635586bf1f07115c3ff88010f153e0629a854d0a961a0423a86c109823dfe4018f7d8fd61e927bdccf71a220b6c6824f798c1a2b227bbc01f001e179c24b46238c4616cc3104f758a6a15ba674c255049a33a27b9c0b50596039a7b8c4c30add3dbe316864c9edb18bc1514ef59eda19943318ef49edb3adc32f8eb89ed73d843244f6987d61b5636a86d30b9d072e79a81f1039600aa7b3c4a3094a09227b2c5ef046d3d8e23785470bce12627b0c62b0c52165a7afc4df0b2e18a428e4f5d90221eea7adc1cb01853d662ce85431eaf07647aac7bd10021cd27a9c4d709e91ed6104820b05191bf637e87b49ea30f0c0bb81be9e9f12847a6c4d90a2d3d2e250851a9e93128428b4a0393be28045018f478d363d1636886e09e87136427d46518c5a0a9a327c6510b7a193a7a0c1a91e7f1ce440c87249e7b16a40e386cb03c23cee3728f398e821f4c4104f378ade1acc2e743e58c62165a1f1c3e50b2a0f8a79ac195039207c2799c5e10c313cc6193852f1e5f032c0974f2b8b52070c7954f2d8af61aea795c4291e4d3ca61e181be9e4f06340ef4f259a7a34ec32b8d109e4702cc05b85969e43054c1ac4f1f8402085a78ec04901d1) (ReplayFast.packedGroup 6 0x86417d85dd1a7202bc69f400780ba0e5c67b83951a5a083c3b886f319ce083c005805d06860e641ca834f072e33dc69d861f0296331c01b8d2d05de34143a687d10f3217641cd8c0b05320be466780070a7a0bd4699846f00a23f3401540078de6339c02e838f0586187c3a28809072e33dc1ca8d2d0ea20bbc682800b0532083c3918343069e052c66387490ff21c2c3b5800709ce13cc699846f00a21264249802b0bc63eb2003c6f319ce00dc10080d501ae001c08a8621046e19c612583348c4317bc69c82830669187e3798ce700ba002c1a783430c3e00dc0a58cc68c3f1bcc67382c30bb2017400583430402302c10c821705f60dac1258d391a7e17847ed861b06e7188c1b7c5f909990bd623584f308fd052e02481b902f502be2f0861e80bb1bcc6738d3b05861bcc673805d198e00dc69d814b05ea34fc2ee800b079e083c10086210db608643a4874b0ff21f8c3bf87f3083207543b58cd70a7a0dcc79086710d1d017669d86f319ce052c17a8d3f0bba002c1e78723041e08041b782cb1a0a188436d86271a6e08643a2874910121fe43ae87dd052e18f402e80a9015e139c6968ccf027203a400781ed021134de69d872306de0b2c682862702960bd469f86db0c421bcc67385dd00160f3c100800300760a5c66b875f0eba0dcc3fc88090e921df410a84170496114c1e2436f9a76052c17a8d3f041e1bcc673836f0076335c1b98f210cfa188436d86e1167d2e0e2cb8f231e490dbe0a582f51a7e083c3798ce7181634dc5c1835f06de0d6466b867d0092060c2cb8f230a923c9627c80ec970734ec3798ce702960bd469f85dd00160f3c391820104321d243a687f90fa21dfc3cc8f251a0a02d436d841708a6051419b8f7301d60a0c026804917053c963a288090eba34ec3798ce700160f3c391820f0402189c14b805d015e34b4667845902720cca69bc00b0e46083c1ef83d91a0a017469642f5841e0dd433c835880bb0bd4177805d199e01a467b4b8389ce34cc69b8d388fef1f443cc476b83aa335c1b981b902fd188610786f319ce0d7c1b58f2506b117c67e2874485f71bcc67385d30402086410b87f705f5052e2f8814b1a750f2625184d08297054c379898119ae004c010800b079e1c8c67382010bb23e843a487f90fba1dfc0a58d3f0db610640ea8621198d052e0a986f31302335c00583530692052c00980210e46083c3b581a1078e0f2422c826b065234b43b88cf68ed71bcc67382011f421d2c3f187210e921fe43ee85d9007605a40b3853d03aa1a8c66386d90c4305147b980e91a0a139c23e42fb84a233da02ec2ef19ee09ac120400b8e46119439186f319ce002c107805d06ae19e469f835502a6335c1b785f102b21dac0ea8621198d01761cb8cf7072a34b4005820f00ba34fc17d8fa88c3f0a0c30f86a480bb0e54696839b073217c400587230de6339c1b58fc900ba34e45c18a4f084229425c1c2830de6339c1b58b8316fa2cf41e98d050596331c0ea8fcf19ad2e0e14186f319ce0dac3408c0b07e6188c1e68f71037234cc2a78cd70a7e2e0a02ec6f319ce0e5c67b83951a5a0e3c2f8800b0e46083c1288fe300ba0d6c17dc02105f53f2623287229ecb01240bd42fb85de0bec68286511a79187e30f854a80bb17143798ce704021d1440487511f9234e41288f6500ba0bbc6678fe11a093f262df85b70506186a3b5c5f10016083c3798ce704020d5c1aa86790296054c69f8cd70bba00ec1b782190e961f8c390816703420f1a2f8c6f3069a339a005c6f319ce002c1a6c2c31a75002e1ba8d3f06e6335c391820f069a002c2f8835d072a0e5c6968cf705de341416580b5053d17c63798ce7040217741af803b04321d243fc87dd0042004c0a28f7301d217c46824621802600843798ce70402177401d82190e921fe43ee8c0b0c42341469d86db0c4e05147e4863c8c430b2c7f28f9f1fa917c62738d3b0db611f6313863c80170d343798ce704020dd469f85dd06be0dcc66b803b04321d343e887990e961f8c39087490ff21f741078c0b198e0754005862119ee17c41288d3908fa0d7400980290296055c0b5853d0a7e34cc3b585e3092e3dc47ebc5f70b9d1dae2da876b09ce126223ec6f319ce0dd469f85dd06e6335c01d8c0b07320e6c31184ad1ee211f2310c20f072e0d7400d82408be3331c005837319ae07541a686f319ce08041ba8d3f0bba0d7c01d82190e921fe4385874510121d44391820f1fae3fa47f585ed0bde17c469c8d3d1ede0a9c27080bb0a2e12843104feb841e1bcc6738201054e008405d835d199e0e3c02e82369fd3331c68280ad01a2045468282ef1a5a3f7622c83349faf331c005837319ae07541a686f319ce08041ba8d3f0bba0d7c01d82190e961f8c39087490ff21dfc38587dd0e8a20243a887230ed6139c7eb80d1022a34ec36d841b08a60cd27ebc5c70b6a1bcc673803b041e08040038009015a05ac682853d0a7e18b46998d3d093217c40098237071e0d723b5c6250de6339c2ee8fd680170dcc66b81d5069a1bcc673820106ea34fc2ee835f007608643a587e30e421d243fc870b0e8a20243ea8723041e0a0c13583b91a7233dc1ae85ef002600a40a5816b0a7a14fc699876b0b6a189424c84e701aa002c34185b08ed714fc699853d03aa1bcc67382010bba)) (q (ReplayFast.packedGroup 6 0x2ac42028aaf077631ec75b8eb50a522aec250856f0d66406c30d4ab18e82183c55b86230a623b2a1e2c7410c1e2ad419186ab156210ac22b8f850f1615dc2b98801156e2af43ff86b90d02224c7f983c5157214bc75a4ced8d7e190481c88028e3b1e4438e4b0d8e521c5a3d6cd4319da094467e477790321eb2196c1f3039a1ddc368905f0e8207d4586906f079a0c3c196906d18f63acc2cb8eb5085e419a837c6d11fb541b618788f70af62534217906b8c1e3e12833c5290a5e2db426c8b6a961b0f2c3a0830f065a3acc2178b0c8eef1d0482f81f30da2107422483cb03ea07b4187832d1b560c3c63d84571d6a1e1c40c877720ce046c08f8d6d1a1e3c8c834c04101cd419e47b8945129a4176355818b20c506ae2d386ab20b9068e0d585550345417e3a0905f16c541960fa8946a0c7110454f505fa0be07cc4e9857b039a1b441f39061100a1f4c396901103162d140fa8343128e2cf403b815f035541863559018a0bf07cc4e9857b083a11245b18b450d56062c11a83930eee20643929010a0bb190c33686e920b73f3c3f25059a0521e1a82bc5550aa60e4a82ac5330ae60594345859d0a893fce29a8ff2a0a7032c291812e914f14d445350398cda1fa63f587e8890f121c2a4501b8d321b82247c48f00a9406630786bea023069c0ae815f02c22cf48198b60a00310bc22b4b158f0e115a589c57520312c362138b50953f08d41c94a27903e1da63f5876893831b1c3558b08912714d4808480f8ca6196478043ad875a203a3a0cb150d561d040fd81f7144e270454f81890386224c5868b0b8d962c2621e8f3a91271d0451381f7153e070c0fd89c103121aac585900116261b1480d8b090686224c79dc5a71e75406e0af8687161d40063768740961f15ec81c4741961e1d0458683f3144d1d065138b0f20a62c243a0901a962315ec2d1853302c21a142a28935a05a1aea3a0cb0b06861aac2d386d116220f9c0e68a9f086224d458583430da20f9c0e68a9f03821d02588c6ab0b4e2c2c20e8449153e070c3a08935938215ec58847418d56169c0fc893501e607843a087d310424002588c189207a20645888725034d414e2028b0ea0a3206440b904aa06b14cc0b09034a09f05e40b8802aa09b066c0e681f0912710741f18b0b1126111454f819b039a0f9c0f880bb1ed9412e21d86e4a093183425f50478ad615a41d7504581960762821c8170f5a190407a86e30b06142a820c4d90b2d40fe35d836d034d40f639c881703be161c372503b8b361f0281cc1a70ea21aea1d6c8110ff90eae1d5856d07591f0636286ab0a6615cc34287c0a00f401c35b4f3b9e76077a81bc533206b1a142a24b1182ba05840af8b11161240ce29a869b0a9940c60ef902f999e115a40ac815068601141c2481586860e241c2869904591f062a287bb0f8220443e987fd1036205435b86e30ca61b72816cf5d0ff940ae29984770a8140a640c8776a04f1ff435d50259f9e1fea3e2c8190f8a1582811c77d083140862c38f24a03f1a0435d478f8f221e3a80bc31508ad3fde40f87b38fd61eca585cb0b144e3fdc0fb8a9f0386405a80ec1610d0a34b2809c07903513fde5858b0f144e1ab47fb8a9f031a3cac21487390e7a206440087870ff61c943bc83910672115c2028b09203a07e4809501d96161ab44e083cb0af6069c796815d0d020e227fbcb0b03e60f2c7fb501b881a2c4a7fbc1f3138215ec0fa8935161e1ab458a83370b4e10ac19384571f0a3ad43c3865910323fda80cc161034d405e3768b13162a3fe62d484431ff1405621f8f26a0270c9c49a501182ee1532807c5770c1a1afa806c5a7088a34fa805c34307614026791802aa00f156c25f50058d8a3c92801c5e504553fe63628ff91e4d400632186e89fff190c33647438f221d0a7fec73d07223fee40087788e5320043944ff99e723c924c0c981102d3fde40b86e89feb14d42a64ff3890215227f8c5350a910d560a983549fdf3cfc0d34fed8332029e252856e814b029400780a69fd716a407981e29fd30c5c22b4fe186860f8a7edc34307cd34b62ba85331a5934ce69987ba9f9f206440b4fc9822e0762792c5a70d5e110c3724d3f8c861b9a69dc4a109a113062608d378f7620443d047bd90021ef2699c811103534b62a281a71a0b1eec408872699ef1f4c3a04ce790221cca66bc0730261333e39c898190321e1a271c1d109c6165a10bc03f042d229e240854a8fe715ec0d447f189c23d223ccc0b51f2d181630286030add1dc6316864a8ed717142e4815906b51d7602480ec8ea320143a5c7d30e591d2605a80e68e471cbc3a246218bc2186a30ec5e30c39187e100833b000a086224cc13901cd001e0038d2081df02fc2cb40eb81d60044077403b8bc600ea1cbc5f70cf60d361d386b48297083c0a542fb8bce1a8217ac5fb04de3f1a0a5c15306f63ea2057c45f066901760f6844a80773dc430c400b81760a8a003c72308ca01741cb8cf7072a34b4005834f06a20e6c1cc8343071e1c8c10786f319ce001c1a682ef1a0a1bcc4c08cd7079e00ec3a2874910121fe43a8877f015e34fc3b882cb1a76331c36d81d5083102be66b83cf0de6339c1008c0b015e34e412885ef046e1dc402b82cb0532331c453802b03aa015420c85e70fe100ee3798ce719ae00ec4c082011816) (ReplayFast.packedGroup 6 0x51427f47e3832e00aa3edc4810a051f5e2d290908fab14cc7ac47d3838e27023e8c6af20c51f3e21e8f3c842f177c10b47cd841a3f923c8c25319d111ee0118fb8868308047d041e18b52078219fc207067d0cf6103833c8677081c1a04297840e0cea102c205052d11ae235847a88ff11ac23f42158402085210cc201043114262d285088a8b14cc2a245418a661502372c5a70dc907762d481dc83c716a40f146e78b4e1b9a371c5a70dc51bae2d386ea8a1f1694287450d8b4a1432283c5a50a0d142e2d2850a84270804109475b8f221d6a2c4c7d30b111e763e9879c8e371f4c38d47058ff21c123a3c80b0e8d1f2e40587da8f531fac3d447198fd61c623acc7eb0eb117ce40085f28f8f20043e347c990021ffa3d3c8110f911e6e40887a68ecb20643b247858f0a1e6a383c7d10e0d1c863f187208b6320242d8449f9012127a006c809001917ce3eb85f28b631f542d845898f9e16223e4c7cd0b1115863e485608f8f1f1c2b0479d8f96158224fc79d093d42863558b098d96071c58442378bde080e1018236a13f06340efc5a903bd4276010835aa1370dd433c815707320d62374c5a70dd142663568f2c86ab083c1aa400b841a002a7e3c20b1f8d1e6610687989f1b17a47c64fa9841e3ea27b3c20b1ecd3db61068f6c8ca308343284231841208c2117c209045d12462378490892f11bc24b467f8a7219fa0adc53b02b508ae104822a845b08241164229841208a2123c20b048d09261058248853f083414f424584160912121c20b0485090610582408a9714d42a5454f8a6a153a272c47309c9124e2378492a12f02cc78e449588de1252153c20d054d0a8610682a0854b083415242a3841a0a8a1adc20f06b50d76107835c86b3083c1ac4357841e0d5a790c20f1e414136224904c85eb082c17a4f9f841a3e7a7cdc2c91f354256023809ca127128c2b7509183ba1614284508f89b213fa846d0250d75422e020809c8727062c1c944878a6a1a5c2434f8182c63e022a4c6130a914226250856ea10f11240cd83aea10b135406284fea0f7062c69650658a7e321a816c60909951e863d08727034a15740c484bf156a14c483247ab83863fe23d2c7d30f551cb669b84b88a9314d403e857b20f6157c2ad81a90e561cb43f587d30f4a201425e86c108ea1a042a446bda05a1af281ac57b0b4640d2841c4d3099a17842fc861aa103070c55d507f8d5a1aea4e0c189138141ee29a857b0c2641ec35f855d100620143f587d30f4a1cb425e81a308ea05742a5507d888a3cea83dc57b00fa184c81ec1a90ea21afa801c32d0ddd2cee2d4818903bd2ac610490028e73183c39c432da07a0cb43a08b3b156141e64c0845695630fcc5584f8582ba3fd2558cb5913a20c8c3078ab0967740f41f98b3a96ab155439c4b3ba07a0cb43a08b590646183c5aa840516752d564498b550ae63e1421881f3156541de36786cd0b9d41ae2ca86e08f4720043d147378f221cda828c6bf0ff6205e40c85a7102e1b923b7c7f90edd412e365843b1a7f169c69f44378d96169c21b86af0dc940f61968b530e8240f44e9857b0c1e2d8c821c5a70d961aac35f90510ff540f61968b53038a1d040f98ab50b52183c5b186cb087a1aac372881710321fec79d85550d7d404635686be8f771b2c2d3904a8a87038401543c58a66150a196c7bb065a0f140e18741202227642bd860f064610b439c501188620c8c818855520d53e063458d2c902b058469647bb865a0f140e18741102a0c8c0fc8337129a1eec8088555206210742148f8116a140c62d49030a0231d04191860f03861ce420e842916a21eec7c0c7410c1e0c8c368840516820eec1a18c7b208e1b8434c907a8e7316a422b87870f16206440087390ffe077c2af86be8f771d0430786230f762d9a40ac32d078a16a43a08431064620542aa8553207a206458a48158e8210c4191906a8ef31cf44008779153d1eee03d8eb7037a344a1e2c32d0e820f144e9860f0af6404439687d3100a1afc3558b628a9b1ddc38943c596c60cb41e2857716b607e44a3857316c2154c2aa81c30e820cdc192854d03f2251c7f98b5d01d61cce065852f1ae115363a081f9128e0c9419b85350c1e16a434086970d721fec40c87391e4e07745a280f520f612845af43c596c61d04196860f112e070c36886ab20ee2d140c983c5167a0eec37086810d361adc5b087fd0a66167440887bb0a8a057440a81be878b1aac3a0832d0c1e070c82186bf0ffa204439987bb078a2d847c085350a9a05747f981f916ba251c822c5a12089410e3a0832d038641dc5a286ab0c1e16a434086bd0ff61ff440c88110f760f145b085350d2e41e40fc8947066e0c9483d84a116be14a4821507b832615bc359861b1d6e06f426850798e822d6c31181f9128e0cdc29883251d953e063a08b5b0c4607e44a383370a620c9403d8eb703723e021e2c59d078941de355860f1e4e41d639c88190ff61afa839c477097141c67a78b5e91271a6c4494f97841a3e5a836c189034d419e0c4815f034d417e0e884dd0b2d40e603b81a89e4f16a42218f26a02b14cc0ae8544a02306248084abb8b5240521e2c53302ca1a2c2a2432d865a2ad43a08ac10646183c1e289b1156315ec2178f84878b0cb43a0860f156a0c8c56086d103f2249419b83c50326))) (q (q (ReplayFast.packedGroup 6 0x13ec28184dd01cd41d63d0809b20e206fc8a48187099a077423a90ef0e75418e5b087a116c61aac2b98a3f03e62ad40e181f9128e45ac5ad860d20c641d4859c0f303c12d163d08a3f03e62ad40e185a9037e45240c38193168a3c9c221873d19ee1f1c410849d0dd242cc5af516b8dde2d8c35587a103e62ad40fc894720e21f3c7a28b52a2d3178479991678b7e1a828b2c6770d41453625c849b2299458e05880e6a2c315a426851478f420efc8a386baa2bf17e4799515d894214528adc7c90f463d628acc59309fd455e02691558bce125a8a9c0f503c14546080802aa29f01a41245123a2461b828a6c55d093a07745af80f11e99452e1a8867ea29315ac0df50bb8d5e42ea8a3c6ad16891a9e079849d0d4d45162f58fca9f0f0e147c3838c8a1315742845143899a052424280db0055450621a81c7213d44fe320850d0a1615742c281dca27b126c2508b5f0c82143289dc063051544e623a86811fe144de39380cb222504ae06280730255447e0c481c3223d44d60c58b12a267164437051318f66207c37444c188ee166426083c4a25f03d43e7512d926a1512895c43d167544a60268494a24f12ac7ba479d8b4e062c357879d10421b8a892c5071fee1b8a86ec7ff05211f5e0c480f5034a1ca43eb454f893a03d42a787d69fcb3f942a2454f8f4612fa25dc5790d02153c23a90dd0975448e2c88500a243011c04f511f81e6077280fd01f1fe944763dc87c31f9e1cdc371858703b142be0e390aea2371b146ccc6ab1b31446604f9117803605ea88ac7b30e7d029e03380a6a1af41dc2cb50a58d024052816c6c50dc5366632086e293a7011c0208502901313ec02684968f4342944e98947205a2d6c03c860d0a62433451f88090f422d7407580cb222a362a3d0c9d3214a251c8168b5b00f215ec3068751168a14c486681ff16c61aac3d087ff013e019402f904d1e9a2d4c5af86cb093a190425f86e31f9e1e7a3d0c9d3214a251c8168b5b00f215ec3068751168a14c48668a3f10122d842ce81610f423d7482a8545167a1a041dc90a7013e006400d805f01ce05f46cc8d531c0e04641428deaa14f010c022838ca05b1bbc85281ff16c61aac51f894713a6225c44c90d716ba03ac065852f183a40b48538487222e2d140cd87af1eea1ac435985cf20ee44645af86410c9e363a88cc4df0b2e079c28b51138b42339c3cd91128f5f30742d08b63093612842518b5f09ae19042838d8f0f5e19246738f610382076288bc5a10af6062c58781a70d021c9c7f88ce70f3611d4889c1d90b0a13d2816d0a5128e2d742978a3f019603ac5b186ab0b4e20244e98b6102c240b46a98b45222643340498185077235f288ac285063235c2889d0a5128e2d7429780cb13a62d840b08d53101201cc88984cd09a2014430b8fcaa22742944a3852f0196202424d84a116be135c3208d7d0a0e0ee43d78b3d1eba415286bc6ef214a07fc4a3880921d6435c2948b5f09b212847a781052222024c24284cca223039c27f510f89f6140c26e91078092039a86bca3f13a62d840b0910721ae2cf482a8d050345435e40490a5147e2d8488390cd01262d8c4e985a70d5640b45a281610b3a15ec1dc90d6a21b136c2e750d7834637ec393817d1eba00841e280e721ad441e5b189d30b4e1aac8168b4502c215ec4048073220e2cf4885d0550d1624d2883cb630d56225c44c83b9220e12845af86410c9e3bca884c4db09f5441e2ce84cd09a211d424186090c2a0f1483b8f5d0ffa441635b91038d021b821a3c6b1068e19fa880c5830dc540b60b0859d0a6615ec0c58b130e4a1c9c3a587c51eba201424d83c5202211d481650ff8b0e1b9287ec489099943ee3928f931f9e40868108f26a0e303c407a9070a1f31a2c0b18b0ea1ef1ecc28550f58d8a43ce35586e2a1e303cc22281e31e721b92877cf5d0a811d468698751202143b6021809ea1d71f6c45384810092039c26e84faa1d3058481350e7804205ea872c6ff1045438e02084fca1c316fc34f50b7832e42da86fc0bb1f2d1f5e39e87b10fad4326869875121313c9622190c91e4943762ae81a8a1b71b2c69f50d98c8e1ba286bc4750a0543563408f848a273d8428984e4a1a7062c0d450d1808e124a803c60d200d433e18c8130a19b251c1998d1186323442865c4db0b2d1f8e0ce87e2a193208467b81e2a18343043dc50c78d022c3a862c5a302c23d5c81a50c38312070c0ee50c19f26077285fc7a90f7d1cb62cc84770e5a0f122c4c5891041199e28386670dfb1bf43f65049893a41220cac195005542f635590bb8d8a1b9285cc6350cd512be7ae87c7095e0f1285bc34502b542d62f38494a16718fc858c4d90a291a9e322850c8d471a9c2db86a2a04f15d4342859b0a8a34b47ae855f204d42be36584351e7542b63068eeea157161428450a9832a056a69bcd370975429e0ae815f1fea1a6c59e4007800e1bcc1c350a5947e274c0fa8ab503862d8c355906321472cec848ccf7104241f632186e8a0c711145b150038af6058481a8fe59a0a06927ddc2391f753d667ac86b69f731aac362907c9f43014c2f582309eb3156c25c4f3d89ae141a674c3430755270602884949033190c37148118c861104374480b8d8a4032404d003147d200602f80650a2d1ffe02180470a951fe6032856e8fd7) (ReplayFast.packedGroup 6 0x4ca115c5e9045547c60258228a3df18b415051ed810e00aa707c2571c1d47ae13b8228a29f18048a751e98bee1ad28f3c4cb050e13328f2c6df0b2d478e08381050055478602691df816203a28eec0b501d1476e02780530a9547662dd80150b9a05ec3508ff4a3af16d432645838f921ca42c151d59fe6229c340815d23a1228e107820d07c6228a857c57b034d1e962bd90ae8b0715ec3d290988a0f160c28351d38f92403a3d2d0d5034d13de26b864109ee1e9437151cfa39a19e479091cea3a31ab48b5513d9fe244f47fa51cf8d42179c2a551cd9fea472e7f88153227b01440bd501f82ba407a51fc443227a28fa8e4c6c5204b1aec81286e2a38f41dc8b251c58c0a09220cccf35033207c40e585930952145a0ccc56b0332145c8e1c4e1005547062de8618a37f0124026854aa2ff15ec8bf51bd8b2213ea8ddc4a90202145a8dcc5c50d492ad655a846aa153072485451b7808203a28dac4d70a15442e2b9910a9fdf070c2bd815f087e3fba8d9c6d107cd46c60798319025d46be0c58189158546b633e8358832b06640ca51ab82c215d40e18fee9be70d846f951a98ae615dc50051a78316062450a51a58d5a1aac53448198d761fec7e78818926b1a1449a51a3813213428d0c60d17291af62b986bd0a8920562ce818b1029467e0e18b3aa13f15ec03990d296231aac5884935926a15023bdccf70ef53fbe0c68fef213d1f5e24e87d6a33b3e8c385519ba3360ae415782c11ac9466e8cd8d59056638628cdc2ab0576355a8ccc14f033d465e2df86a4a32b013c8c9c5e90461464630681aaa31f06247f78b3aa31b409435f47d780f21f5a8c5c5f90bee15ba8c4c6ab0d5a25a28c3c18b034d46165d98b0308862ffa8c1c68b0b3244b28c0c477078945fe30690109d8b0c64762517d8d0e4236362908d0dc945ee2bd87c90e521afc2af81a6a2eb0044151517386520b628b7c29b0b9d45ae0c58b0ea2574264862d025086d428e2b986ad211a10da83ad16f099540ee0c6907496171aac0c481c31615061603b81a282ff0614009817ea06b1a1435d4b6f8bf6092255ec189139b070c7dc47c18d4e1f0437689cc93ab1aac4e8c445214527364ea81f7157a06240fe894916de43bc5b849b18022027a3e0c6a70dda1a9c89590350b3a07dc81d89d7136216a44ec87c1082205744e689d708c2431420089d0a18b0edc1a1916b07c60e241c280bf22e940ee353912b03ee07f40b090c50b4e45cc81d8abea2e7169c0b090350b3a07f40e181890f821aac44d889d129643e45858fc9167e2d5c34083b70686111c1d583e3070e0e240278f9b02fa006c29d8151032e18141f386d5044617943a0809d0c1e0c9403b8d129f9306240e1857502c216747f285450f721f0c7c987371f920772862cac116e6400c4a650c1947e33dc41084430d5e41f281ac6ed03ee40d44e789b10386275c7fc89d8a06b05840fb81fd22f640d48138abea06b06248018b4f22e644d2801c1890386431481a9003022e43028bdd027129545e602580e69fff0c647ff5177817600aa8bac5e90d3e171415151738e4a3e4c83a5171816a0a8a8b7c0471f9545b62398596a2d7111c1db834307ce0e241c286d3229b17a434f514781f207727f5c4451fd544ae35386ed225544f679c86e8a2571a9c4cd81f7142207f44868a49149644460c490ef8d8a43ae35590f0a19b1b1435790f0a17f0c640798130a15f01e43068750a0eb10fc7f550718c620304151506388720782810c77b1ff633dc7a9c81d20413c9e0e6906e96c7012c1184b618d561aea5afc08b012600aa5aec6150c2e173a096c0f502592d6e07a81dc96a7071c21c8b3a967b071c8954ab58f0a1d3a51fc1c31e4d251e0e181de913306348574897901a1b723d7c5991ea642fc2a047a58f4a20823d0c6bd0a81142628481dc8d4f1e8437787af11262cf451f81f9128e1a9c5ae80eb019614bc44c8ab50a96354c7da889691331e840fc89470a5e28fc0658893167a226455ac1b91af92266243854b1aa61224118889786d23572353c7af0a6a1bbc3d081f916c205d43538ff10dbe140c79180e68d4f1bbc3d081f9128e1ebc8758b5b0a622d840db90cd02ea05bc306857716c61aac29a81f3156a11d424588970f9e2d4c36886a716be13642cb81d122211a9e3d081f9128e14c424e86a70f3e12e244bcb5b0c1a14c444b889901e203d408b8b5f1e9a12a4253802b0c3241dc7918d8a96c31e840fc87af21d62d6c3068577128e14c45b186ab147e07cc55a81c30a963fd423a86810d6e456c401873d1efa45325a2d0530cae13da353c7a103e62ad40fc89470eee1a9a3d7cb610f4228fc0f98ab5038607e44a38573168a2d7407580cb0a5e418c0ae81b70faa11d423b8b5b0f5e13326c3c4771b0d418e3d081f901d6251c51f8b5d01961bbc1968b611aa6059459e83c31af92d165b186ab16c215cc3d08a3f0b3a07cc55a81c303f2251c8318681168a05740db85450f721f0c7ae87770e6e1ff40ec86b7018a182430684ff16b6136483884d116be14a489e4b458d021bbc5b186ab16c215cc3d08a3f0b3a0cb40f98ab5038607e44a38b45167a41547ae87fd0d6e451c306907516b52d16377868116c61aac5b085730f4228fc2ce8533065a07cc55a81c303f2251c1e1869920ea2d6c5a2808f092e)) (q (ReplayFast.packedGroup 6 0x4c7632b8ef2a63703041535319894a3dd240cc6ab0d9615ec40c5317810608e4144531584120834168531385222d74987531189be165a756c3631d594c3e14882890bf63cca986c31903551d4603b860f0ea14c2e10d91729b5b03cc18c8daca613054c1f350378ae640da983ceb91df21974778530583122c3a981c5b50b8a1a82980c05f01394bfe2da85c50d3d49b62f482cf24d94bf632391c8a5bf0a2c96f829096b706245ad52fb8cf24b828a8c0fd22a14be614c83e8a5ef17a4117517d8d5645f27a9c73d1ea54bd635687c91ff642641c8868106720e22979c73d0e524a8a978c6ab16114bbe2508f74a27744ec14852ed844a0b62975d287043644ee89d809ea5d310f486d52e7a50e49e4145808b0b660922972c4a109c14b8e25092ae8143018c05052e18bd21a8296fc06304914b768b286a106a20f9a8dcc5b523714b6e1048384835315ec0d486bf00e6182414752d98bd21b8296bc58703c14b56191832712812c260c48b08a49310a42118ba4883f492420f8ae8a5a710bc83c90bca597460c2af92caa5a30c5c3558643085e2602967c52f0c8a4b3437e90b8a59b19148da52c7801e00440844f1981e610b481781e296ab071c2118b551e310c2e191830aa0b3115c82c8390a07f0624355903f1f263f3c96347f38fe604740f14f19838e108c8184e099e32382429f8f0ca59716647c052c98d66129c7ba503f8af61fec392903e902f1aac218845720621e1c2c38816a58f10c4962cd3f0b0e2cea961c42520f24072960cf931f9e07842c38d3ea57f15ec35f503d8af640f21d6c3ad0db94af671682af1d113b7674883d51db94aee35686ab175d4ae61dc821b05114ade23885370add036606c80df005535e61a492b49aa335e429f8d50a56b063c0ad4e279c4e0b0c76352b3832201c2958c4a500e1107e211841ea55f134426692ad8bc63f2a616cc2d0add21d629985990f4d218e43a8877005521864318861005533b68da86fd0cd91ae63558cec8aa71ae42a986c0a55714ac30684c0a5531aac32092a78dd23fdc8da52a5871a0e1433c835ca4a71aac36586412249199e31a860d0a56135c24e8666a30715ec0b19182a30316648c0441f883e1094570524584164912907c20b24a53bd677a920ea3931aac8e452a38af640e2864c57b21911d462bd87509e4b063479244c18ae21302396c5710e594a1e1e09286a54317843aa48118d5e2042869c57b2021127e2bd90d288db11b424f527f8bce49fa915c0612455483605a920ca3d701148f551a98af646a2793c0bb053d085e2248f268403080410b51958706465280ec6cb084a34fa2d1c5a320394a7e32085070dcd470e28d85190952470a941c343044608849414513817a144a94ec19301363d4293cd27907194a6e0e6928aa19f01e486752999d420aac76652978b8216e430d44f78a4213da70ac4730b8e11c42e08e149c2f11bc23984fa99e311bc23885c10b72132c26680990c351eb667887ad04ae097470b529588de172c2dc854b1fe205dc3504f118dae165a715cf111d96195c7894e158c96145228ec64b0a3933e613b822c99e3350c73c824f1cad1e466788e2b0f22385412c8cf8a52710f437292918abe077a947c211058647fa1edc3db0b2d4a3690982d2a5171b442cb5153887a454a715ccf11a2638ac1278e5ea51309e4937528784360ca414852859dbe0d8472047cd816a1f32941c3ab047208ec7ec86d507cd4a0610d838689c303f42708516a17314bc85c40c98192032c55c527f8a8e125a93ec5f50c52173a93dc74310464362862c57b218a404293cc3850cf21a7a580c0f301ee2c0293bc20f041a0faa93ac6330b9d260622b89810dd10c2e1858740a4e716d41165271816a0a7a937c5e524db012c116526b827e043a934c6730675499e22883e6a4cb1c143af5263838e2cea930c5e504fe497e022822ca4bb0d0c228525b89e2290a917d22f24b31c1c3a65247a48e0862123c5fb048d40f60c4903c8e470a5c3918218a4af1804121441b883603443c0c70f0f0149562228bc2a4a717ec922525180c6493e2fd8244a49b4934556843f163549362228441154522663578898a4970ee41d75249886210ac2128ad4a48f46740685245848a007c2e7423f847e0ec2921c43908762bd2920c05b040548fe08a810ea47b0454074523b879e48e6230844ea46f02ec328523588c21142919c6ab0f9d48c636d8a34a45f00dc109522d817601a4089522b835e4662914c3870a8e0e12913c0331e3d489603780690a2d37c69128df106d238c2912c36306c23752911c6470dcd488633c8358a3bf010409a91de874b055c1d28358a43f122c27d521d8992178c0238496825b148c096521b8a8a3d54822521982a202e4015521785da0bf472e52158aee18348ad521385420a9c05a82d8a423011c2f184c90929483e7788eb50cc23bba906c2cd009603b2905c60d10dd40963559024a41338f4691824f1cd1383e256861899e333c412d825504be336a678ce0f04ba09446784e0f9c1e337a903c5e906fe1a92902c01301d1480e1c6920182a60d728ffd1ff05660b0471051ff9ad60abc6b051fd802200840be51fb801e006c0be51f983ce02e40844e4984461a641c34e259c4a0ae415e8e489c4b38941618ec0a3ef000c10251f587a20f5474b51f38196) (ReplayFast.packedGroup 6 0x34ea4c0c4271fd11ede286850b0ab64402375c647085e0c544c0450f83c607842ae855f0b0a161c2878ff70dd51e6e26b852301ea168406581c303ba1edc39d873f0f361c645a24dd59bfa0dac6ea543b82c2463a8a6d14d07114c8e1d585bf0d624c8a924c467078d107e924841e8a27164c28952b5839e4ad28a5c6b1229546062b89180a63718c498d528384124a0a90dc59d2435476601391d8a2b715dc8ad4fe58aea3f92a1cc55b0dd550de26d8632a527071c7e78f930d964a4aa1acf031e02194c77f54338c021dc2a18c0bb27594b5e222900d01e64b5a3dbc0f50f6e142aa17c26f06694a467c98fcf0dce1ba42c39290966324fc03c8b30a85b11cc23785009a97352c0918daea85714ec29c8358a53f1ba42ad929ea84303e4a1054298c7e500aa13c01f004a11c40848516a1571ddc7c980f503c607842ae90aaa84b06240f1540d87865032a11c5fd0d694df6079937ca84310b40f1541f84360e1280dc6e10d26406c2e7516d8a6e45b28a6d14d070950762ff864ca837021c9c554198a721a9295ac34f25694b6e10792daa82f02240df541589b21462a09c50309fe151c8995411831242ba3cbc7210f2d503e29d853906b9503604d81be891b12342a5498f81f2263a89fc0f5227d502e18c80f3088a190c1815409914e3fcc863c15d218d401e03c9006a80f18dc18f866ea80b1a1435b5063838e418aa01c4d922b950060f083030ed21cfa284c4d701ea1422831c0f320c54ffe3458f58a013159c0c89008a7fb0c4c0d553fb894e15ba898c64122623cf29fcd18b0c354fde02884cca7eb2e341fc8bbca023183c80853f382c215129f8c2e90cd94fbe21c8ba0a7db0054013817aa7d7160c7a944eb89d621d29a4d3490f694fa60278182a7cf176410a527f80a249fa9f2c23900e1408e3979022a0a31aac82853e381c6423a6bcc16d1af14f8679593df9f261e1c9e453dd82ea01529edc3c3051949262189248a29f0ee48a753d98386057c8c753d78d22452a9eac23925614f4e0788f4ea7a3296c0b18a9aa79f083c10683e2a79b1a6c37053a383864e8a9e5c78f279310b47f453c7888a078255dc5e30c352a7e30786ad20221fec814818d087e2a7a3bcc18d087e1de455d53c58a4a127407c86fca78701240be47b78f6e1d0c0ee53c1903a40de3e486b69a6742f46999036a77f191418153bd891a13f27a0c1891e8207729ddc695068d4ee602f802aa06b15cc81a53b78d0a3d629b3c0cb08ee1f525e4ca99151611dc5494bc5978a4d9c5e453b59322261423b89889af3073c6bc5031885206348184b1f861e2c7a9d9c4f103b11bee3ba86fb0d1d49ce02580b5059a49cc151535fa6be07829d8c5d304314ebe14c83eaa2a7071c8a946fd8c8a1bf29d6c069021112268df80e880ab12243ff91bf23b6015281bc59b206d4eae3098552a753038c28153a78902134a245c48b1fe14e963518591243e459237ec66d0dfa14329d1c42d062e40c217dc54b05f63fd29d0c4530ddd12e630685770f9212e42ad900e9eb314ac7ac539f8642115a9ced2d113254e6e307860d16454e6638e87c2a72b10c49ca4f598b3211dc3068f58a72f0f0c99653958d56205c2aa8f82a1271acc849539381e6111496053918ffe06fa5aac3230c1e2d527acc5771eb14e2e0c9938aa71f126c3e3538d8326026c9c5c3bf037d4e2634c86930b9d4e1e3408f44a0e7128483a84cb0bce1b8269fc6ab0b52071c21e86cb0f9e34fc078881b1e9213543d347a18ae61e82817c52b20e5108e0e38423205e07829c2cf391a7d4e0e218831501e6115c96087869eb315043df8f5d1efa1ff47ac53818c1e154a7c1cf830d754dfe1f484e58c6213929bec315025d3c6618a818d1e314dee21890bca6f30d0c94052d3862a4b4a9bbc47500e64dd266bcf4b1a7603c466b4399873215ba9bac4a109994dce0c49354a6e3086c1e54fe788e23f9a099c52d02654d063439340a6df182483a536d8e2604c29b5c713025d4da61dc8fbaa27346fc9925075894241d469d46c185060f3225cc7c90f461b0489c84b8a6cf11dc5e753658f16115a9b1c6091a7543fe2bd86ab086243fa9b0c60905194d7e7ca812e8aaf155c3d3535d8f4e1cea9add0a117254c5e1dc821b06564c5a041c083005549761f5925d07d14d6634b8ff4a6af02640a45355862a3c629a9c6970dc14b167c98fcf2589069e356857b0f0e1e2c81487c90e520e4484c8367034d4d46306852b0cd94b3629080f92599020e3f18239010604042548070a69f155c79e51678b66459a9a6c3691c854d2e2e085cb0d6a4ada788c5cb0b8e11cc78853498b76170c30c53478b72170430c5345a31618629a1c5c104894d063428b9c8a3b170423885c708e6147299fc5bb0b86186a99ec5bb0b86082c1048619051544b62b9912ca67702c499b533983260eca99bc05f0211271e4e3807b120545160299144a66b16d42de861aa6670df4998c04f045d40868108443072143fe35d87fb1f263f3c87f8b3aa07b01dc81e532f86323aca996c21b0719480e9018386a65716d42db86d6a653054c1ad53278d5634fc307918ca61b183498646a1831243c2121c6750d4216cc35a42418482090c0368604a64b3fd485a854aa647091403683ae8c7342845cf40cd8c720c7c0668d74a6431fec98fcfcf1021)))) (q (q (q (ReplayFast.packedGroup 6 0x13dc41c881f023243daa41c7431046204269bc1c313a91e6e0c4879a8af316742bc8d37078916062c087c6a90310b4979547fa3b6464aa1dc6811f91153e2bc80790a9d4e66105820905154ade0b08079230247ce9cc91f287db070c07992b687cb0f941f64f218cf23c8288cc04322314ade18c80cb26bd39a600f8029033e4ada12dce6904b6396a92bc39d24ad4bce0e18575287540e60c590388ef7062c3e8877b1fd506c60d8856e898301f40b084c0a4d34bcc7f551298386463a7e8c6470a9907be0f780b9170750fc087463b809a2e0a23fc5e3225105a629f85d7029a05a431d847e99f30064073432f85060cba5d8c14d24d11266058849895fb011467c4a07855203aa01ec53f007a053433983671fa1262e54a87f58fea2bf45d88a0703f2262c9efc1c321674f7c8594bb18fea2bf40e1857b1796520c5d88bf8979710b48c747f5952a1fd45e594888feb1fd40fa898a97971014a438b9697630584a3f47f5952a1fd41f98bca8feb07cc5038a95062a520c5fc84570f161ca4a40818b1762085c2028b96897f12fc3fa41a78316069aa44c4271761521e20683f317f2085c5e5548588423acaa41c6d92741520658990af28ff2fdc0ae815f20662e5aa3ec18b0b054a4621892908f6f1d0c411873f0f6603d432087b6a01b507479c900ca5af206c39d92d6a35710a48d5547b832a15ba85fc531217e03cc38987171f261e8c25f81e2a8f31274293850c8dcf1b2c37354779ff6415a846c5730d0a1aac846547599061b6c64343478d9a0d1a1e2c16107894fce2ce93f28a131b14350412d81961424389812ca8e7010404f9471803203a288fcf93223d51be2ce816103b112ee25d815d034551ae04781bea83b03cc9e3539d87c60fa40e79220a6fb42cc7ca937ca16710b485948178312205a9b2c72926c925b64b6861aa70b34ec327534d8bca4fe2998c5e926610d561bb8354a5f3083c10583aaa5cf3a8c1788e74a4d71aac37452478c8651ac9e450fb890213ea843c445201a3ce44a3506f8d1644b235cc5290d7140c60e19030a0c302cc074503d803a008c0865009841e08341f646fd8a720d6a18dc0f70df90c2e18586a706360c7c49d4e31817a04326eac6870d162c0a162c2c50bb2491a558c56f13273d84a0e4991831e40224c6d3870d6d260e298860d1d9525e6307903c92db17dc7b8862292cb1aac9e092e892b737541b6934c92930dac718493f86ca390a497c279156124760158fd925f1240e0f6926a8e4706d42b7461f8c3e1d7c102800300121c8a30fcfa30ede187a2f8c033248217c478f48398c8214a436290b90fca180e3bb8fcf1e7a156c3714307a73a25e40fd8603060e2594481818b273a25e44c981f7215e43ec4974603a73a25e43768903123a057c4ad815d060e264441c86030826252241cc9930d8a0c1c4b2857b08824142301d39d12f21824307860d127e260c233821b06524b9a183c30712b6180c4c884111239180e9ce86ed12f10c1e9ce897903f625b49ce8979088e0d0c1db883912060c1c1c4838702ba4a0c49f898d125e41340cd8602931b15ec83686ff100e41844c94307a73a25e418385b30b7e1bb434f4307920625b49ce8979088e26343548993060e085c837892f03822742183c681273a25e44c8830703ee24ba183c57b12da4e744bc8447076e33a41198343060e0f8a4c6c681120615ec4b6939d12f2111c1db8ce904660d0c1f19087125e1bb44c8830793261aac1498771088a202c321881d103e1f243b486b7060e183407880f913063d2c4c6524f84de493a4b6c96d13261b2c9ce897903ee07ec4978903087a4e14931546d8d563fdaa35d2910f0d432e86585cea8d30c5c8c8406f80de0912a33c643252151960d6814f03013ca62b38f28a8c71ffc992527581ba03940154b318bf63f1a500c5370a72162c2c69274938f271c598807d00ee260a4e3c9c7140151862f18496a137178484d93f8a8bf0aa4197434185860d02a2ec193212547fe0568f998c4e081271cc5e51f3137e623283349bbb070c3bc4dd39ba60da41b583611bf1374e6e9836306da38e26e9cdd306ca37728efc019002202726abd1ff058e0ad46ab50218cea19ec1c5433f8ce60cfa809d1e123be13323fac57920251e5e7f3802b01121332301c3b7068633a41d786031f8d14263bb8f9303861422347c6af20410ac6158847c82d3053429f867302d21fd4347447f82d21e5c23f4167829a059aa2dc5e722513c861bd8f20a8b3006c010810ca263148489852a98a424aa2a2bc15103a551063209440a8ab070c3568778a8a70b4ca28c6e11e8a1b3c153544f9f8a1cbc92085af067d513616a8228a8971aac3568b7aa8930114a23c5e5045d511629d85350305510e33c8356a6630e0c998504f80b200bc08b807e9ac3004408642eb85c60bac73a4d599ac2356225fc5550aba12fa34ac1fb0f810a762238ee106860f8c1d58385070e08ec11c904f0d3a1a5414e85ce9dc3111c941416b83aa05aa317c62f0549390e77083611c8551063bb8fcf0f6d50fe28a851909520422068c03503aa0342a1ec37f25ed44067118e3d04aa384a6b0c2b905860b046ba4d599ac20af41638d589ac338b415d8d60a0a718bc150454d89ae148c07b850b0a9a414a867c15102f53fde217907c9fd314c48674b458136) (ReplayFast.packedGroup 6 0x7e46ab885302fa23b40b08e0690df10ac0ed8837004a007c0858d9f107d21160ed886f108a218c46f486f8d5610c486c882119ee03e428748678dda10ac0ed88370b8e170446c86490c822114463886399e223240ff4845895a149430693471e2520be89f882a8ccf4d1c2d2920b10fe21bc32086ab093a1ec465b87c68857221c431842b108a219c4448d571172058400b802902fa20dc33388bf0b8e1704324864103ea382c294882e911310ac4318887117e219c42288bb11122c4445c488990c610ac41b8887117e21142bd846f1fe21a0497e442b8cce009400f842b111241322bcc851107621ec47588e311ba2334291849d08ee15e2442c017005205f441b8851107621ec475852902c23cba375c685239110ae41b8667110e10ac9a545a38a960e047f8442b830e073478c81f50b4610ac428840d108510ae237842b0dd62214459854b1fe21ab486346eb8d561034375882a885720ec21588ee8b4707dc0e68f1908de212446a88af10d61ab42d188d10a96431c7f8488983ea0432443c1f30ccd1ec63d8881d0a0d1f16356818b0f89221647688ef10fe43a44294857967e236a416c343076e4532333c8910cce4b44442466790ae20dc2e385c1112219243208e17105a2224333888690af1bb4446482d9112215c00b802519e2148441680e90196363a78cc4730a6e4a2a0f0c1c303c122c60ea812e885710ac4584f1181f24f1a737c1890386451a721c64708823702464c46f08e2132c266809b252d218e46483cf002e00a4012801f1c8607ec7888e6f10c53c464648e4308023c4437688ea9e2323240fd83cf1cdf14dc01480251aae3c440fb81d29c87390c34286c70ae620dc200887f0c824092721c0170a7a00a4721817d119220dc7378f1910a205847c58cf1268e237430685251c0d3e2e41b883b0a523cbe41b85c70b82192447786411c153c6637688c89cdf1bb443d4e4383f623226d3c0c528dd04b643b830711b601e40964b3f8d0a2372464cb3f19e223241f9882b064e4b0c43f4d9f81ea370a6abc46f002e00a42a58ff118431a6c0bd4b3f9192171c2e08649268e20dc59f83f310fd2cfe3208b3f0a4a18347894b3f87e621ba4a4c6cb1b3123264a488370b8e170446484ad0a4a4d1c32686451e2523a62a591951fe1232646488e91065252646488330c1a23a667888c691cf19146e248c9906e236432086cb21e6206c2e385c10c9204542d28017004a21ac0e28e17119203a426b80cb0b4230843d348e59b4e367c1798dc4919b214403c88dc8a1b03d436585290a1922de6e08e6f05e23a6a445d28f1aad21ce4a48e428a1b1d0c411873f0f66190421e94390a1921363659222906f23a441b884d1fee1c9445b888b2822239443948b79f16239c79788b71e322cfc4664ff79f16239c78c88cd1f9e3fdc4458f2f203a22da797c6d11e5d3fde7c98837109a3c6446681890862251c4394f8b9e3223342068872967f0fcc439483790e623a435581f31116070c0fc88371e322cfc4664f2f839a45b278ccf1910e607ec42681f711162af44744f198dda239a6b0c27f28912396237815d02c2152c4724b718b1a15ba5b7c64517d1153e0c4854e969b07b499b4b4b85922bf25a4c27b28792d0e0788f2e967315c430694048f53060c0078d6089eb1ea427a49d7903a20424a2d32120211fd61448b6f052109261248f8a8c07190430145838fea25142c189d6962b1834828458383ee1a9c0f992d113b2252c0c587290b062c4c5b849d78f821bb44e7d0f70d4d1fd63fa8b150d4e4b445a849458f821bb47fb87f50f82251408a81ff139e3c6435349cf8d4e28ec2028b3911262d342b981c316a2275ca4383f30d562d2c5a189cf0c864a4493587fb1042263467b860d03c24f4c5a349cf94762d241f6c52f07d9251683387f5253e25140fc89cea53f3fdc353906727c2266c0fc890ca0cf3fdc353926921ed2c5637687c088570c9c215929f16293fde3e086ed0d4e4b445604f7da01e1fec7e78ff693af10a42188b508feb1f044eb87f50dda07e452586a7129a07cc9ef8ac08feb1bb435389d91efa253418a8a4b065a0ccc9628b6720ce4dcc56083150a5e14a43fa8b6d1e9e07b42028b41042e0ee4a428b58a0cf292c37686a7065a27647be894d062a0ccc83352c58a62419e75a83b9080a2d027bec6ed0d4e292c93481f51581201626884d3090a3f9a283c49d0a4a190428390f2897f01e43068531201e200c4028f7d0e9612fa80fc15f0b3a41ba1a3c693068d2dce79c941c96af070c59fd41d0e86208c7fb4abf8a62226a4ebd2d113ae1f02524c57b203e41b24ebc6ed0d4d226e21794688f83226c4eb8b730d564d5435387c116ae2c240fb8abe8f834d543538b7303ee2afc222889b13ae1f0459f93550d4e07dc55f8b730af64b14392906714911f069aa86a703ee226c0fe87c0a7470574a085355a5a22dca934c18927452d3e2c984fa92971e2c4c0489d8d620d441d7489b83f61bba3e0d3550d4e2dcc4a589d7157e062444e889b0f824e0c5a783b7053a49a43a0538383124faa9aac9d7157e06249aa894a8f832afc9c187c0a90f14a4a43548981964df294fcfcf0eee1904294929e825b148c09654878862521a2abd2530aae206aa43c6410f6e03d428750f7a5a2292a41cc64321e913de88d84d70c82)) (q (ReplayFast.packedGroup 6 0x286c48b8753a72618d444b47478d8a1ef440986350db919c64908a8d15362a7429784770c6a3c322a2c5450e0a10343388bfe8e0b2bd41f6897c8a8b168427385450b561c142d6830707da2bc2382c7b90f7e3e4c3f481e1125a2bcc32190b88a8b151420686718ce207844988af7019614bc6c346718b42139c39d873f1eba1c647988985276a15c42a04545860e10341f68b02817b07b409f8903000a11740ff80af0d0211443388333066a1bdc05880bd09fe1c142a28bf5081a2f82382cbe5081a2fe22a2c54515da2f8c4ba870383861c06362900c8a8b16742068afb13122fcc29892d7038615c47ae937d03aa151237ac98b17c919c609f845d0ce2240c0f6813f258e117400281ff015e455434086f5066a3d0c50e8a911232298c5498a7b0ae2166c2988a9510924b5c0398f5d202a4e2a37bc3bf042a4b1c99b93ad27160a3410d81828deb2a145308a311482136427f83bf016204d416793ad051902be5a280ae8c4b15bc2cb806b23f1187e2798ca483df14540f785108bb716cc2da864a8bb313c465345af803e009408445ad8ae240aa2a8c45d027e0ccc0f682d7286215422d5cbd514f22bac1f689728aa3117409f83350666001416b85db051914462b185110b2d0cf66be833d1afd0f765ed847717d50cf62768d7a852f14bc2958954842b006c0108108840b24fc43942038ee20b5a040c5e10d49001622e813f066a09e41418285066607b40ff8005037e019c437400588ba04fc19a8279066621ac22e813f03da07fc0d6887f066a0a0c17a8903110e05dc002856520161142002c1ed027e0424035887f08ba07fc0d089030ade462c354835f021201ac02b801f003a0f3c19a827905060a14125833305520bd430492c70612107407886ef072e114436c8e491e8a0d1c1c788850c32173c34083dd0a2a12b49578625038218fc2738215000a2222004c03304264964040400584060cf4002829700121d7c102800301021c043818fc50e8e49041098e1080131bd43829241010200cc7084005800a0024040926504090cf63b986f70e0e1d848fb8080840715442d58ceb19f6187c10185ad0ea61db419e45ab90ce1d4c1018cdb0bb2187a2a8cd1d19e633842ec863d04061bd43ee42158b5616bc2a888890ec63474670863d1f4a08523b1c61f067a33ac3ba85f38fc218f22a8c8890ec616ac10287cb060a1d9c3e485f30aa21ada3b1c5af0b561d7c3b18fa30ede1f84913833d11191f2e001800901021c04381944f0e8e1f2c913888d8c7a38da444d40106061d9c3b487c9103e1ba458285730d6d221e084801b066a0a1496394452316221c7a286ee910f3ccc7b19374910b007c00e859109be173c2f086e090ff117443bc1ed089d21be084886b816202ec16b48678eda1f2c19e85ad0c790f76a1f85f51ec2192a1edc3dd07b5218e3588fd690af054c0be48519aa235ba427c0f3131d212e218924690930c549c980f326d90b1601b82c482d700d40b547df86321f7a3d7c59b0f5d0bb601f82ec908b15ec8c345db81762d3201ec5db00790f162ba83c485631764158436786ce2ec209ac1352675210e2ba93f286830da41a0479388e61e4a3c2c6d30f09199e0ce86668a3b147400b483b9c2a005a289c58b0a2520de0228b48906b0b3c94444e581821392419c577200d20be0c592f490570ca49754825a5f23ef23efc0f7259d1f5e2908cec8f6f0ee494147af8ae624d2347c18d0d1d1e4ea1380168f0b1ac49eb466781164f522e5c1c30b8f14bca4445b993ca058452d45798da6452a28fc27d287911be31380ad0f261fdc3c28f9d0fbe1c44102863d08020352176c5df156a080212dc04f06fa08a212bce3d04ae384a126c25b049a440212dc25b1c25093612682511d6d0b9e1738e7b05da3682173c2e705ca3732215ce611db20bf46d840178856211433380170386147c2bc88d510a211bca4088ea88df21442bd846f0a9605745e54579802e147c2bc8849106e10ac33380171cde1d0c411880b11b115e620686668a3f20dc21588450cce005c0ed85cb004a16e400f92950d3e07e4085851f11aa2344419868501ea14a46e3451f83f2147c206883a8a3f1034a4388ee825b086c7c3401783fa172c42285b9002e1a7c94a842b0cce076c41b85c7004a170400f810b0c9204b407a852911cd04b641d8825157a20fa014c189210d005e2378ff1108a005c678802903f62212014c8370856199c00b80290d0a007c0ed802519e2042c2e385c103f61924096883f1f92214a096c685025a2c44412412d81ea19046e7402999e211bc7f881c3060e14a40fd88ed109e1edc5ad401788562114333883703f611bc7f880171096215c46d8fc903fa20d200bc46f1fe2005c01491a9025a385c470412d8d0a21440b087d703fa20ea014d3470c1a219a00bc46f1fe246a42bc812d0a3e005c2378ff1005205f423b87af1c0a032c0fe8161104915e6273812d0d0a07f42bc412d909e07f4096466790c607ec422887b085620dc2e385c1108615ec0c4887f0c921b146cc8667103e208467887b319ee20ac294882e8faf149c3eb486390d62114215887b10fe1aac9bd88631039219e2928f1490c721ec3e48729206a21dc94a8a491085211641b842b0dda219c2e385c10c922114320887f03b6005c0148863268e237c292860d10de) (ReplayFast.packedGroup 6 0xc46338c13057600bc1af803f189e163c2c681a1017a30ec01a81d518d60dc41bf83bb18d20fac63b814d02ce19cc38f87210e5e1c3419d8fdf07a230ac02e8c6c817b00bc01f8c4f00ff0df4635402f8a7614e42c6858f005e0fac1ac83e9072a31aa017c03118ce14e429d835b18d200bc636845507a201fc05e8c6b180600fc627804b08b231cc067862508ce2ee203fc53b007e313c29a93e9182614e429d835b18d200bc63683d1187607541b18a4e805f14e429d835b18d200c4633803f189e05a41c7829718260aec635839d18b200bc022804f180630ec12981d506c628e410e8a28805f304c0188c67007e313ca26845904f631cc6018123005e01fa14bc03f189e15942b3804b052e0ec437b8269288d0a5e01f8c4f18ea012c0188c6708b20a5a0b4c169182600fc627804b18d61bdc22cc27d288d0cbe63a82978cc231ca067c56309a102f60678c6b18ea00fc627858d0a6a09ec41b80bd1f8231dc3708c3b18de1b6c29f8b9a819f00fc62780cf04f631aa0b4c0c50a7214ec1ad8c69006200fc627816918b20a5c6358265065e0b5412d432f8062319c15d80c51876075416a8a38852f00fc62780cf04ca31aa0b4cc6b08ce00c42d58c6680ff00c4633825300b600fc6278535046e1d5c383807f095a12d47d58c6e806300fc6278169007e313c2c7858d0a7214ec635803106e20d6c1ac822b872a0fa2018cc6b007e313c0188c75059e304c2c5853518d208ac1be837f187631dc0ea86db007a0a5a115c03f189e00c463480cf0b1a163c1f58c6b18ea0b3c609858b1f8231bc28084f3170208ac1e88b8b08b231b2115c58b1f8214041f98a54819f00fc627836306ca30ec9988c76806300fc6278031019e08ac1bf8c6a819f00fc0b48c4e806300fc6278c770062033c0b4c27518d5033e01f8c4f04b631aa018c03f189e163c2c68535187631ac13a8fa718de14fc0188c7324de24bc609837118d20fac0ea803d14e60ffc5234031987600fc6278c6b04ea3e9c637853f065e300c01885350ac6182425a84cf16ca11940d080cf1826012c1148c7506be0dc40b48c68819f14d45b2858b018a033c27e8bf0819f033c54444658ac60cbc30484cf180631bc25a858b0a6a271c0a28c1318e213f42778bf0865f31ac01f8c4f008a09dc2c7858d0a6a50f463b80bd18760cbc8f58fa706e231bc63a86e118d20fac29f86db007a2f3c1fe87c0865f00fc62780bd1876011413b943d18ee16342c58535059e304c63a86e10db6075454c853f052f31bc0c0c4ff228902f602285350a760df40dd8180807f0cbc635803f0502051c6fc403f807e31cc2d68c66807f02f401f8c3a817b07bc197403f98e202f4154832f0a6a4874637803f0bbe0da410c874d0fee11942c582970922304c27e81d509de2464298846a8923162c02080b109f603a214bcc6f0b16158c28b8c7509f613b423584ad052d11962328211017a0cbc0a382d088cb05041974463895a0292197c32f1806319c2c5853518e219946398463095a12cc63785e328c2124402684fe88c731ac094803304b2118c3a687070b5e01fc615805b18b209c4598432f98d6119419782830def31cc638865f18e90cbe197833488c702f41548f1f042617742e9835f18ee1d1c639432f828a304c05e8c03055231ac2c5856318e207e40fa813f1856145c197846318e6134425b8b2f01f22aa2231c623079a12b41af922f209d0cbe601856308c502f62b180bd04960cbc601846384ba093c6398c590c4617ec55d84cc865f02f412584630e0a051c19b40bd8e0a31ac197803318060a0405e8740865f118c38283330ec20454635870508c60cbc63986f70bba1d0478f828104d61d346018c590e0e016c312807e8ec31c140a282c118251d7e2f184cc8ea714fc2798b6888c71c142318c6a8def02f437b47478a7214d404046f798ee1c14635858f0b1a119435386f706ea0fac2c183f5081a28f237bc5350dee1a8a382cc67057231ac23386ef0def1b642c145ab85ca16aa338d1fb0489189625b8c708b5f016408e807e8b5b199463845ab80ba30aa0f7c5350a76010c0f74599808214dc29d80b12771154628b864e852f25fc63841ef836e05f205ec2c3055e31d205cc0b9058e0ad46b240b99aea0acc744400583da04fc22e8451071e0014057c2a90665001605c853503da1174228844f027e240c00281ff015e0cd405e84d90dde1b448208f4509f647e493f941a817b07b422e8451027e07fc19a83bf000a240c05792c7264a06dc3da817702ba064c9648535089e16bc184841d01e21bbc36887851e8a1a0434b85cf09be07bc31285970c7e1aa40e080bd0aa2166452d8a5514a60a5c44d45998b321ba440d882119ce33dc0f08acb208a249a2ccc6f512be172c5694551880a41e43748a8d0aee3e0a05ec41d0b5602f453d8a830a56464205ec41d017a1ba440f88210fd233dc0f0935115d902f620e870517c902e60f6845d017202f43774545844e0e1a05ecf45089d02e60f6845d08a2113c09f81ff000a02f436c86d10b060cd41df86f7016202ec05c85511f1a0faa05ec1ed027e240c002845d03fe02bc228841d017a4b1c8aa8681061203c419983350dee02c42a286710b320c1c54c8a210b3e1b143a945998b321d1c48f8a2315164b5c7ae85ac8e8f166436287470b5a))) (q (q (ReplayFast.packedGroup 6 0xad470c477385720b0c95e476f8ede35b415e8d7e8edf0b1c15d8eb88edb0d247df47678da2414a3b1c0b5054919fe8ba822c86971b441a58693204219fa3b0c57b27b11d7e3af8e7f0572386a3afc2af0556388a3abc015004e05f496d47539d5a37a205cc0b905560af415d8d6a8e9b14d42cb47478c863a6a397cfa128fe3fc2391c15903a51c86010801301cd1c7e84e82a48e1f17a45b1470d8ace15941d74229808a08a2385c309025204746a547078b664382382c5e50c351bf632785db20e91be6322854c8def008490246f18d8a063487846518b7e1bc2312d3930c861f94335461f927a18d44a045df87c646b41f445dd8322505a2ecd4590f51174e2be9024862b0c5421390588b5f1ca4417815d108916b630685310cd916ae0bf8857070d0a861519071054207442cb441f883e16ac219843f15c516ae9f78ad68aa30f0ca3545379fe227047fa446b8bae00e4235449181760432232c5d304ba3c7a1cfc39f0add11562f282790c35106e34e8ff4882b164490f43d18ebe188a1cec00f222d0cfe07184fe867708ec1d9432f82ca057c4fd430f8022439a171c60507690b46168820485c308242f58fab2126173a16dc4a30e450b460dc8dd2858b058c53f42ad82c61a2c6fe425f8bc617847f8425982be44a46ea8dfc84ab14ec37e424789b2202484741238246187c6564219877606fa0c0c5650ace492a0b5c4670ddd059e29c85350d3d00fe01f814d829a195c3318cb0829b32ec32e8cac817b312465e853f194d02a62c58535030100fe01f800d015202f486f8309018a0b6205ec58b0ac61542054c0bd007e0034106862d04b202a40a68247188d053615d837f06e208343168259061214dc29a853b0ac607540a6816702d6291c15182e50a7e006461891451f563e9c18c827b228624320b5c58d04361b840b5825505ca30ca0b5ca3505ca1b6c61a416785ca30da0a6c20d0c5a09641af858d21be48dc10d83cf0dc2053465e8661197105360ea814d191e324412a9230829b075415d80c50b1614d40a683670ee61cbc37c877d02d6106429f86db0302329a054c2bb017a059c12f803f001a0dfc1b8835f18ca30e462d81d5015248dc1e78c6306ce1b6c81140a983aa0aec05483cf0431097e1329256843300d46328c5b18520d9c7ef870f0ee502a60ea803505760d7c2c6825f23de19446328c29043602a408c86e118c61b6c51a830f0835059e05e8371007e00341af858f0b1a0f9c91b825f0576086462f8c3918b630a422a803503aa0f440b38fde84bf18b410685390a6e18042e7822723dd02f601f800d041a18b412c80bd1931096629c85370bea17942e742478cc2312210cc2e305ca30ba068c28b049a1d02055cc970cc6326a01fc03f188a198c624403f83aa0ab4062829306120b542c584ff148602ac1af8535043203441b88379228a048c6558cb3007e3292091c4ef0bb1034601a82ad015a14d4091812709de13c40688c57194e32d4385921d1f46303412c8212824714d46558cad18aa0b142798123194a4874605421986be0ab4062829306120b542c584ff148602ac2c68219048e0dd437087c104be32b414bc6db1965097e01a82ad015a049c27880d118ae1c2c7d193b0848f326c2788c96843314d4523837106f2451410c40ab81560ab41498309187e075464680c50b16324416a84ff24b5086664e853f1929081e2ee821881570f542c7858d05260ce41f5820718820f542c7858d05260ce41f580ab040f0ab40568293061203141af81d5147a0b4410d8a2d06220c3c06881678f021052055c2e1189602ac16d8c38815702ac03f40bd8cc2326a055c601229e3f1a03fc2df184d017608a802e807f179401f80c5001a0ab418482d5018a11d42c585010a6a08b40278c410ea6326a01fc00d04d20b6c62e4031895a188a017c4690669003601f8c4f005e01fc017803f189e0034635837f18ee1b6c63a400d98d600c46338c75057a017461d803f189e0034025802f0b1e163429a837106fe31a41f58c770dc21f0410d8207017a02ac1f9803d037a0504637809d243a018c6398c5904aa28d2055c0bd007e313c017803118ce31d415e858d06fe1b843e0821b18ee0dc4634805d187614d45f580ab02c206f44fe40bd9876017463a803118ce0af4017803f189e0dc4634858d0b1e0fac1bf8c770dc21f0410d820702ce31b4113800d0412300c05e8c73048e0fcc595825318b217ec92b8a00848f00fc627803118ce14d401e8c6f228a038c6388129123d081e0188c6702d32c7c5e0416788aa0f445e040bd980600c4633860904be18940678b32815700c4633800d007e313c63a82bd0db61f0429a803d18de4514071891f064a28d2006c00d00bb119c635400d8062319c60982bb005e00fc627800d001e089402282210e821a9c601825f04a611546398c5918d631b41ce8246801b14d429d80bd02fa003202cc13b260100366358c13187607542c7802f0062319c01f8c4f0b1a14d41b8837f18d20fac63b816718de003490e832e801b14d401f8c4f1876163c60981d5005e0dc4634858d07d60dfc63b816718de45142738673029a081c01a803118ce0aec1af8c030246035c38587090ede0cec19f83d1071e31b402e803118ce304c601812318560164055800d029220a20b3c53f007a29cc1fa8a7e817b) (ReplayFast.packedGroup 6 0x24fe9e18049004203a249ec3f3080a2e1a49ac50309fe120c886492f89b2489412284a70c0242c248cc21b2502240e852838491df1eac491406f8ade181403748eda6ca44d2475c9691e5624ca46dc20b04120a2246cc19d0fc63f649d7440d8ae24d9a204c409081a160a468c0c526f915460b98550919f16745898d0507890cbe169832f05a920be2df882e91633e94158430581ee14a418281310cda08cc0399360911b0fcc20289da905f17143264107820e00aa3cdc4d70a42168432185a7038a412c365882e8c1703dca3c412b8256182c3cd81f3110f4b44582479b838607e485983068df708d482b90108ce703fc038460b825605ac5f686ab03f20c1c0f98af1093f070c1b3c44511b504ae095874b093e04ac47686d907e60d9a1c8c5291e050d9e356857b0316260418b84270f0e1e2c0d38f8320521f243948391257e42bc1b386730c161bea24fc12b093e1d2e9688a0a893f04ac476849f0e961e6c9688bb48f37085c968840517391d2e09592d111d5127e09592d107e62f42095c16b02562eb44fd88ed093e2efc368879b060e1e945ec874b10de2fb44438be720e6182499090d2910f0c647e8474b82d604ac5d689fb11da127c5df879b060e1e945ec86d111a2233c0ff81cd0e962f9c26c8f4f20820414083853b0056121427d474b82d627ec0958bad0f360c1c5f6852910220c6407b874b10411e6e44388d8893f05ac4fd81c5093e16843cd83070f4a14bc5ec8bed086e43142ab881d0c122f9c394909f1a751be618c86f8893f21bc3cd83070f4a2f645f68437218a207440f86090e521ecc38c849f00e634ec2858be68f3723649788bec825705ac4fd88ed02562fb4355888d060e12fc5ec88b110de032c297879b17ce12840ff904d042e404c0bf8b8f058a354a3cdc16b0a5e27ec5f685050c821e6c578821702fe2e3c162864f1c1522c60b588d1119e22c45f384d91e9e12840ff8105020e085c94d817f171e14ec162802b188212148f383cc91630c1c0b58bed13f61414294864111ba2f640ff819b042e07340bf8b8f058a382c62290931ed522360b58bed0d5627ec0fa83b715e104ae0b58bbf038a27ec5f686ab16122bc4095886f0b4207d4183852f0aae2f9c825888d0632207c45d81ab0e322f6430486fd19ad155e36585a70aad04ae0b589fb17da1aac5848af103ea04ac183450b8632142a095d04b103e1c643d983190d5615ec82184bf0c122f642858be71e9e34ec84780f10255142e322852901ee142c842812e8e971d2c38d88b11089237629887b10f462372476c16b0ddd23ae9348b0491cf05ac5f648e383b607fa470d2cd222a39ba46fc60f2546157c95f48dd8af601e482448d983ea2bc246ac4df0c65219e30793fc8c4b086c985859fa3ba0b4a0b5c1fb03ee05aa27bc6ab0a5e18d4362859f09ed05ae376816b10de219c0fe83070a5e288454c863515360c6431248cd8d8a11142bd93269173003ca38486783ee1bb443348b3888a0fb2433c867141226ec0fe83070e06282a433c16b10de07f418380cb11662c0c2978866916707f4183816b10de22cc58286430d8a0c6485c87e51f9e43ca459c3070a5e032c433c0f310ce46c2457c43f07d920be40d881f0f4e1ecc9a7450d8b22164c1f343018a1a454a12ccfff20b643d20b5c6ed03fa0c1c180816b115e2a64532846708c211a454d86c508863c9477381211d6505ae0fd816b02fe0c040fb88b303f6492435181f7105e28248c28b9b0af60962417c1c3119a3fe42088b7682d70c040fe830703ee20bc5828add02d6118423488d8905f0c040fb81fb105e2ffc5049185176605ac46a482f838607f418381fb0e06282c5da857b087e40ec8c7873d08ce0574417430183fa0c1c0fd830113522a6c457911115310c0645c81f703f60c0445981c311ba2ffc4ea8a0891bb070c0fe83070e022332180c1f703f60c045ff8a091a6e2c0a1dbc1c313a10c062238fe105260edc67482330686411c0fe830703ee07ec46e88df0c860c6487a881f0ed20c0407880f71e9a2bfa46fc1fb03ee07f418383b7088e33a47f08343208e1c0c46ec2930466282c58280f30632430c39f8769060218fc32290b117f522e637688b914e62f3c0fb8ae503fa0c1c3818bd091b72dcc83e48d988824cba46ac5af1ea522ce4598ace919b10445ce48b983f622e2464c60d118f127418dc319063522fe2d7873c917714c498648b98dda22e454d840117fd22e60fb88b91352100450448b9a5e222e42008b0291734bc451048b39442104458148af83ee288244bc66703952236210843b17d9222607292ec910f2eb48608bec910b3f3c41c454381b6150a0d4c18b0d5a06a2439c44528cd21be4378af9152207dc5f08873081a2fd2437c86f17c222140fd8a04910b06244398bf517ee1b148438a9090ff0624875487397ee1bb49688be090df4b445fb486b8aaa33dc7f548679f2a430a424c84905860b1c6af48499b220b0472a482984a233d2272c4e507b5204e9388d589013476c86e443d887a21323fbc6430c8a2ff23e5ce5906c23b922abc94909ae155a3ded2490d460ab23dac06b0ac6165c2888e30865f012ca2342c5865e0b144d147a989e20cf23bac6750d6911ce007801901d911c636883ea802f11c42398515002d1dce3b9877505560af471047759c5a)) (q (ReplayFast.packedGroup 6 0x225c170454da7be0b8696882e08a0f1494306850685c30b840fc854d137e171c1f98ae88b8f068c09587270d023d149d0454d83ea0b8617085c707e607cc57442e18812171c4ef85c7034604ac18b93a105c2262c1f989f315d21c9c4e3884b0d022f1c5d2819b0a9a1b842c685910d9e424c325915c8a9b2f34502854c85c3171c0d1812b127a0c5c9d084531c2e0fcc4f98ae90e4e212c3408ba50dc20d1c0cd858d0b221b3c27f84fb01ca0b849468335077216ac99647278b3a1e222e3c3172742101445e85c703e62b4c204834707760d0c0f9888f1122064c36884530a8a276c19a8aad0c1e31ec9fc8eb68b8f4e8445e84530b8e085c0ff45c7a742171c2ce86d1080a27942dc91030e4d22f645e88c703e62622463c8bd0b8e231c0f98ae0918f4e842b986ad270e3e0a45ec8bd0b8e16749d088c7084e27b245ec5c7274216742b984570f161f2445e88c782c24e1c39348bda74227b49c3907e860b191418248ab8a522322440cb5d16be201218ac18b0629212e21388ec8f130584393cd2d0abe44b22e3c12b03474e840d188930b8e101439381f907e62542393c7270d562d5c3c4472787e64e8420285c70346224c5c345078c8219b43f287771f9e141a2e3d2d12742068c44985c7080a07e44af45c783464e8444987270386101442585c7172d212e9d081a31126212c20288ab11521c9c0e18a550da229845ca853111022e6426c88d109fd22069d081a31126101442588ab0da229544548a61172a468439383272789212e3c4884b03461e240fc93a11126220444bc40527c2253a440c789064e40c49d081a3112610145bd4789a5a21c9e39393a10346224c2028ad28e4f07cc0d1d2d103450f9683b93cc83470fcc9d089011102068c1f2857b206605744a58ae8834707d49d083e5118e262c44089010d363fc423a903302f205746ab81a313be032c29783f3222622f43c487fd0e4e1c5480b90af108a237c798841d030e2e9459080f1112d068e9d083e5118e262c44089010d363fc423a903302ba277c1f981a3178d231e0fa8881118e277e1f98970918f0f949d093cd0b2a1a6c7f981f513be2a144408d570a6a0fcc0cd88bd178e2be43068531118e2f324efc9df110227861f98ba493bf220448086ad07e625c425f8bc6834701e42969137034525562be81d8929710b48944901a5a22204446c3f313e522069d08f4707cb4b444aa83e5080a2bda1f2c40507ca4e846ab895511024b4449e4881a5a24e8436881cd090e14d4454840912962dec0cd84490f0a424c38bd16f07d10f9696883e5080a2bdc44043e587ca220420292d1172e2e548d08a910f161c5c3f3831708ae4d4417f81f51fd2257a440c40513be0f944f0852b113627923edc7b31e790f969d08d570a6a0f9424388a71fe612043ed830f073a4fb434884fb237e00ac26d814f147d0f969d08901111a355c4aa840514062b2457b83f307ca2b147bc88810da22a4452487b115992bde9348ad29593249c1f2895e92ab101496889e492034e8444681f5120214d4202895512be18341f98a9112a21ec40e686d120822562480c901120e1aac7be488da742355c29a8453022a223424388a71fe612040ff87db061e4fb434884fb237e136c0ca8a3f8b9e128c8c584ca911b0454229888d03fd280e56483e517292236501888d147e2bda57cc4d91486435a446c88d140628fe0cd81152742355c29a81cd0da2413422487852536402451f81969407045422981ff1406223457bc93d0d560fcc20284bf16fd280e9d08453078e355c29a81cd0da24a6c82084dd140610247a286910d2e2bdc93b8a09237e13e40ca854b23163c8423882cb1de92bde9d0864f15ee36046be86551afd2bde2bd8f450d022bdc5b088070f1e0c5c8004af7880a0754a25916b16f5280e9d086d90a7a10145018abf13c92b968df80e9061e44e22f8c24f0be10c6e294831a95bb0ee47704017802e470a232c13722c500ce019846488d713cc23541678bc2059a53fc37925f50f162ce83c491b705ac53f483391b64c4a14ec3b9053920ae29888328f8b0f04415454f8af61f120b1c16320dd149e293854e959f0b6416980b509112b2e7f384d095773c8c24441858af61f243948b6121aa061255ac6b3224d0b8e0e685350686066c22493cf05c615e636993ba87cb15ec0e190ff08621a047c2918e832f14d48e6913d0af2122c0e7819705c70f9435982e28433064c10c44bd8c1a15dc25e4aa99e4613f2548c7c922f643542a9494ba8fa252a544c18d1ffa3caa542c69d091529961a490a894c7097c30c448d82f21232530c53509024f743ed8f230f2d10f679c843c94ab05bc95a4a498a6a136482091bb039e150c9de8fd88c17191c3054a438d664fea51fc7b509b61a5c79b4a31891a3f621f2c6d507ca173a514d2810dc2083c83b4a21a8b23cd250dc4a71e99282e3b58f6094131b548654a058c8a2f324fec05309a5276e0c98343077635e410d8551047e49747f08fd9010e08e414483b1000a15a4959410789b2410427f856301ca03740838516938f14b495b49bb87724de2481c903070d1c361a18fe107561c3414d8605248908fe14d82990b9e00ac359823e8a8b1a642a2498f82e608941c2406f80de0eca120c23518f6090472d4989885a109c57049858d5e28fa4a4c06f0761) (q (ReplayFast.packedGroup 6 0x246c4c58e42944f26ac51389ac9733074462c47df97322e7c3ef8b96991f2dc42c783e6952b2a5431a8a9c98b3008462c4c8d9732257c4558b9498ef006c1ac478991e606343c4900498eb41742208ffb103a42f2639c4450ec131c62088ad2804b010c4644019804a006400880210535289e4cb880b144e502a378c9970de226aa5cec9ad133e2e744d54b8793ca43044f54b31a39a3efc89e448989120b6253fd3cf043e087453f8b3122ca23641d74b6186a24c8a419ca7f0cf220ca48ec7e306750a6e9e7891c814f14d426180a716c1007e1a183ab0536007c9a1429b9fc20a6c14c83430af21c341c2838702f205c434e88248e1b3f8414c93cf044a089c3f1870c96eb2e1c3d58b7493cf27cc3d589e68ef327ac3bc89c898df215c1c64c6d8e0e0912635c2df1d2931a67a8855123d9274e1bd83750bb9123e4e9848e98cf11249e74c6382ba34ca098c31901ee04c262fc20f04120e1a2cfc59f05b11ad61fe896e8727194c767423384661dd435a867b070d08ce2df8707240506a60d482330725316e79a835a98b30a642ef4c55873a0c3c0864c4f89aa13f25c8c63517212796506841113c9311e32184411dd131160d18be308022eea61dc38b26e20e22619cfb505b130be0d1841307fa2f02609d0ed0fe92d5e0ae838c8c070c6460945718a42180a059c0b316ad14762b8902e833314740cc4c2b833a4f92443c16b110d028613680a09853224c397423f841a08fa49ad42d126911be15b846e941709545054c1381ee4efa57aca2503462bd2601c1a314ed20ae32190f28f4737b4763853f1db51d6e3ad8806897714c403c87c90f461ca425d882a97ff1ab48854737834214f439b4bfd8b66465a5fdc6350f7f03cc18c8db08b0b0eec0c98173012206fa27ac7bf0b0a13d25fcc6c50d9629d257fc53d0346058457f44f7943e13dc5124b67836e518a099c079026504462d4818d0d5a04448a048978d56225a5a3c1c714d52bce57981a314451f065b38b470f561f025fbc7a514bd2fd689090e280cb01947a647ff8ffe229c5f9c09f00c201947ba45d38af61aac0b1868b0ba52fc62ba816103492bc62978d8c910f221c5784bed92d6068c489491792e6068c48b4be194b626b40bf82ac97a314bc2988bd497472e8c56f92f1176d123e072848e8a4f1834293430186022fb25e7c1c315c52f362da91c096df190c5b74bcb860e1a2c4a94bc78a6242b258ac577162910169728404967b0a2411d8a62887b10f459e43938d5a0e4a5bdc45316f52ed69e48ccf28412ece4cb889913411b5e2de85bf0dad276e0d189da976314a48554bad8a5251021cfc3a1073d044e8208112973b110c8be4b9b82ba08625c0c121024e32fa5bfc1251a8d2dee0d188e3132d2dde09588da96e70bdc17e8cee96d31a143d04b6596ca353c0928dc496cb047c08b8d8e96c3067c7ba4b5f82e240ca5abc72103a52d36022822e936300644d84b498ace06fa59fc2691c712cc633a92e0965f003c67c42a385520a8a58fc141236d2c4e2408f8e961302d416691788ff301843fc4b058552039a581cfc10d364512564d0710c9e1dc486f8ac895ff0b144ee4af7a11e043a050c14300820282566c6290c9518ae2fa864f0c96176c3158f491f852b262ff85169577480c1ab4a91836615ba544c62d1ede4b941534a618bea1dc2524c0190022028a45ec5e50ea9035e0ca81f081a722f4148400381a6000c06b410b82163f34033810a947f12b424a4a05822a042233fc2c90c5a19fa06ac0ad056e0352501c62d13c30b2c8b8479589da0bb215fc039057e13cc235879501ad277e18c892c8bdf17bc2f8493d927a276e210842f14ed2626321898893af275c07980f912ed275e49680f715dd262e07980f9123526263228a9692971dac2cb493d94d610ec5414919922a03d453e4901838e4d72476d31b1fa923ae0d1892d01962bb2468c2a91e8a1b843178772919305ec8679308918f1bb405748bd808244ea44bc44524f63c42448c6df22790c065df830117cd223e29a8aba911b29840b788a6909727a40fc8962907f183c821483d80f201dc59145578a42155a3e8c1e71e911f0e26c90fa8f7b06840ff47178daa1c5a3c4c81d1ff61f4239cc43b11751cde0bf87bc8b97053c89e44378b9610da393d47d13ad172ea3e881c8b8f191c29180f7254d15360d181fb0d4d0cee359833a8813013427d44058fc64bba1f9c34312310b8612f861a80b7016c00441a383460b84095948125a2102420283f303f22232202c2e1085a0c5c20281a305c20fcc0fc812b0b3a15cc0e190310e7227b44e5834304360ee4195941f12060b640ae87c3018a1cdc0ec440587e607e420289e487e74b441f944298b3a168443743f387e610a44ef43f385c20fcc2e5898a87e715340d1812b0ae610a417081c303b6171c39384d907e6102484784fb018a037423a87d502ba05844f98219266e50fc7a785db048d1c9e21482e103b60fcc5e680f50a52043c3278a051b89171e214893c8a9b0b84193903113c210a69d084290a9a10144af8347068620fc41e81a3025615cc36882e10386076c2298317085a4bcc48383bb0e72250c72489db081110a62e3854d034604ac2b982e103b6462447589690e7a10a454491ab20621f2419c890708120c8c83f89430d020f0c94045c78a9a) (ReplayFast.packedGroup 6 0x3eb2244c1fb02fe1a8c0b5801f08ce0ca4053828b12b63d9c121c4cb08ea512c3d740a788c2007c0fd87bf0c2e185419481f70f26476436a8489043a473c304880b166214341f183e71192006c252868104861dc40e0854b114e3dd4053915d030e123441684110ce21f7c41fc8f910d520b627b91a519de1892246c7890822123433888f90fbf512c2bd86b7110a1fea3c4c4f7088a1892244c01f08ce0ca40fb879308c22e643c48489073a229a3dfc01f0fbe09fc10e820903f605ac30b86150c12119c0fb87930a12104423087be90172e641a947bf97321efc1a9c6d51fb20d4c015450982fe1a8c2848573055a2e744cb47df88ce007c0fd816b02fe1a8c4ad86090fbe022c3df47df88ce0ca40fb879308c21e223dfc4a5099a11d42cd944b16d11e2630b8615279e1b543fa809305363f641a9c3e706a61c5a284c6a317c2243c509899d234a1422124c09f04911dee29a913d1fea006c0a791190ef34714147470da27a3fd40a78f748de346a467646b9924e256496689568ce31f7c4af462592422a543df45af803e086c233838d070e429c876805910ad06a685d881d0f921ca47fd81a880c7257c3d5892680b3007c1948ff30c4900a61c68153070d007e014801f146a07ec0fb89c9155634dc59b401f8052016403181f703f61e4c47a85af003e2c842008aa4803f119c223801f155a1044588877b1541007e233844716c2007c58b45af928634dc491406383ee00a40fd8ca51331016601480591632250451a86ad03f607dc4e48aab03161e940e1843f115e1de45998b35281205aa02cc02903ee018c338805915c22a8a02cc02903ee018c338805908ce493435c8aad082216ba35cc18b128e22fc58b467191de24da031c1f700b200a44858a2b234e283c8668a3680b300a40fd81f7138626644d787ab139500a6031802903ee01643388ae70af620fc583405980b200a4031867103ee10044948ae88ce3016435c8cf900c700a435c81f703f6018c4de89f120c61d0c41192e91419018e01486b903ee07ec02c840113e500a601486b90de201dc0fb81fb00b2119c03183110c86183c5cb846923be4cdc75d862b1d6d018e03b89cd160d00a638686f10052111c35c81f703f6119c5b087930ce2190c031470d8d721bc401481f700b2111c2338cf9163631c200fc343003e1c340b5943b070d1bc601486b903ee07ec02c86f10f1226f43e7c1c30d560d9a3c4c0290d720164233844716c207ec37881f70f2619c447c46f1888e119c4f288530686007c6748b61105a1c348fd8c6d070d1ae60fb80590d721bc4498840112551bc602c86b903f61bc40c4878912de42844ca478983f61bc455e840112e11bc6482840111f91ae602c80290d72111c0fb84670de224cc49884111622249c3bdc01f02d51bc602c80290d72070c37889d513291bc602c80290d72062422381f703f6119c5b08793136619c63868343003e33a41c3867122991ae60fb81fb11e62414483844708ce21ac1a1801f16c245340b5844518c5090650689f1113226f2014c05908ce11a40fd81f70de200a4188807703ee07ec12089690af6183c4bc8d0f0d723adc56d80a523be4cdc3158f4a805300a4a2a88fa8de31bc44df89ea8de31e244a289b50e0627b2375c4611d651236679843f12ce10444a74185922612344904063a1ea1bac0c2881c80b31bc4233877b08c207ec0fb88cd0f9e01dc18981f703f6016403147cf935a265c51380f30d560a4c3e78fe113411dee23084670ef60c4c0fb81fb101601dc4888059a58e01645cbc4691a1d24460fd81f710161dec031c077062607ec2348eb31b56343c75a811b1ada422c03182f91cb51dee0fb81fb11991bc60fb81fb0de2299c488899e8de332fc5cb86af0de231d43bd8a22972f26b45128ce1087e40ec39e87291ff6415c81c4b2188022c82484c18912121cf247cc70311f119c638386709637007c5cb49098e522fc2466c909123e248446688f095c31c0c58d45afa1761eac40e85af154123be4a088ef128525a603b89cd15c124a632186ab19f500a64b389690d8a00a449449bf846a28324a2c6ad137e08d611a881108822514a3b881c937f37744df4cfb8af6183c8c690f4922329a43628911234e43ac50a4cf980ee2732590c703164133ce4988411124d0966321825889ef287451184f7121133c63f891b699df1b1479d4ced8d561a149e090bc93cf163483b85ff28f5123647892f1121108961128011091926de4f389b6891b12342444951880210444a849f393e61c0c4db47598eb21caa3bcd2f313d61ab43bc4bfb91e2265c5fd89a499c308d45344cdb94ea423453b49798d5625e266bc9a114ee293c2bd8bf90c861a1c8124ccf886610ec5344cbf923e248463a88f0886710cc2208a76997721cc3fd40819ef6020265cc5170a32129c3b84cb786fa3fd2659d06d1e7e430a375c16b0dd643a49e890268dd715cc37549e593ca26b25cbd0e902d5174e32185d2972b2e549db8b96962f070c2088701162d329651b890b141e444451a48f5933223d44e589af0e0627224e6c1c31399316688f8724939b03cc2bd8f40936710444e6895e91f326cc20889bc90d723e420889049017267447889ab132e26b44058445104221ac8be48fb926624a463a89308f13241c482878911f5246e48489111242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec0318025804a01840fd81f7014e278c5c28ad1031218e2053c1f7014e0094030819707f22b9a0cbc0a7004a01840cb83f91a6e2f4a0cbc0a703f6009403083f913e104469788a9c814f01840128a7508ce007c194891f03ee288c21c83190dd5009608881f700c200945cf895d0f9e2b42012c197003e0ca405384670222018401241a982be15ec65940258d5607ec22381f70f2606a44de893102be407c18c816b1d6a37a4297802515f506a635581c306ce2744482419783f604440fb8061132a2794583815f0312316485740a7822207dc03081fb032e06a44f18b7915a2110c97980a6835301840fb811103f6065c0d489bd15be057c422931f0e4906a66398b86832f2edc5cf8a0d1fde2c1a088c06108ce007c19481f71446296454e891f10f621e40d486ab088e07ec4d5818921f212fc0b58a8b02225024187839d032d06a60308a6714b22a7451181fb13561cdc053d38302d5024e18c8eb480c3007c053821b065201840498225159e11840ceca85043614d4194846703f606a4119913b14c64d1411d819d013e4ae2119cff309020dec1d59047099a09cc26541a98a6a0e34453930f2276027c0ce9344814f07dc23080a681a723b415340a781261e4c0fd91d9035214d4030801f0652119c119830f073a515c08480a7043e08740bd87e302a60cec1d59047075e099c13486b109a2173c7af823901a60fec66b40a7959e029c88c8b3d052108ce00f832908ce024c3c981fb23b206a429a806105f63fd435886790cee0eac82383af0466087413382690fc613447918fb3264908e64a88411080232343818ac484673fd456780a70ffe4c3a0d4c09300c2007c1948467088e4f3c0fd8111061e0e740128197959e087c10e891d06a500969e781972606151c9d28243004a20ca088d3cf05f63fd42db86b114fe4b747dd8a31159d024e049801f0436044419481fb005300a497f928c8053086c23380290719024e00f832908ce07ec0fb846101250446030801f08ce111c0fb8111034b0d0c67489bb1fc21e4ca0f823b04720a6498593cf00923c741a985e70485044600f832900c2119c0fd844703ee024e351816b022210440498b1115a6400c4af411182fe2f843628111055a243c43f8a128223267447889970d1a111476240d3921e284c4ce8a530a4e295a049c83f13c901860fb80610126034c02c8681003e086c0fd8329044a2b3c542812d02ba04420b3c21b0652119c3e2934524564c3a088c111080226dc8e88ba515aa1c0c4b04111822246948d38b0e80b3007c194822508ce086c0fd8ff1240601642df8f8f0f8904b629a821b08ce0e1495288a702ae4d143e24111933e2ecc4d640d383ee01840b581fb01a643a420089b681a7044403081fb02ba05ac2cd812d0d02034c8d38d2c81a726b40698d32825b024c0fd811108ce007c10d802980524f0c985411180c2024c0fd8467003e086c1198e6902d6166c1948385071a4a9493c940f0d024bfc419801b002605640ab932b0ade01cc04f85970936128426a8111080226dc0b08fe50312062c56a41118b3614cc0c2812d0222336c3638167143e2894294925282cf16a44809262822314cc4cb89a1133e15cc088412d81a643245348a150fa62972069c997134210d44cf409380c2007c194846703f607dc0698093034a296a069c3fb0822335a053cff326064a32049c40116ea2b12030c1fb00c2018e00f821b0652119c0318093044a1f1453185f70bf62fcc1444093803e086c19484670126034c9854093843604b48fd8c1280c7007c10d832900c62b3c7f988a709021184790824280c7007c10d832908ce018c943809325be16cc38385ab24f1018e10d8467065204b48fd87f50c2a131c04985ab02fa059c3ba814f0add0186230806108ce007c19481f70f26018c99e81fb014e087c10e81a9239e1dec28683e322ce471c16688c909fe4c920d4c467003e0ca40fd806300c2029c0fb8793267a05ac7d58509082206a45ca8b11107d06a610e8b99169e090ca1581a90036177c1668502835300ac04f81570ef1029e06982d880c3018c0fb81fb08ce007c304916900c210740d4821f0c3217dc2fc870d02d6142420880a68353018403191690c1207dc0fd8467049210740b5817f12b6029e37881a880c3018c8b4860903ee07ec233801f06522e64124816b02fe1424030821f1f5618642fa825f0a1a090c5c1943f014e25fc24686db1c11097e30c85bf28560d640ab93448487143427d4061803e0ca423380610485092629a913d1fea097c9a2801b233101860bf80608487007c19484670b3e45cc00794730fe9018612185bf0bee17e42fd8289243a092404f801b00c20d64647918a8493004c02083590a1a13f2121c6191f1e16dc24784fb049231dc28641a98b3616e49a0944b0d790696526899d035229342218a1280c7118403140a7882219c485e881f10421ecc67b86b911f206a48cf8ac280c7007c19484670486029c40481fb239e14d49cc81f70f262e6428687af1fb204241f38f490da60bec0ae9199238a0a3c03990fb091210443388063082223e48d7857b034a221439244898c9e246c5fd84f70f1215ec8d381a501e6189496087248487118400f8489043a087c0b584670652029c9cc81f70f2607ec28484110f5e202c251824280c7018c4a747af8116) (ReplayFast.packedGroup 6 0x83c9ca868105a105ee14a83330346009c00a8023003a05ec4308c6707de21920bdc38f052a08240138015041e07cc0bd83c71be110e614a8438886b0a5421a843991ae068c43e4435841a083c20e83e3052a10bc21d88b48867082410682d287ef0834104931523360322169c2d30ee6032214ac433041a083c1f18295003e03241fb840f10c90fde14a801f07ee032214ac01f019210cc45188a90b9208342e1864b052a10ec3a34433803e0324106820908be116c3af40258d5e0092218c5b323ad106e41d820d22ed0fee0a593290cfa1b8216bc4690ee50b562588d2e817302e416a80c8853b2efc5dc84771775096616b888b019106761dc819c81d703ac216925481d72ba42178ae2819303240d182590a7a03aa064c9cf03fa243487b80c904b31a5435341dd9e72143a075c3fb019203ac0fa81f70d4e068c48640eb87f603240758925142207f40d186a681d70fec06480eb0d4e07f40fd88f7019207f42c1890d038606247dc894c81d70fec06481a3121a07e44cd81a307f6160c525937b21fe2074340872927463fd2064c1dd01d628442a680c881d707cc064c1dd0b06032435392d30539032612c81dd0b0607dc55b8a1108c203ac55c8635019103ae2c18411155e10042408ff3114e2acc1bd82428193284408a8ab901d6032457842598b061834298841b04b2276220dc1dd0b0612ec40e8839053b2b040fb86a70346292a0eec41b0d4e07ec21981c30862106c3538583086a228444f89d9031210445a080f303ba1cf4394840125462d6414e8740886b10cc0e187010b0510ce20d86a70b06292c36286ab03f61a844cd443188361a9c0fd85830862070c219870116a110ce21885830f562764a3e873d218603c42c187ab03862d6c5b687e708361a9c08a86d90f4a1f047a78f4b08ce2dac075863f023242e2218ca3b13364e0c525441b8346292c0d1858308360fd451e441b8b064dec40e8729104233dc219843110461e3c9cf8741103e1ecc20381db086a061c0c681a3022a14d442d8b7b10ba28e451d8d7902ee4a747a8857918d2106ca318a410c16074450492c9148910d68778582886710c40c487f3102d0fee0b586a70346291a19bc309066e0eba1ebc1a3151d0ef60d18865258621f219dc33b034621c4320887c8677235c32088ca866722940d1885e865b0e841cd83e2854b22540d18858851f08348b741bb87d20e542384095812a14d4a2e40c396aa2bd204ac1bb018607e419a8094837711a404a40c3812a064c1df833b08ba02540dd83bf0d66064c11d83b1067607e429a8a430b8617042df817511263dd42ff84ab051e0b24167827703e64524002816f265200ac1ec80c309ba25fc47289d703462624973428f8a6a064c0dd86b31eea12ac8c583bf04760cec1468b6708660efc359819304760ec419d85c30b8229541eb927505ad06ee0fc83330129034606d8fb2812b1acc2df85bd0326224c29a8095185206ec30283b30762462c068877307ae1c7a0ddc1930a6a18141df83bd012a30a43598175032614d4849918b0ade126c255828f0d020a946ac832d0e821e4403981bb0a9611d452093ab1efe12f2152c175012a0efc29a81932126462c359856f09560a3c36f8175012a14d40c986b30ade12ac61485c30b8216f436c8f230056295415287730b050a3e61485b31fea3fc40b781bb13821e443a085c30b8235642a18352812b1acc2e185c10b7e16cc0c988930a6a02547a28ff51fe21b840b7932916e2424c30284ab13820ec493a83bf26660b6204ac1750a6a064c359856f0956170c2e085bd012a0b6416980b50056295490940958a6a064c359856f095618148c585c30b8216fc4498167077e0ec4147809507f610d40b7932924ea1b444474435832614d4359856f0956424c2e185c102ea152c99284f924ea05648f2443383e6113a1fdc1930a6a18141df86b307620cec2df85bd11260b541eb847b054d0e4e1c98ecb1da6195476a43938726197c32c8ed887270e4c76643af9c5619743318f1a866f196c3328f1682330cdc08c81211af90cde6db81271a9105d619b80a7032605d41df83bd03f20cd219bc19302ea0efc1de91db237e1b642c181f9066e35621b3ca83088a28621a9cd590e921dca1a2c8130ee50ca62f28f9082eb05d49c842fb999e10cc52e42ad83a20a6423842679eba339ca3784eb0789097e29586110981092643987b8848324248cf401f83fa007a11cc0f301ee287a119c58d231641da112c023002a03a498a401f8dda007a0d2c64308763b0a0cec3450755065e31087050719059e7e091db25ee3fc2096c7fb0ffa3f3c673895521e504462ce905502ca3d5a053d1db237e0b62031c193113a0d0c7f08d790a8a263c11f40618ae61a2c0b2921a80b315ec80c4029a90640ea012c4410b8d007e03081fb003e0094014846100b2007c012821b06522b3c112819c8053086c194802880c3119c00f805903ee009422381a480b307dc03181fb003e009410d80610652065c053853500b22b3c112869d025a04440b340a780c2065c5d1816b014e007c012821b08ce44d440a86ff0d02201c1c690d323f618242d79286832f09044f54111a3aa2e8a053c061014e29d40fb8a2303f604444d540a780c2247c012801f0652119c0fb8a9d1446018c2238fe119d250c42228dac80c7)) (q (ReplayFast.packedGroup 6 0x197c32c82c091f7350415a8d0691f31fe404e489f8ace158c29d889e91ef337415a8cea91eb36341598ea091e723cc6b482c71d4923ce15a82b31b210b066ca82c11cb11eae3cc83db01dd117e22f8d7f058238fa077c7990f5603bc14f48ef91ca2942476c16b171d23a608a8b0491cb068c9688a5a8b5f16d42d740638776018a0ddc6d103750d9e2298366826314a409848d9a4260b4a2a6c17b0a9901a610580688dab083436a47578eae05ea469c2a3003d234662f817a919b4b6c0bd48cb841e19e4275430586320c121f9c3b907e51e8e46887a28d5f4f3c35746e581f21b9245fd18b0791029e2a59139264a3ed46ac80a691532f5c0d18a86914b003415582b51905228e0728888813f136404f48a19516068c5ed41dd888a191c0ee86e88dcb1aac372864703b9227e038802a913b3c8c3f9489992b608148e5817e912b349415a8d0090e321c462882bd18ad21c615c82c31905217e28a851b03da143208cc1191ada36ac08d8eb48a8315cc2a0470b90be1bcc38588708b0306242bd8581167521c64388ccc9113087416c445388a610b42178af490d72224766485f90be21aa446c3cd06860f2a445c88b057a0b0c66f488b9a2a0ae46754889858638a2442cd8d057a35c209ec285027a0cd2034c0b100d200aa43fc57907d51c2e43f870b0de522063cc859690ff1c2c5c046d58bea1b52114c27b045121ee3cc84fe813f01945fa809e80cb017c03240a3895a028a43cc19b08920ed2438c1210236330242fc11f10bd21ae6a5812916fd10864b5843b12f903ae07584212485219606c814890c7068c5344861834626b220cca4f03462df220bc4190346105a42fc70b1a96045c6b847038e063b041558e988e070af43814673832a19cc015485d9f5e18f242dc85b10ba197c72f8e8705de3afa42ecebd1cba0bbc742485b9d8239841778e8890b33b6c768865f1dad0fc661783f088fb175c23e43af88e20fa422492208727299485b844c866f0e4c19b8661075d16be2de84db0b5d215e1dc844c90ab1d1c11691bd25b1214e3df84fa87e30fc453583ff15010fc620583f114e91d8e8dc82a285531ed43598f7481cf0aa4073470d85521c32375c2a90ec5032637580c88ecf0aa43b34851855247c2156c2ad01910d161548344867f0cfc06440a7814e0322147c28f0191018e03180c886a70aa41a94225844a0322363c6c70191210644480c88b3f167c06440198032032214dc29b0191007e00f80c8907f30ec064483b9866032241cc2a920d120ce1548ac8905b0aa459748258552497a059c2a90165205e154910e90270aa4883472f85521cba357c6af0191202e4c780c887e70fcc0644809a72e032234ec69d019108fe11f80c88fff26ec06446718ce203222a2c5450191041e08380c8865f0cbc0644229855208a2239c2a908e51fd615488e88e1f0aa438747f3855245e2150c2a905411f8e9f180c88fbf4ea4064472185521c823e9d32d01911f1615492708407080c064446585521192185c2a90615096e154825a89330aa424c47c185522bf231dc2a90c751efe1548fa08f6f0aa45b1462f855218ba3d5c2a920a51e8ea2980c88f330aa483847978552464a3c9d3170191036606c80c88f234a040644789855249823bdc2a924dd1de615491ee8eeb0aa486f477385523e5a3afc2a91e4d002e154800a8ebb0aa43ae474985521e623a3c2a91f4d11ee23d80c88e830aa47cf473785523db210ec21d019108c61548230859b0b3406442cf859e0322072c0e501910b2616480c885970b2c06440dd81ba032210dc21b019108b6154822c86630aa4198429f85520a7a076c2a901d9087e10f80c8844f089c064432b8656032206fc0df01910a6614c80c88e3f066c84947179ab20b6616c80c881c7038c06440e7965e039c2bc80b507d11c360a190688e0f0af46c84703856a3a02380c70105760af46c48d970a7e3552380c7a3058e2142378ceb9056a39fa375c21b07720e1236ac62d09d508ce41d8232851f20ec14740639076018a369c83b13cd1b1e41d92748d8b20ec8f1429b90760a6a202c83b08091ae641d947a81af20ec06b46af90761c5a353c83b14110f9641d83e48d4320ec446469d907628a234ac83b11011a3641d8af885c720ec171423f907608fa338c83b11b1041e41d81068cb720ec431463990764542312c83b2711065641d81948c3320ec4c8460b90762b722efc83b0f2d173e41d901a810720ec04140d9907603622e1c83b0fc5170641d927c8b7320ec3db45af9076435a2c1c83b243115e641d8fd88a9b20ec8e3454390762d72293c83b20ed143e41d88248a1320ec36a41cb9076072a27bc83b1ed113ae41d85ce805720ec01543ad8d8a1aac34283ad167113062608e55055e3a92260c2c3056a387a21ac43505860b1c6ae44bd8286140a247ced3058e35ca246c2b51d05122600f83450191117e16182c71ab5117657681a31439116e41d856f28f607ac7ad444798fa419461e444384aa252a21cc2cf1f4d10d672882c11b190cce02193f685a308341078332852b068c42a417b852a05ec452820d041e21a4168888308220fe446988b50667073423842d1852a05ec4348439086a22943b0884703f21f3c418417b887210cc14a81a302f60ccc42a82d1207e2102168c1a310aa0a5419983090412) (ReplayFast.packedGroup 6 0x68c214816120f62ea2115c01f1692162c29a803f1f56140464a84f3134a068c4fb41ef992a301464c84b50cad05a603f814d858e3062067c14d059e012c104858f0b1a14ec2b1856707d6033c7cd80b50b6a00ac3e0849900e105360a6800d00fe326c15a82ce829b0b3c02582091f3602d43e6875f0b6a1f0444f407f80fe09d4167885106e2012c11685b5019e163493686e104b614d401f8fab029a02f40b583f0829b01fc1678275009608b42da885106e2033c37582b50019033e2c7858d13c20faa03fc07f0a6a14ec0a693e9019d053629c85351239033e29a803f1f5601fc2c7858d0a7214ec034840b04aa0d64164822a80ff0df41b8837f00d3163c29a803f1f5616342c585010dc2102c00f82c9001a0fac034807f12521b6c48d8c9301570f54537407f8a6a24ac64880bd07aa29ca034c535007e3eac03f81a317c62f041ee806880ff14d401f8fab179229d4034c3d5191500fe055803f04ea053201fc069015600fc3a3827b04fa033a01fc069015607bc1bf837100a617ac118807f0a6a4514104858f0b1a00fc16680e3001a0faca3a8169192232b41ea8bed025204846068599186905a63318296807f07bc055837f02d201fc49886db190602ac0f7837f02d224c403f86db007e307a0f7c06900a602ac2b18fc108b219920b4c06900a602ac29a853b06fa060a0a6c0690a6a45142c5843909fd02a62b18565128101fe0b4831100fe01a43a38279029a0c84641407f80d214d490e81ef228a17ac104858f0b1a162c29c890d0152003419f86a51f1a086c1f592a1140217ec602807f18f50c460b4861f03df14d429c920682d301a402985eb0b1e163405582310cc2116413e83710e8e1b8448680a9001a0fac235831118f207bc0b443118a6a01a48a280ab0cc209f43a3858d0dc211ac071806900a609f42f582310621198603480ab0ac619843a3866584f61342330c069015219846408cab0cc632d2330c0690152243c33086651959243e63f865f1905242e23480ae815701a448580ab18f602a616780a8921b0b34054490b80d2187c3a38279121a31ea30fc61f121624342348c7a921b0af464d490b80d21d1c4858c99015e325c3328c7a9217158c8d147afa34607fa30fc61f18f60b3c235461f86123bd2188c31712f60c4459541ef834607ba235c53500d245142c584fe829b0af403487470612014c2f582090a7214ec452861f183e02d401587af0daa0532190c0690e8e014c2f582090a7214ec452861f182a02d463f802b0f5e1b5415fc655190907be1ea8bc082d3163c2c682cd001a0fac1ea8a7480d312b4485890f00d20df41c1837703de086c2358911121a007c63d8c95193a322436d8169001a0b3460c84f317c62cd40d18321057d05a600f858f0b1a0a4c1ea83eb02d12446487806907061634370490d921e01a41be8c9a88d7243c0f7806906fa12b416782c908d6003232bcc19088e325230fc2bb058e320a237c2690ef507be034856308de07bc267446f8ac61e24266411d856a0acc60f40699222047403485e908de1f0464188a5058e250c60a446f823a243c034837f08de00341648c7a88df243c034811d04360dfc237926d18f511be256846b9832325464d84478072175c279846f08d50476487806906fe244408e800d088e08242cc85630aca159c16f8c2c888f243c034803f06fe306208ec90f007e01a42f48943183e14e42b184cb0daa195c611407f8556007c62e8c8904a60f54491893880d3247c08e844700fe247c4a1800d190e243c1558cbd0b1a1b8410d804b12162434607806906e23272034c00d0556007c2c7858d0a760fac64983d505be30dc0348c6504a6187c491c32716392436223807f123e250c0068c87041216644864447923e242c2b18835059e133c0a18a0680ff247c485807f088e248c08e8a069247007c2c685350dc2320c36d892280ff247c4a1800d0096243c104858d00fe0aac00f821b0dc2329c36d894505be30c429d859900d230244a68c60823b082429d8563099a132c3c4893680ff247c4a1800d0096243c48582090b1a0aac00f821b12661b8405e853f0db6251408e859900fd047629d8c011296047461380691872253612992d51655252e30f832312f5251629d8563126e13324a1c90b241924ce48f890f041214d429d801f0436244449b8933060d25063038a00926f021406c4933864a0c9c5944931984a00fc64349239532068c5f5491f9216163429a86e10816007c48f81a3123624ac36d8beb17c6048c491492b983e0754624491f921616343708535123e21bc54c89290246307a494c92709e61b6c65449278db6309248fc90f081612b405e891f1246163448786e1121602f4256840b123e1b6c492c1231525247e6548c25007211ac2eb84f3007e11bc22382c90019102e2c686e1123e102c05e8925058e3092205c5351532102c46d491f8b1a1b8429a891b124a05ac48f4925817a0b1c491cc110a7e306a48fc5350346104c5f5491d8bd21a9248dcc4d03aa30921b6cc9d06da3102488c5630999243e2b184cd0ac63584265490d85be30da485c58b09f51d2e0b5874b13f5242629a9418878323944ee4231803e08c41e0822c920f05dc2a542d785ae007a480c5c90c95146628b8519094e192a35ac4130d6923f61a3850e909f2c0442789308583))) (q (q (ReplayFast.packedGroup 6 0x2fe42cd86850c6e0eb436e8a6d101a3f3c6cc902d285229c229bc537038a2f3a29bcb471431093e1278d26807300e42eb84f31f61148e8268c5a8a3b11a436044f581be2222276c4ed1bea0da471a44ed86c60d846ec44e9971a14a44a944b58cc6197415c8e58893327bc21d89fe88fb1c3c05c40bf817e3e22235c6970d22025427544478b860ed2206c0cb0b4210348c0847709e910e63ac82608853210c7aa946e88430e2c1dc835c882339c47848e4b0bde34c2205d37f0b2d10266df8f0b05fa39b21faca7b0a4229f21f8c9f90a4227da1eec71706a61024503430790d60af415c8e50849314a450f416592c614a45d540cf8a5214c45eb40ab8dde02ac1ee8306815724540558963023a0fc449640ab819e25f408e892d122a02ac1fa895304924152055c97d0d5614f448a89730c1a02ac0b243f5922a047449681c307ea25dc1ee83070ae6102c8478f4f1e86031409a847517361f52205c6ef07ba0c1c1fa89770942245408e892d038616144be8975255e026c49d860f0ae61aac2d3844510e6190c83e886706261fec3f2881b0cd21adc274868110ea1b0c37043f5922a047449681c3112e25f21f8d0c112f902ae06783bb122a047449681c3060e16742b9853312fa169c4b9860d07e225ac4b280ab21424a4c34084d50aba1e7c398851d12ea13fc27d80c51f562d5c0ec43f1823a0fc44964165860e16744a98bcb02ca1af21f8c9730c1a0c1c2b9897d0d560fd44c643dd819e25f4355811d125a2454377889312a6103c1fc896b0da24d4c1ee8175012a29543c2828f1e8a1a041f889730aee183435b83f5997625f21f8c16f111e096405c92f708aa4e3404d8f6309a50f763778915019e224c4a9897d0d5604744968963130a3d4c34786410f920d944bb900f0aa64e0448b8609168a24ea0bbc4450dc9033e08e80cf125a25f435583b7122904760f9811d07ba25aa08ec97d023a0c1c0bb83f112c607cc10b80cf0ba6254a1f8c97d0b4e04741838533122a07cc067818b226a233c39286ff08ea153c403849b21a645fc30484cb122d05de4be8915023a0c1c4bd81f31622033a08ec97d023a10844b1891512a610444bd881102ee207434087c921320fc4067411d922a066c08e896b039a4134224842112a6103c208897b02ee1a4436882a9a6a60aa4357411d922a0fd4205811c8843102c37743dd819e25f448a83f5079e1bbc205830707ba206c210411d922a0f3c08e44218842436a205c69b02ed10060628c4e87e3258c48a81f3218224b20bbc91502ee3fcc4ba85a110623fd47f880511e8a1b844b58591038a0fd42ab817112ee1b147a441779fea24544b98f4512d60fd40bb80cf0a9224ec1fe83f087eb0fe44a943f18dc21b3c2c88f4510623fd47f8805102e2086c46c83090a0e25dc362851887bb3d7467386cb038a169c133946f10860f144ba80c50d0211d4891416fa7ba14d40bd88a709023fcc0b781b7035a134c2ef88bf0bc213742a68aa886db23bc0fc895303e62b1c3e78b9286b301144fe43218da218ba188c8f705860abc68442b397aa148c5eb429d9d223be417b8db8852f330c1598d00846301ec379422b809621520f7c7470a05071e08a890a82d3026c9ed411d834604720a6c62d05a5048e4eb81a3131504765f6840112f5033e067801f023a241420988f0823b23c40d186ed11fd033e47f81a311e102f634d85368157071c365858925d1002e29a800b02d602ac0a280af059d02ae0058535007e3eac2c5850110de048c60d8c1f09da307203fc27928bd01a60a280ae801714d429d8069015602f4034807f0a6a00fc7d5858d0b16033c1bc86e100161404205801f0592003408e814d0db605a460d8c4303aa24920b4c8a1179211dc622414d984a246c0b48ca8823b0de41af83cf193a189c00f8535007e3eac36d85d5082e22843be87831f3a1f847cc863d015a11dc60d400b817a082402582cf056a00347cd80b500161f0444f81391611002e05a8f9b059e012c10485b500161c3444f40cf817a033c16787b70b6a0ad44f0800c819f02f429a803f1f5601fc06785e92831033e2c585010b1a1b84205801f06da23945c88b8a817b01a429a803f1f5614e406780bd0bd22fba067c5350a7602ae0278377030501a603f8c9b0b1614d401f8fab019e140403f858f0b1a01a41318f9b001a0fac08e814d26621b840f78c9504c64cc42c6858f1f360fac055800c83df14d401f8fab045505367cd800d023a16342c783eb0b1614d401f8fab0a0201fc60c801f0a6a00fc7d5814d192a05a600f86270bae00e427980d514f629bc38883f50be5053629a803f1f56068c0ea8c43187e0f5414e406980d2162c29a803f1f56033c280858f0b1a0534164800d07d607bc37081690457306c60b892707aa2f120f7c04f0a6a14ec1c1818282d316342c782c907d6003403f858b0a6a00fc7d585010dc23254055c03909e602aa0a6c07f019e0532055c0ad003e311406a87090e223e743f08f9908fa0f5436d8c9280d3162c29a803f1f56033c280807f0b1e16340b480690bd22d2c00683eb192a30642798c41191207540554169819e01fc60c80cf0b1614d401f8fab0a0205a4034868100fe15942b383b104563254164800d003e01fc29a803f1f5613cc223823104f207ba118c535046228cc03e8c048463) (ReplayFast.packedGroup 6 0x1c67a2801b0d321a6c004834b0d021b44169830904b2039406e80e3003e10740028109041e0d241ec86c7024607fc08381950c9e0cd4a1b869511964554255823d09f601c42c587f90d5204748d48f82823b04745b780cf25ce17ba091c1f30036042436883d9003e4972084c01b0012096407182d3003e0e14238858f0b260f7c1e18fdc80db22c41a04027895615bc03686068037096401381cf0da2007c1f4817b01ca006c43f834f08a207cc3688027039e0fa40bd825901ca006c43f8f450cf214ec820800901c6007c4c381ff07be07b427c864f0a961a942f0854f0539009e7a2825901c6007c01381ff04b205ec363800901c60b4c00f81091e8a009c368939d003e1142084d41b0669021e1b48e3a804f1b440e683ae8013021c0048259004e07cc7b240878012009c12c80e501ba038c00f8087032a1b1c08483810dc23d1430f858d03e605f42d18a8509020f9411984ab0c0a3dd435994232162113409180ab16de033c73a8ea305de3c0a091c1a313b626247858f030cbe3c1a084c6c701ba03940ca81f3035e05f47a283870c3e2a141f28ab51575021e004802704b20394169808711a207cc0d7408785a2007c07280e300b6235c16888b5066a0f0c1dc817d108e10dc456405b86120ef2004c02704b2039407182d3003e00247a281af034204247b1927f06be0e041bd84ad035a06dc23883e30b1e001445f8f4f0296082c02d8169010d016e2e486490416007c310824b0676048c6ce8cd300b6368a091c9d702460a520a5c0dd01c6007c3638805285e4ac2084c25901ca009c0048f45035e1b4427d8b4f09b611c493b8f2106f611ac0c1408784ae0a9202bc01f04b2038c19a82d28013007c013825901c60b4c19a844f0012043c327805703fe06e40db808707f60ec42ef81a316de4a12043c6cd010e1b7c3c84087841e480436393690ad230aa02bc25901ca038c370814b004e06bc16980090c9e043c00f81b90d6a096407280270dc206bc0dc814b01ba038c16980090c9e50dc087801f089e0cd42a288fd0d26107c043869504160cec45b4009803e038c19a824b089e0374a2b80e509b23d0ca1f81ff0ca2176c0d081b9036e081437090411ec649fc0a5818106be12b47a4841f0212301c62980570011081636786df0a1e2aec1c382050bbd009e12c80e501ba038c06282d3003e006c013853b02a2054c23885af0476136482086df082a042428c441583e60cd43668f4308ea13640ae83090a3203c436090b1094e13ac20a817f0b560ee4a0181d983b224f40a786d308ae1e2c3e491a52586403c54646d38156268c5fb8a7883b3068c09580ab03b21c5440d812f0a622f748258bb883b316740d18ce71eba07641e281c513dd1b062ed864b0bfa1b4a1c8c41911de23944a98665158e44bc5c9423b87220544013853b0b5e007c0a984710036096406e80e305a6043436081ff14421b9400f825901c60b4c19a80e501ba0ee43c8823b0e3e1892372c41d0c9e0cd40bf86dd11de0ec41408283274e053c1f780ab13462a0c53c88dd14f91b760d1866501562dbc29480f70bdd1b06327815302da06e40f986b583e20ec21c8c01f02a2054c238825901c6193c2268a2103fe107c0b681b90762068c33280ab16de0e421d8c64f13124a1447741f1834619940558b6f13ae14a46e241af984205f20a7ca7714da22ec5f640878d321a6c123864f01ca037407186df07020dec0a781af0c4a021c8fd93c3021a21fc0a8844d03e207fa043c0dd01c605b436384ab010e08f40f98661256506be9a481b70ead053e0a7817d0c3206bc9a4423b8d3608ec0c987570b8508ee19a823b07621acc31283ab083a1ad40d188d7118622ec05546b590fa21b445d88268477082c11d86248d471324311413d88d204f2347c4ad24fd1a1e2f088ca8d0b38a41b08eae8ccb068c9fa4661970613640874657841a145400b84a9083501fe12c807f0171194e234945e8c6f06247c0425da37e186210ac215021e074c8204257a412095c4148ce284af097412b462f84f62d3230fc5bf0b6e17ce29386e08bdf00146e243e19bda0b0c6e843dfa53607fa1eec01f07ba1cbc2cd40ef80421e640778737039e165a1eec1fb02fe05ac0fe801f08d21bb423086a307c20b5c1ef83dc87c30f8400f459b83fa007c23483df08c20b4c1eec59b07b9177e472836c8baf23d416382b51acd0b5616a8d2b096e3bf216ac4b305a910ae13d882485cf0b9c21545d38d221a5c275459b8a1a1d022c4c2bb1991161615e82c71981159e15a8e848abb0af415a8de287ff159c2ae42ab9bce0aac6f640cd803e104c1ff80cc8abb157476d4567857a0aac755455d856a3a32244c38b02f50f863df87010fe6281c05b8852830b1ad40c243df88d20b4c24483df07c2007c4388880891311a424445579b36377c1788de48a9f152477b86551ddd152632f86531de513be19e84ef0f523bb229ecd03056e331229ccd8d1b16194c6c743ad875a197c32c8e58875b39443298e52819b03340fe8a77003e1bb453a83ad0a7229b44538481102d14e63558913003e0c7c2bb85070c1a14c453894070a7240dc3f340cd83fa11a4066453983f61a0448989a10dda29d43438a4f08d203347f98a6d013e14c403c8467000d0336489801f14de281c06643ad82d6007c53b86ab14ea)) (q (ReplayFast.packedGroup 6 0x223c31586fc82d3007c0ac81a303b205ac0c28aa702da24ec0c081a102d2071419a83190876412c40d8ce7033e2c942978733035622e48459362833f500c7a7892f033e07b491b92a110b5076600f8159034605b449d8b270a5205ac320819c833f007c0d18ff30dc22ca46d38fd2833b007c19a83190c9e3b3a0c2c01f02da06040d088e28303007c0b58159034627140b6893b0d5607cc24f8aa682db007c0ac81a302da07d4553416d803e05ac0ac81a30d5607e41db89c482d7007c0ac81a31659056651b801f25a228ba0a7cfd30f6904b600f86ee8247007c2948a7c8143232c27b4071814201c208ec18f02da06fa073c7990a01035e00f8209041a0022066c01f089502ce7758ef109e60cf2036cf6f04b1007e0fe859b003e01b43a380b30fe6281c05b84fa816707ec00f806d0e8e1fd4198816b003e1d1c0668701009e47f411685b501650336376801f0bd24bfc11680110167234c05c406d88c2007c06b80e70dda07dc58487f3016602dc06686d700d9033600f8469114a165a036c01f140e2c24025846503ee07ec3768469019a2b34a0a8337109e1fdc3c48cd300da3714094818481cf0f74305822301ae012c104801f08ca20b43908a0701ce1634284846903f607dc0cf8a1b231603d6327833681af119c234876f003d03262ae82aa8153161468a40a1858e2212038cecd05763632036cdb1056a3692034c30d0de10026169825900d2002202dc05b1d3e0abc726405b85860ad470e405785a6009c0a282588067033c055402785a6002416b80ae8037083c244400980ae001600686e10d9a1b0c00d800904b2038c00f802703fe0964071800900360014006906b0dc21b0c36682d3004e0c2407280dd018a007c27386d900660e341c5828307720a041078ff506ba035ca2c80f11e8634ec23a81d900b62ddc369816113ea126458a89fe80b70b4c18481a313b6053c03692c30c1a2a32019d06b0dc21b0c36680270d9e163400f817b01ae065405486c112b6374c1358283050249241ad838f28b21a342e880330822276c02d403386d60eb46ed4027803e202401388e512a62e4c0f98537201a2b1a013c95b1ba60efc1ab400d8036002412c80dd01c61b7c02b8027001a07cc3309337042a176c7948908801b01c434d835f004e015c12586810036002412c80c5003e00cc5bb80a1001a032407a89ef13fe428c4f440f581ea29ac541912b14bd03d62148815038a2e82006c20f0019028649e8499108610a43dc8587038a3f3c4158bc2801b1b7c002801b04b2039406e80e3003e139c36c800c806701c434d835f004e0b4c02b824b0dbe1a04002801b00120c2412c80e501ba038c00f84e70db2276c05088cd070a003600680f5006622c49f34033994200cc0ff40f598a603d2006c00d01eb0854019c1e7208216bc51080328143068c1dc84570f161f248d28f2d1f0615cc4d44071804e1b7c34080050036002412c80dd01c6031400f80a900b6276c09182551f520854a2c81c92081016e02d89ef07f2268a02dc05b14d62064541405b82be0fe45e1857b0d56190c81286bb0b0e04b2013c2d300ae001400d800904b2039406e80e3018a007c013807100b602846f880a991ca10645c9843b015102860bd826b05020f1c22385c30ad230ac0e581fe80b701c401382d300ae1a04002801b0012096407280dd01c6007c34d80c9070a0a0c14081ff1e6a016c06b86c71596028202dc01f00b6235c4568847225622d2038c02700ae001400d800904b2038c00f820f00e21a6c1ba81ff01ca037479a80d70d8e4a9433380a19eee2d3a038c6792886148c0ff402785a6015c36f800500360024184825901c6031400f8181041e19e4013825528863ea429181592082193c03885af08d6047405081f107de03d450b402784b2039436f82d30012006c00280570302083c30c80dd003e139c36c869b06ea50348ab8f4303e6193c0df9437050a09b4019819d083e01b41d6880f0812009c74d418183020f0c1c24181803e07cc0c083bf083e048c2ef41819be2177a019c679006505a658e81a3145901b67238e971e0a01b46ff41238246375c1b18e3282470da46f940a180e204740d1842d07de285a038c419072223942af935b158d00ce1ae8fa90d320dd447e402785621f747d183411c1a380c019820119b209440508de0800b01c400d825901c60b4c00f816902460b4c12c8009003601c40f48005119a0e141c686990dbe038c00f8335089a0e4c1d183a7020e1b1c3278667004e457c1428c2a82d3215c19a414b974e2eac2838bae8247006c00f844e81eb2fb4538852901ea2ec49b540718036007c038844e823b14dc05581090602044448c8a6b24662a0a084cae307f22862038c1e905a6001412c80dd01ca05ec0ca841d0036002407180c5003e07cc0548071079a0f1c28e828104d60e841ca889f0d7242a46e984ed0b5e3f9c36384a90956193c2e986dd1312053c3e583ef0cbe0b142ab407183e607a40bd88991be201c412a918b0bc216bc46540a991de23944a98419078207145c990db10362074673946f0256229c25d8b8880e307cc0f488991be21b7c12a90410c9e1b744c48ef31dee197c77c4027a86e00742e780a9004d006e12c801b00e23d1434d86d101ca038c00f876d07c60a6c1f4858f0b260f7c4e99155169d) (q (ReplayFast.packedGroup 6 0xb4c38b80b51fce0c843708e250d261a041a98307279a07e426881af0c121b5425a83e10aa61ff47ae83670256075c2a0434b868a0b4c38b80b506424f3403988710976281c3ae834b060e134c26786990daa12d41f081f926ea13940fa8e2506ce114c095816107c5133e1698717016a119a25dc45d05a50ae671382bd1c4e0ae47264413828e212421a84d3004a12dc2588412895712ac25b84b119ca0b0c69a44ab894e0b0c32a8e56894f35042598f0e893312dc2588d35056a340a209ccc5058e34d21d8c3b1082608ca246c4d3029600921b7c1451215008e13c862306de115200dc4890046035c409801a8913123430a8488891b0f24244c527025911e67f3867288ef26240d183a688db133c012446b979a0a8a234c60f020d119e19086e088cb0dfc65b4461891a3b1a1b5c13f1e95081e1b5820688bb1e6427d42218056088495244518416086c924444f89a20092226c2a704b110de2508024815710dc055444b8c1218345a28024886f068c21b44478ffe041a21bd2d1124110b629581808853346c2a3927f01c634ec2ec442184d2493c38b42b38566068c50f42ab934a068c155441f86a6167a20cca9703460b42059c4ef01650a1e143820a882b0b4c0a18258882312848098cf0881b0f3c46c44098d5610220b4c251054a05a41c044098f421af423b82ab02c2095a0a5c5d711e612c425b853d1a69007e00f814a8067007c01940eb803e03aa084c01f0211100e00f866480ff007c03f43fb803e13a21fac01f0f5d0fc600f83f487cb007c24c43e3803e0fc21e0c01f078102ae00f80aa82cb007c0b2436d803e0db21efc01f11dd0f7600f888c87b3007c22e43cd803e1062185c01f06150f2e00f92428187007c0614367803e0d9a1e3c01f107d0ef600f8af48763007c57943af803e2bfa1d3c01f16dd0e8e00f89de8743007c4754395803e275a1c9c01f12790e4600f884a871b007c20f4385803e21da1c0c01f0de90dee00f926686eb007c92e4363803e4aea1aec01f130d0d5e00f88688683007c44141ff803e07fa19ec01f108d0cee00f8bae866b007c4564333803e2f92198c01f17bd0c3600f8b8a8607007c5d44301803e29f2177c01f17cd0b5e00f8b8c85a3007c5f442c5803e27e2159c01f15dd0abe00f8baa8557007c4fb42a9803e27a2152c01f13fd0a7600f8a6a8537007c5dd4295803e27ba135c01f14bd095e00f8a7a84ab007c4d14251803e2a0a126c01f079908f600f89dc8477007c46b4233803e2862113c01f15ad088e00f8ae2842b007c563420f803e26e2105c01f0795081600f8b928403007c5e140e9826e03a20b4c52d02d100fe29a803f1f5507f610d83b9071907ee33b867d071107de2698024803716ec10485cd0d3e006a0f8c01f14e2068c5de4009804a14c400441dd813600920a7c4770049023604690fc81cb13446e29159029d027e7a7940303ce0392004c01f09b20454012809f00f2302c69e86f30dde0f7c0049237197107662508f491e961fc42c584df0c9617f42fa86b90dfa0416199805481cb007c7a7810509b21bbc0ec848509fa4dd441c80e483b3041426c86c50a76165c2d786c0833f07342248fda830b13640c0d15d004905b6126810682c7100c4724159803e188c19a8eca819f007c3de40af8c1a009203ac313020d0096012807503462a3203ad2d1004b007c012891700ea07e44fa4075803e009448b8a7917ba1aac1db81f515d5009600f8a79030a2f642ce8bdd03022bac0128b890d56058c0f989f4804b007c5ee818115d629e403a815901ee191c01280cf063251043f28fff0dde4e6c0b68ba7015e085c40f8bb90ed210ec1fe830304360a4c02b416d803e0c6432380f728821f9433584411022207c3b483030526002415a821a804b007c5ee807502b2191c07b818115d62f541598025236a2e9c3d9881f015f007c88d86ab17b61eec10b8bb880eb007c03a818517b22f740c08aeb14f21bbc0578217174e07cc408816d13e902be00f818514f22ee41fe8247211e16d411380dd054e015a03ac01f0dde007c53c818517b2060457581f313ea05845ea80cb17a22f7432183190a0a167408a86ab223a210c34080751c1637ac6a98651066a02bc37b82cf0fa63d142104075803e2f540c28bd914f2060457581f313ea05840658bdd0c861674355911d078a11e442186890d0615d45e8831906be14cc08a88c5118247ec49f90ed1ae2363c6638335015e01dc03a821b1aba080c10985ed0c021d146b1846d0b6217c4364879c830b007c377801f14f2067c4fa818115d606140cd8bdd11861aac0ec9033042e05745dc81c50f760ff421d881b103a207c67387c90e321da43f4904500b22f545918a8504360ee41f28305259205620ecc01f03022bac0c2819b022a29e45c4840f07f22ee436881cd209a11243c282a8833f007c0c081f315d5061600f818115d607cc00f8ba713ea007c3938bdc8303007c5ee86ab003e127c53c416da1ca44d20b5c0f903b9056600f88a8820f007c377810702b105a60b0840c82b3007c0ac81a302da05a40c081a1014a24ec41e83351a2105a600f8b230a6224ea083c01f02d21b440ac81a3030a2a9c0e681d9094205b4152833502d6410429d803f10e2041a0b5c01f02d605640d1864302da24ec18c8335164a14bc3998ecf2026) (ReplayFast.packedGroup 6 0x6c025808501160074054825901cf223c37b8890815314d40bd80a901ce00ac06981c903fd039e29a80c98dbe02fa054c53520d63fd418780d2810b006c0238495216a51cc4d885b51e8a1132025c00b01320cac0a0883a803b006c023800b003a125485a90d126a641ac29a86d100960214195828a810b51cc4d8807f81a60962025c047092a16d452480a5054e105200ec01b008e002c00e8fcb009601fc02a820a80ff011c00d84c5003a3f2c02586990dc216341dc8071071601fc8fd909480ff051c0a0871680e30e6c1cc404b8d3231bc1c3401d8036484429a8487279a1a6c36886cd003a234491492030a4e1c7c0259092803b4f345af84870a6a006c023800b00aa00740428415041a0364034c1470e2d0076023800b003a23e410586b30a4d015604c82810b3d007600e822505024252025c3a903fe051c0b6403d8b963fd200dcfb5228a17ac1048047001600f400d804b013202141178b5f01b1012e01e801b228a012c36f888e809700f400d914500162c7c37b913d0436477a01ecfb5098a451402385eb242209dc581822f0dc211942c88107028e02ac98085170c1e0dac777401b9f6a451402385eb2422006c04c822f08ca3bd200dc0470bd64514908801a804318b419b401b8016006c3178ef4803702ac232821b26020462005c00b003600f438b80210bd610ac3b74021801600f405c80e70036002c01e87170f120084055804b00aa1fd483a836b00e10156005803d0e2e006c3c480af0575012e005803d0e2e17a40058055007b00f405a801b004220e201ec00b05a6006c01086d9009609ec41b822906e21d1c185825b07fe3fd423080c90a7e04ac01e8eb1056a39f2025c00b00d1006e03f801b004202ac00581af05a602d40258b0502c601347a1830707f6103c091404b809601fe00d800b0e2d006e00d80210156002c05c80a900fe1dd40388125025235d432a8d7680ff006c010800b0e1602aa00dc021140e01fc010800b114a006c36f889c80370084055831f0dc203bc0128ff3237a00842f5801b0e8d03be03f800b004202ac29884e881c346f437040db8b1600fc27d407f80422c22025c021140d008e0f2807e8043008c06d800b0042012c38b85e901720d6419b822d0eea4d5a011c0db00160084025871700461e24247908304fa1dba025c00b00421c5c01180251f6a13bc02582bb0f1213f403840db8016008402ac2c10171012e2588070804700840118fd30dc1008e00580b90e2e10cc27f86310a060dbc3df87470d26189404c854307910086005802105a6008c23e837f00d1008e00580211e8a008a010c02108ba008409b80db08ce012c38786930bd2015436a94150282002c219846f0c120c849e6837f04561a0423a80e106dd03b650b8a7721fe2682070c0e101b6227c07787c50f5611e42dc80ed063a114c75940ed86c62ddc3d0857d0b3a0c0412881770465015600581d68097002c1a2800b0042036c233804b09f211ac0d790fb0ec5012e22e80218282002c15e8021016a0c8490680ed0eba1b840d7888b009a0ae4259802500aa1d8a010c00b08e60b4c0258021004707d491c80eb0e05008600582d308661b447a2802310fd002e485800b004205142eb407f83ce07a40e5405b86c6068c8d2400b92160514329800b004210d413c82750a720b1c778400b8042280c3bc862d0da20a84005843480470de43cb40219216052c01180250042016c7da81ef00fe051c0a1407f8ef601fa02dc02504b2105418884b3096e130423f805a83df09e413b8143893223ec25384b3056a3a72010c143001600843bc862d0da20a82010c14b0286008c01083210dc217a43e0846b00163ed4012865305461e6414f82750b8a14ac3fa87ab0b2e1a941c082d50b720734623844515b1050e0a58023004a07bc0a180b514060c84370945b08d612aa0f7c83303de052c011802108d6104a010c0250a4a14ac00880210182195c1eb833083df07bc160c7670dc107be0a58023216a00443b982c108d621220a5c0d103de052c3b983db028a14021edc0d10296119c011836f0a0644244f0414b83de008c02b83db04ee051402b802502963f4c1b786e087b7015c3a3822b097a12320f7c0d1004611ac02b8279106a07ba1b7cfab0d361efa011c02307b6015c4858653013209e426987bf01ae0dbc27f8fd309b61b841e4862487b7008c3cc87eb1215008e01188c686d714a429783db03460cc2011c145027e051c1b5864f0a0e117c247802288bf051409f814706d6193c2838653028a0a0c22f450789a6123c280c2c11091123e1048747228a1efc2f5848927990dae972836b1a761dcc1a9845504b10aee24782bb0e0d13f627784b3015302a42c2858889df13bc15d82c71d8d0af6183920d09d20af494c44ef9ade0af46c444e98ace4a62267d235068648e225dc6f9015509060e18b3b0e763d741209377078912d6062908e87c716943ed856087c307e405543db8a5e14a454743538bf217d428d4227942a068c113434b8346265a145c1af0e2e038c16980b5163d05b6145816c835f1c5c16981af111602d40a08838868b0b4c38b81d78e920cda0d7c12d05a61c5c05a8321279a06bc01281d7057212cc18341d7a2ae1b820d7c34505a61c5c05a832100e621c41a58475009a03b424184f90c760f6c94d81cf0866))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc340869c81b3112c08340c98156002401e8055012e22ec306812b0ae61ab41de85310632167429985a9038606340799081217e4d7c39d873d03aa12ba05fd0c1054900f605f803d004a015400481a30192420410783bd264245fa064c73d0e861f24411917f10220a9205fc03d004a015400481f9015614c425c80b6807b02fc240803d120e05ba01ec0bf090201540ff803d025902fe09680550012121c91a8097034602dc3e48ffb28fa1bec08380bf21021d0c4118811054a0ccc0fc88af015502fe0d1834107b2083c0fc809b01560e84244852f111e360a05bc73d103a420440883bc812f110421f83bc80ab00240fa812d00aa02ac04b81f30156068c1528441117602dc01240978f4a51f4012881d23aa20440d180bf02ba057c819820480ab04b40fa800900aa025c408881d0e5203060d1913516ed025e055818b012e12b400581a30476239c0b080bf09ce027c3a88bff074e193c16888cf020e0bb410285290436394a05fc1a304760c6419980cb0df214bc20c81d901e204bc586884480ab068c02a800903ea02ac04b81f3016f204440f87190f6602ac18c81a3067a02dc162809f055607642978b42816f0c647e8850b0555025e0128097088222ea04bc0250f4a068c02ac1f3054900f600587de8047002c19580e30e2d008616582cf00ad007e00581a307610026004802103ea089a004c1a30676190c004833501560c6400f8363093e089c04f82af02ca193c07b8bad0e261f94098812f1ffe01cc062860901c9007e055800903460cec3218335060622cc065852f044e1be415784a103b207ac8098d8f183a1944a11908880130024113801f004304540d1833b03860e441b189d0803f002411381a30676111401288bb015500260d1833b0c8607d40558319003e07cc055802503460aa400485ad06061fb4065871b0265007e18c801e803b1aac0b5400780a6001c8a285eb00aa3ed401f82090016114400e878500420cb40dd81d10af2170c98c40218412002c14782990b86424a00ec00700160154228914500a611947e0827508b23ed401f8209003a008c7fa802109461c7c1fa40218042174a011d1450bd6001c23280551f6a00fc1048d1b007a424c2f9401d803617ac8a28fb500a60154003846508b23f04132827522c2002c69d84510412039c26883c9066e15ac00e864914161a041da841d03ea008c04b83c1079a081416b843d0429025e084809707f209549788250812f0a743b082948047068c47283ef01d9001e8a28fb500a617ac01f82090036002c04b86090986001c58186910d36185413484eb0a9a02dc16680bf0ade0304064876b23d20eac01192388193006c10480531f6a025c0038b0304d2185400591450d2217ac275869b0a9a02dc1668609098602fc01f856f01823c8c68d8f6111aa032444781f508ee03ac77440c99f6a130c01f856f00a608241a6815b00560e1495840c1818211c41cb83e88183164c2bc81cf0c6622e495886390c9d02fe01f85eb0a9a3c8c166820909d61a040298187032a170c05f939d083a0e9427b81c10b26154c31987fb0c7e3e4c7e781df24d60ef205fc03f1e46014c10485c3032a15b405f8f6111aa030409b810a818303341c68ee91b6a0bf473240bf80a608240ca815503a502de8a280071f6a025c58185eb0412002c30a869b0a9a1a440428053007e006c05c808b017e0a3c06980b700ce055401540b7a28a001c7da8097160617ac104800b0c2a1a6c2a68691010a02e414784eb0c62110c01f801b011609a4261856f23d20e141d54007812e17ac7da8209000e3f0430a85f28163399c74782f31de5001e370800b0436041c04b80850bd6082400d86cd0a4e17042fd9307000e02a633186551d75001e0038e6704a63ad204bcfb5010a006c9c283368043008405c408b8e16021e0a480aa810b002c16482cf1f6a014c2f5803f0412006c0428b030dc23d142c8852709460f2445e85f722ba116c23b80eb24723ba2042cfb50036002c1958279270a34ec055836b00d311dc7794055a28a3ed400d889302ce0154034827504f2452426840698036014c01f91451f6a01547fa8209010a06fc2ee818f0056032403480b8810b006c1048053007e45147da889302ce01547fa808501721a449c5808b0c5a508c043408b80a6451402a8ff50a3e0cda011c02303ce4ac2043c2db0ba5021604280b101d102160da889302ce09947fa8209256202140fc86f6810b002c01580d920c202dc36f874c80d31b7c12e4055a28a346c2f58fb50036224c0b38209003b1224370401b803600748a28fb51126026c0b3404b810e37ea00ec01b008e002c02580970b3e025c00e404b80362d9c868401d813600ba00dc04700e611d4005801b003a012c7e584930b6616dc2f3817f00d20214055859f23be0c2402a895b07be0f0447288ed061a0f1429791f2810b05fc20a92e5053211ec6e983df11ca2a24476830d05ae0ebc29086451c1501a60428b1f00d102168db945104b1012e0258141003601a4025c04b0036011c005802f0b3d012e29a801d02f6006c908804700e6002c02580ab0b3e0a0404284c5090e022c05486d11e8a15e444786811a361a442cb825901820a3c01580ef03fe1c7c29782ab07024324968830281df03bc0ab856f1de23bbc2fe854881df42a40ff40a9808e) (ReplayFast.packedGroup 6 0x1e60d18017074602ac32180250d5616b48e987e680df005c1de806f015607fc00486ab00160d0c1568347002e003415981a30682064c1dd8d791016018c4498545047e00ac20e888708e241f445d859d0ae6163c40d802514863d742ee85f30706240a037c0170346025c00b8f47077a1aac00b800b001a0acc3f183d90b421b4444381610dc21a0434c8f590d7a4dbc012405180de133c4a4404583f20b12021c01703fd00ce0678017801a00240198017008a00340d1801705a200340d1801703e60b140e28043066200cc2d3843b0d96190c373881b19ce04b413382ef206605740fa90450155010e00680170346010c1778033001207cc162841900a2206c7ae83c508ea01e40f884490686090a03ccf5d078a11d467385a70b3a14cc0e286cb28de10043d340518832412c022c1f1042e04b2021c00d002e00cc004812d150a0b8c0f881f501561a6c20c8ff3087622ec0124017806600240cd8043259204b434d8017150a035c2f940178d363fc4003903302f205c40cd92c903ea4f3420f8acd005e0ee446886c5002d010e02181f5015600cc0048319008a027c06b812c808b07d405580250a6218340ac812d0016085c10d8247211e015c2da80dd054d010e004803303e604ac2ce81f50156068c0218319025a085c02280bb0049011600581f5033634ec9ba92e30c1211d4003801500a201340ec81ed05b200bc17a828303fa0ecc34086a90f41010e004803303e607d402183b9005e029420883f70089010e02188cd008b04b403c80330012010c85b807303e604ac0fa80ab0346085c0228025017a05a40b083e51175011600d800b03ea128420881d909961b1409e804505b1010e004803300f207cc0fa91fd23f63c74021809d02fa14ec096800b042e086c03f407983e601e205ec1a302564aac14d8739066501e605f80bd018216540198079025902f60608595006600240cd92c902f202f40f481e703322404a0a40bd825a4d4c05e40bf817e03062c987d0817f04b42ca8033206601e603c812a817705a445d843b07ca271c14d40798b3a009430681a30dc21a0434c8f59048e102419940338012066c0bd803303ea02ac18c812d017614d496480791fea152c9ac86810ba611d429384df0b2e07343e880b7004a190c29892150fce16b203cc009033600cc05d92c90a6a04b40f9817b00f212849778487020a1ac42758527219e4c4203cc009033600cc05d92c90a6a07cc0fa80ab025a002c0bd81a3004a298c88c860d017e3fc42e984df0d9e165c7a181cd219e425c8ed8203016e190c45d8d4300f20f9205bc1a3016d02fe187927f00a2433c370853502f61b4429380d3091617ac5728258817707cc01981f5015600240cd812b02fe0ebc05d802f017e07d4055817b034631040608025013e42246fd86a90a5e442c18640c18a6237ea05fc283050234ec01285310c1a381a05dc1f3006607d40558319025a04ac1d7817f02f602ec6f480bf004a14c46f540bf83ea128404f91e703b2001c8f08716817709346f4403383ea003420181cd0012112482680ab001a068c18c803305ae07cc162815f02f6066c207812d0da246cc23b864f00320fa41a8810d001e0e747058def18960dac7b99093126900ce0d1800d05ae07cc162815f00121064321864f0066100c8268c551c1502de10283f9040100f61d983b507760d6a013c6d9001618f2006c12d007a009c083800d0a0a068c23b85210626183c33687d70fce0e5407c87c9077a1aac02c809783f2083a01ec027020e003428284770626183c3eb80f70051009e013800d097600340d181f903ea0a9447083bc804f1414327800d0a42191400584e703461e6c25d81f506563b3c658801d0446009c9548f0305be1394751402785d20b741758dc5245a3a8a011c6ab093a18342bb87b1224a1f243619104801b14140d183a70c9e009c00681150a5203dc0878dc4801b02ac006812c803f39ac1278e40801b007c0fc80270a0a193c0d183a70012002c3ef80d701c6034419f91591fa6162c26d86e10bce00f400680550046041c30780b7090a170c04b40b7804a188c04dc5251e25025e37080d70902424c09586210b9e0ebc0bf8e0c80ab014c16485c3066e4d1432d8f70801b002c37080e3001a02e41ba805306564bda01ec00b01c603ac91c931b1b0a003405c81d506564cc470040278052068c004801f004e22ac01240278a0a193c1d381f501560c6429480f71d9e06740fa864f1b8a40f40f3945919621c7c09685af007a009c05d84910d2a1ac47f6403d92161154167827701c9007e0d18333003e00741ec401f83460ccc282864f025a191400486ab003e085c14d843b109a207440f87c90e321da43f4803d03e60aaa01ec0090016016408383b904360c14014c1f50155007e005800903460c341fc829b0da207d422481f3039a413400c82ab021a102c0af839d189500260048055007a007c0fc81a3016e1ca406080bf041d007e02a81ff007a002402a80c9004a02ac0958bff0ae614cc356801f0b52063421f8a9f07da041c840802901361cf439f87c70f661c6424d812d0346002c05582050702086c285805709a20b445309402803f02ac0958bff0ae61ab40d18215012e0ef44088235103a207c08387c90e321da43f483c3003e086c096830505662d1422586170c2a)) (q (ReplayFast.packedGroup 6 0x10608d812500820cdc02e81c704da0b2c044865f1cf20bc475340899cf60bc47544041822a14c429781210082049c05a88e9190a020c7648089059a38bc176824b24a2398c17c8ec31d760e7c0de8286824f3a2c1698b3f05e2398a092c11b0caa1964092805d066e49441734125824a0cdc13982e6824b071c1368285059639dc1788ea48237049409581270242046c09786550cb2364408a8d74825f046c0908d7700ba0a146c9865f1b29049e092812b025e353c0938db300ba0a14098cdcb0cbe3732097c1250256197432a86591b9204546d84125824a047c5b286551a9904ae0958655025e046c664412f8caa3342095cccb0236334a094ce9307aa3b7a08cc065089d0456142805c8223001412b410f800a0f7a086c00506cd02be21b80ae821714740fb401b804a006c227410989b203ba080c00b01c6140a019c10125a200ca082c7c90e52237a081c00b01c613fa080c0050539032e065802a81ff179c05b40fd886e009207dc4370a3503e6053854a81e7113c95680ae81df10dc28b409d822a0272076c115021903ae08a8462815704540ff4097812e02aa071c0e3015503a609b80aa81cf04e405540e5827e02aa06fc1470155036619580aa81a703fc05540d1820202aa067c1030155032e07d80aa8193037c05540c5828202aa061c0fd0155030609d80aa817f17242d740bd80161e4205dc2b723fd02de2568496804b132c01240af899a0092053c481004902962428024813f131401240998986009204bc0990049025630a80248123120c012408d8c2e0092044c4c70049020e264802480ff0224012407981220092037c4a500490196251802480c70da41b08df680c30d2c1074051858a068c4d3404390c20a9201ec863067500ce6018200802f030c128400d8b521602004c1b10499001600b800d034600cc002812d00120acc20c8b0b0589002600480050085002600587e3002e001401981c50012068c01e805106820ef410783d90b4e1b2c82586ab1036207413387c90256016434d9033020e3fc40bc817106561e4c00d863910c9014600587e3002e001401981a30796014419982a516a61cec7ae806102560f14120814e80c315ec819815d225101462d4800b0fc6005c0028033079e48e40d183cb038a1b2c321904b210e48cc94992f11036156407887e5055616843d38d3f09aa009465c852b18d64d4201ec03307f200141e78017034602dc1e08b0b0429001600b800d000a0acc03f8418800b0014019812d002e068c1e581c500a2224c01e812b0ad214cc2ce90b100c20ef419981f907da02aa030c5a70d96412c40d87a709aa1452028c03307f2068c1b6403d8012064c01e856f095242240128033079e005c91c804503460f2c0e283bb076601440fc80ab063222ec29883bd01e63bfc9af80c5084100f60028033079e005c91c81a30796158c2c58ca30a2a0e9a002c009032600cc1e780172472068c1e5864f0bb6194402280050aca14ec64f803d0bea1d54134826f005f053432540058c9e0114019812d07f20ff4004801703460f2c1b6864f0326290c2ed864b0b9217cc7b08771079e48e41dd8005020e014431083130ad247d475f8ee3005e138439140058c9e064c521864b1ec21dc40fc8551043600148308202808b183c06c4033825a002c00481a300660184022806504021b441a180630fc607e41998f47054a239c0378025048241cc20e8fe10a1a29848ae406f9eb2097c340844680c7005c05581ff001600241a182ad0da2068c11d834703260eec6bc80631126202c2a2823f083a00ac1f683330dc2091c02b83830bb9019601986ab013e04b4019844500120184355907d104233dc40e87c910363d741db80450016068c3f181f9052a0aac4a38f470b42155409583f3020e183c4c64045801a00cc0d184190d5601e41db804480c300cc0e1812d001a068c03782d1040a080403288e7010602ac0d18061022212d419940838b3a068c31b81f90549019600681a305a21b44102817b0016002403287e303f20ccc152818902be06a43b090af05fe0ba420e872b16621fa43409351260a009435484a1011a1012032c0170012002c36893530f0a14d400681a305a208140bd80ab063203cc0d482a514aa02540ba85f309d60a3c26f84e30c6600ac31f80650666223c065852f017246c4017871d08961fbc3364065895205d4005935302f61a8402b80651e9a2bdc27d8329045e10a49c5406f82f600cc0968009088a01bc3558083076e41f440e88210f9233dc04b809f893e02aa04bc1a303f20a540f089470da21e1407881870aaa4d4c96485f309d61a0426f86b71e9202ba041c033088a00340d182d70ec201fc162406f80de00ca03fc1f900f101be03780798f9e02aa037c1a3025621cc35581f90f720edc82a823c806704b400b81a304460ef4037821500661aac03f8017001a0acc00587e307b216840d182150c860d0400481f9041e057c03c810708d20c4c8bd8735103a1f9c879866d0cd2161c9d9407980161b440fc86ab0fc60cac03c80250a5612e440e84f5014e1ba420e88c880f31b4425092e5011a026404185c326ea0d3c0e7815b0a8e1b82019c1a3002e085400682b30da2002c00480ab074600cc10780790d5601fc3c287c3111e4d4c04a83d90e660a3c017825908aa2d1203fd10b110d) (ReplayFast.packedGroup 6 0xe474283d3019a3af201cc3e1023e00e2033c595089e0cdc21b899280730f8408383250bd6082404c8f7b0b8204c48588423026900de10486f31a2a33fc32f865507aa344c68b8d0d0cfa170201ac5310461000605b807b00720002013c21b004e017401a4027804e00dc10d8035020e0c946bc820900a600ac0358191007e019c037811480d701e43518531009b1844765403781ba0a6405c4027809a00dc01a80270436014c01f820900ce417c05581cd032a41042cb84f9011603b4035811480cf041c192807b0c2200c4689404d806a086c02e4037806a086c02e821b006a03ac029809d00be0424083832508ee193c0208ece806b00dc01a4039a87a4ccc7fa403581c600e401a80868073038c01382c922b20fac1bc8f45025900de0719159004e014c01f8209006e00e41f4887f0692032c26740398532106c3b681ed022500de10d85eb007e034c03380d106ea0b244b680f4806b086c3518209007e014c013803501be03d201ad04109b220042bc40278da204b2000c03701ce0134694813901e60b241678d251a02330c2ea86db0c4e02b401c8d1f010a34640138001006a031c66a863d06ee1f647e08fc51f3a092c13c82630176348c67a83cf046e0e3c1aa40858db60d941ea84171f6e02ea013c13901ce03cc1678cc31a4a0b246808627009a34a436d80ad0072347c2ea812d0c4e021427380271f5e0352079cd2501e6349c32a8d2081e701346948ce30272039c01b805d04963f8c09d80f31a0104ee073803700ba2984a19828c81e703cc2978d208273002c096404d825a3494026813d1a45013600580e7006e301469085310dbe349432a8d270bea4a8409c87710496338c02b82590f2a3c8c68f804d247900de69080371a02349432a865f1a4e2984691403785262254073813b01b204fc69192a1027e348c01b813a827f349409ec65f1a4104ee6938d210caa3492079c74f0fc2349436d82b081cf343c69286631a4100de69080f31a52348469285d50db600dc67185e504f220d433f8cc3052e3404278862710ba000a01bcd211a52349416180e7198613c401b8003233a081a073c0d901ce18aa079cd250272338c161852f1a52349436d8ce30276280c68082b10fba3e8c0798fe2827717d43b88258827309e402e4123824e00cc7618477086e42c40d28380800b00140914039800a00e209bc00507e104d600282488267001411c4017800a005a06ac00501a904a600282fa824f00141c94101800a0d5a001c0050005036e00283008163001413540a7800a2a6a050c00504a9024e002825081130014119406380ce281201dc1371af900960028393247e08e491c8dbc801300141ef80550632002401d8983011200940314089800a3d1442c80330d160fbc04488da804b002401d83370bfe015418c898317fa029c0124063801200ec19b817b00c602062ed85f280c7015400483190076260c0bd80630ba6029c8844063801200ec19b91b90c9500ee0048055001605ec02e80210a0613fc847915909b644cc2f3803b04ea0b24131806317fa3e3432680a1006604a476e86550161018e2818bc7014d00ee002802109fe44cc281800900aa0f7c01d8bfd014e504c30685311c9e0da4703403b800a008427f84dd09b6015c15391591fa6140c89985e711960f9c20e908f0c9a0a4c340805507be03e41d6803b09da197c031403b804213fc89984db007605ec2e981b902fd00ee002802109fe44cc26d908f0a06179c465813307bd0026002805507be05ec0048081004209e4141850309fe456402b85e30b16136c26e9133054e024c04a80a7014a232c3538df10cea519401d40938a621a3c02540818012040413e80810bea02a2040c00507be0024080827d00aa0c6404987530016087c06d88a302f617cc29380812372060c0a890410c9a02a2049c0090016040410f805502f6024c29880950be602047c640938012040413e809300a9040600280090016228c02a831907be1c5c08080dd0a621e8c63f86850bc2049c8c58e0e8203001400580dd0f461784484868100ae0a4c00488a30c1201541ef817b012a149c04091b90d4a23644658675020200eca3286190b8649246f8410189f6090c26c841d01f3154c3fd88070eca1e3c80b81348103174c589910880130154005805d00620cbc08080dd24e61e8c2f080810c424a8448480f90bf217dc00480a88203140c7e087168043002c01040a9a60e02a40804131800a42c40914101a63a3ad202ac101020644cc2f384dd09b6162c00580e3211e05ec23b864f07c204e406c813111461c5c19b80550052147c91a810d1dd104e6083824d0c1e3bdc0408031014d04de69081171b6d04d60028603060104ce23b864f250904c600580e301b202e2097c065012a11b2095c0950d0d049e0bd81570b864882070d18b0c3a1884070412598fe0afc641407f886e04248478135089d01e603c807e824315ac0d9844e823731fc765918b032d04569a6844e81e7092c02e40b5886e03ca044c0a71fe101fe03f802a8083046c05a805d038e0b2c020808904de0a0c6dd86551b520bcc6d04041823602d40e382cb00ba047c02081150242195432c82f71d4904866a2865f1a8504561378b731a160bc467e40b5863202d408f80411a2e195468a40b5863236cc32a8db0811304c432a86591b91))) (q (q (ReplayFast.packedGroup 6 0x43c0078011140a0874047804b009200ea009c21d005a004c00a8011001e092c1af83c30aa2202c0b98193099e027420b877f1f46084c722403d8c86029a00fc001080e043c00283c3001218d42978ef0800b0014004401788ee193c099923f1b650016096852f000207cc083805d064e4e7c3c587c927021a0400b8076800304b400f80050c1218340338000803f0014304860d025a019c01f8009064e007c01e92c3010a405c3c3805b0936006a02dc4190eee11dc79e403d815601ac02f803c807f002408792cb007e4b44053403f825a00143068535007e473434b869100b64924038835d086e019400f813908ee193c78180ab010a00d4041405b8a6a043c0028609003e0fbc02d403f8a6a043c09680050c1a182400f83ef007e016e00d80ab0ad615a421b8035156201a201fc05526a6043c002860f020e1834304801f064e492401f801b0d0a02ac2b48265012100fe08780050c1e041c3068609003e09d414084ed02f6042c08c803f0be50016096801f000a01b4004805501021aa42ad86ab00b64dcc18d83bd083200d401980630336043c2888f752596029a040c327097e4afc40188070fd21e3c03b866d08ae017431f8477021a10dc0c080990036137c095406d8086007c193842f0355001609c832700da041c0438081010a115c3c587c922f64afc2a9815d000a016a040c0810085021e1f7810e8103109419381aa80db0c9c961824b00ba4e7c3c581050085017602e8003049a082c055812d010a01aa02ec32700ba3ad2033c4370035017e4c087870f163f3c394806702ba211402f406793021e1c7e784270d5a0e3c005832700be06842bd8f83062a069c3408339078e043a02fc81103e6010a000c00100bd006e000801a800f00040034057800202d2029c0010135011e000813680830004289403f8002346a01bc0011f950086000811080130004004401f800214bc0888009a5a20e02002c68103f9000e0f9810c800304b4001800901ae0004184802109fe140c84784db226611d43128681000a182402e80950a62456c3f384770b590016000802109fe44cc26e908f0a06000c0028531007e183400780471b1634e408b80ed1b8500160048001004213fc89980d709b6189426e908f00060464327805d08ee00dc14080411de50006005800910820d7c36c80030632014c00285bd0bea0004033840d082e1dfc7d1801f049602542988ecd27ce38a200fc0010012002c4208053000a17d40338057052616f4206868100060c6409285f92162182427380310152426c07c841d003e01b40864067843650f405440018016019c06e80090f461b8400091bc800b014c005806701ba035c00287a30bca17ca002c00b00060c64040812500a6002406b8693000a1894707852709b602fc319808700060c64273809f03d248ea040c05301ae002400580810c42189410d814c80a7035c004800b066e014c040862509b6053400084fa80a70cdc005806700060c6406e80091082035c2fe85ff0c9e260c7a68053023216642b740a5a47e04cc086923508ee193c6e0409f879e048a012c3cf004902761e782208067067c019409b881600ca04cc85f0065024643c8032810f0a3c0194019803200ca042c3cf024d020e357803280ff1434019407b879e480a03bcf45006501be1bd803280db4a6c019406b842e00ca031d04d006501563688032806b073401940058d320022001c06b006a001403d84e70a0601b40378653020e184403b812d0db2040c02a913300c60d7c34083cf27021fec7e7807f1b16000c3c0841680ff1494a36841880ef041c30883a701b6193c04d406d806a01b4037c13901b101b6018800480d701ec847403580f602e443d8066800b01ec09c800500cd007e2868122800b037c036818508ee00a41f0806d00f604e400280d9020e01bc99f93351ef6140c04880a5006a01ac9078033003e0f74105812d02063f4c2c5867101c10016002850280df113c08c87ad00de0912036c13900f60394084807703ee0464002806c80ef10c441786d500ee140a03dc13901c501e61b9870480cf019c2814077800a0962035c5f70c35019e002871680c7002c08180052636096200bd2c3002d017e1558051008603dc21792a8807b4b4401e4053832a018a01fc5e701fe28fc34d80088073190c049403780be03b2013c09502310016002812d0012001a002c001000e04b2000c21b004e00cc0008037043600cc1088107064a001405092c3008500de0148107006b04b43078103002e44cc34085530ff63f3c949901d0111001603b83250c1e15ec01a855f000900d603b83250c1e10e4951400584c21d6c35f40018bd6014c00080b7112604b2000c21b020e0f8400085eb004e00fc104809f010607cc09081bd152206dc002803503f613ac7e98629059e0cda002c32500661acc2fe8129019a005c85894352586001201ac033041200d41c4867b09d6136c2cb84ff01ba1c8a01ac21b020e0c94104867509d6136c30784ff002e0b3c961811b00fe0012000c05304360f8401a80390002113c0378037043650f4370812c806f082408e86c7006d000608385eb00a6000201cc053007e08249a681910c32063c01bcfb3005500d610d810707c2009c01f8fd3059a0b3c0f9803500ce00dc0d6934c806f17ac01983e1020e0c9401b80350432) (ReplayFast.packedGroup 5 0x5c04580c301a2160c015853b02a6003410d837d00f201d475b400d8006001409681db021e05fc7f886df08a60fbc0598511001a0e7c0374017800a1834295801704fe09ec7774017809e4cc40518ff123f5004e0058011815e03f406080970bca003e3aa80fa801b001477d8f0109e6360a004c0090005002e00080038126003400580a100060c64002852f0016028435581ab0b8e011406d400d80160f84050400b800a004400683a701b6135c007849b0ac63cf43d9881f025a002c2bd86ab24a643cc89880550afe10741f180190312014c01a8088801f00142bd800d01b6135c1d38011020204b4011801b001e1b0c30486ab0dc21a0435b87fb10063f3ca2087e927e21ba2007c0050c121aac2bd85710ff6016435b81070d02025404685f2801b00340088039195e003c014810d011206242d3857b0d5641f4009881d271e146a007c00d0072004465881a1015604b4355800f0fca3f3c3718811209641f436180b1006a107400b859700fe14440388ef2802f10ec22080630161003631f80110d5604b400b881d103e20843f48cf7001e00a4044810d03120034a1280130936145c26f864b0bea019c306919105ca1804739400f800a0c647ff9351001d005e00286ab0c7e1b8c408904b20fa1b0c058810d0066018c01a810f00821d348c18b7680230014297852b008e00a421b8089031204b403386ab0022137c009851b002b0d4c3254013811203c4086909103c50046002852b0a5e10b407785f501ca03a43b880b8801f18240334009800200a2002c00900410006096800f021e00041f78054800304b400280090a5e0004193801303e6000c00840138006115c3c5878d0f921fa400986e10d02154c022864f0a91004e335866f008a11da007c0130272001410d8001025a224c1e1800f064e00540f98291051217ec00b80571c1e16d434c840d00ed0056000800503ba04e400a8681036e2022009c001025a224c00480050272007c404815d004a01cc0ee92ab002500960968001000a0f0c00f80bd1126003c004852f03e6114c26780250b6e16fc1a380a500ae01147078efe804b04b400f8001000a0f0c05e813903e6133c229880902ba224c00780090a5e00b42ed807722663c0c01281810a2a203c01e849b0e5900b61e180bd03e6133c10d88d1112600dc2f9812f0c1a3bfc13785f7267201ec03b401f800a00040968893001e00242978681002a077402b81f308ee193c099923f1b890056000812d112600247ac8013957e029a007c00103e6114c00280090a5e0004193800f00230efc0529235008a3bfc1418ebc801f04e40008005001214bc00f84530026)) (q (ReplayFast.packedGroup 3 0x10c03e8d388023000c9e58806801f0034005800702720364018400d886e002c003813901b204b400d8437000e002c06f80e507a2003a003c00b001a001c09c812d0192004c03380c501d2015c1a982e0800f001400180070a560034005860d01d2004418b8daf1d963ad47678271242d0046002800300160034003852b01d218342ed831700223b2a003c00d0016025c09680af004e001c074802f01f50036006871680230d4c707400d801a001c096400d800a000c006800b0272152c1f080110026086c08793ff0e9640fc0534013820e00c400280030a560c8c026400d800a004c295804f02720fdc00583e10c1a) (q (ReplayFast.packedGroup 2 0x241de40078016001c00480608017002c1f04007801600041f08043003a0142001cbb50005001696880028003000c000802900060014006852b000e226c1de400d801a03bc26f80fb025a0054033400d8006001c06792d10779001e0028007001604e406c8107001a14ac309800f0022403c35583e101be) (ReplayFast.packedGroup 0 0x40048003001206240034001800a000420c4009800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30356 : (runProg 6 (evenMask 217) (s30356,get4 s30356 0) p30356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h87 h112 h118 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5023,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1529 30),Z5962,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u113 Z2614 113),Z7269,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z165,Z4202,Z165,Z165⟩,⟨Z1032,(R Z5155 u78 78),Z1032,Z1032⟩,⟨Z1768,Z6474,Z1768,Z1768⟩,⟨Z2946,Z7570,Z2946,Z2946⟩⟩,⟨⟨Z333,Z4742,Z333,Z333⟩,⟨(R u23 Z1171 23),Z5296,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R (R Z1994 u110 110) u118 118),(R Z6808 u28 28),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,⟨Z3351,(R (R Z7804 u104 104) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z509,Z4869,Z509,Z509⟩,⟨Z1349,Z5600,Z1349,Z1349⟩,⟨(R u45 Z2308 45),(R Z6998 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,(R Z5067 u78 78),Z923,Z923⟩,⟨(R u23 Z1574 23),Z6089,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7419 u118 118),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z190,(R Z4368 u127 127),Z190,Z190⟩,⟨(R Z1090 u87 87),Z5195,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1815 107),(R Z6614 u118 118),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2994 u124 124),(R (R Z7619 u104 104) u118 118),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z363,(R (R Z4767 u78 78) u127 127),Z363,Z363⟩,⟨Z1218,(R Z5372 u127 127),Z1218,Z1218⟩,⟨(R u56 Z2052 56),(R (R Z6842 u28 28) u104 104),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3417⟩,⟨⟨Z565,(R Z4910 u78 78),Z565,Z565⟩,⟨Z1393,Z5653,Z1393,Z1393⟩,⟨(R u45 Z2338 45),(R Z7091 u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4050 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u87 87),(R Z5093 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u23 Z1590 23),(R Z6194 u28 28),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u56 Z2795 56),(R Z7450 u28 28),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4553,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1112 30),(R Z5221 u127 127),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1863,Z6719,Z1863,Z1863⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7663 u118 118),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u80 Z390 80),Z4797,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1279,(R Z5442 u127 127),Z1279,Z1279⟩,⟨Z2176,(R Z6874 u118 118),Z2176,Z2176⟩,Z3465⟩,⟨⟨Z618,Z4937,Z618,Z618⟩,⟨Z1450,Z5715,Z1450,Z1450⟩,⟨(R u113 Z2513 113),Z7149,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4142 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1015 u28 28),(R Z5129 u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6374,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u56 Z2853 56),(R Z7508 u118 118),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z286,Z4628,Z286,Z286⟩,⟨(R u23 Z1152 23),(R Z5257 u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 Z1931 109),Z6782,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z3209 u94 94) u110 110) u118 118),(R Z7695 u28 28),(R (R (R Z3209 u94 94) u110 110) u118 118),(R (R (R Z3209 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z472,Z4838,Z472,Z472⟩,⟨(R u30 Z1312 30),Z5467,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2225 43),(R Z6942 u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3522⟩,⟨⟨(R Z748 u16 16),Z4983,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1510,Z5762,Z1510,Z1510⟩,⟨(R u113 Z2550 113),Z7212,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5045,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1533 30),Z6002,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨Z2628,(R (R Z7279 u104 104) u118 118),Z2628,Z2628⟩⟩,⟨⟨Z176,Z4224,Z176,Z176⟩,⟨Z1036,(R Z5159 u78 78),Z1036,Z1036⟩,⟨Z1772,(R Z6494 u28 28),Z1772,Z1772⟩,⟨(R u60 Z2960 60),(R Z7574 u118 118),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4751 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1201,Z5314,Z1201,Z1201⟩,⟨Z2018,(R Z6814 u118 118),Z2018,Z2018⟩,⟨Z3372,Z7810,Z3372,Z3372⟩⟩,⟨⟨(R u43 Z519 43),Z4881,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1356 u94 94),Z5608,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2312 45),(R Z7018 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3979 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,(R Z5075 u78 78),Z930,Z930⟩,⟨Z1578,Z6114,Z1578,Z1578⟩,⟨(R u113 Z2718 113),(R Z7428 u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z194,(R Z4466 u127 127),Z194,Z194⟩,⟨Z1095,Z5199,Z1095,Z1095⟩,⟨(R u107 Z1828 107),Z6646,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2999,(R Z7627 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z372,Z4772,Z372,Z372⟩,⟨Z1238,Z5376,Z1238,Z1238⟩,⟨(R u56 Z2059 56),(R Z6846 u28 28),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3434⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4915 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1400,Z5664,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7103 u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u87 87),(R Z5100 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1610,(R Z6218 u118 118),Z1610,Z1610⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7464 u118 118),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z261,Z4560,Z261,Z261⟩,⟨Z1122,Z5238,Z1122,Z1122⟩,⟨Z1879,(R Z6727 u118 118),Z1879,Z1879⟩,⟨(R u45 Z3119 45),Z7670,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z402 u104 104),Z4807,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1286,Z5446,Z1286,Z1286⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z6891 u28 28),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,Z3491⟩,⟨⟨(R u109 Z657 109),Z4950,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1463 u124 124),Z5730,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2517 113),(R Z7163 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4150 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,(R (R Z5137 u78 78) u127 127),Z1019,Z1019⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6406,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7526 u28 28),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4672 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1156 23),(R Z5267 u127 127),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1946,Z6788,Z1946,Z1946⟩,⟨(R Z3236 u64 64),(R Z7745 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z483,(R Z4848 u127 127),Z483,Z483⟩,⟨(R u30 Z1324 30),Z5482,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2238 107),Z6966,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3540⟩,⟨⟨(R u80 Z753 80),Z4992,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1516 u94 94),(R Z5773 u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2557 113),(R Z7228 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,(R Z5058 u78 78),Z883,Z883⟩,⟨(R u30 Z1538 30),Z6034,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u56 Z2647 56),Z7400,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z182,(R Z4252 u127 127),Z182,Z182⟩,⟨Z1041,(R Z5166 u78 78),Z1041,Z1041⟩,⟨Z1778,(R Z6518 u118 118),Z1778,Z1778⟩,⟨Z2978,(R (R Z7593 u28 28) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z351 u87 87),(R Z4756 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1207 23),Z5321,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2035,(R Z6823 u104 104),Z2035,Z2035⟩,⟨Z3380,(R (R Z7833 u104 104) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u107 Z547 107),Z4892,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1383 u28 28),Z5615,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),(R Z7027 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R Z5079 u78 78),Z934,Z934⟩,⟨Z1582,Z6142,Z1582,Z1582⟩,⟨(R u113 Z2726 113),(R Z7434 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4508,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,Z5210,Z1102,Z1102⟩,⟨Z1849,(R Z6662 u104 104),Z1849,Z1849⟩,⟨(R u107 Z3041 107),(R Z7639 u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z378 u16 16),Z4782,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5384,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2068 56),Z6861,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3451⟩,⟨⟨Z594,Z4922,Z594,Z594⟩,⟨Z1410,(R Z5686 u127 127),Z1410,Z1410⟩,⟨(R u49 Z2505 49),(R Z7114 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z993,(R Z5117 u78 78),Z993,Z993⟩,⟨(R (R Z1623 u87 87) u127 127),Z6302,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z7475 u104 104) u118 118),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z268,Z4568,Z268,Z268⟩,⟨(R Z1142 u94 94),Z5245,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R Z1888 u104 104) u108 108),(R Z6744 u118 118),(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨(R u109 Z3141 109),(R Z7676 u104 104),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u65 Z437 65),Z4827,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1293,(R Z5453 u127 127),Z1293,Z1293⟩,⟨(R u43 Z2212 43),Z6905,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3498⟩,⟨⟨(R u109 Z664 109),Z4955,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1467 30),(R Z5742 u127 127),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2522,Z7190,Z2522,Z2522⟩,Z3756⟩⟩,⟨⟨⟨Z139,(R Z4162 u78 78),Z139,Z139⟩,⟨Z1024,(R Z5141 u78 78),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6426 u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2893,Z7544,Z2893,Z2893⟩⟩,⟨⟨Z300,(R Z4733 u78 78),Z300,Z300⟩,⟨(R u23 Z1160 23),Z5271,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1959,Z6794,Z1959,Z1959⟩,⟨Z3317,(R (R (R Z7755 u28 28) u104 104) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z495,(R Z4858 u127 127),Z495,Z495⟩,⟨Z1335,(R Z5498 u127 127),Z1335,Z1335⟩,⟨(R u43 Z2244 43),(R Z6976 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3559⟩,⟨⟨(R Z776 u111 111),Z5010,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u30 Z1521 30),Z5790,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u49 Z2588 49),(R Z7238 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R Z5063 u78 78),Z908,Z908⟩,⟨(R u30 Z1544 30),(R Z6062 u28 28),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7411,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z186,Z4332,Z186,Z186⟩,⟨Z1076,(R Z5181 u78 78),Z1076,Z1076⟩,⟨Z1782,(R Z6550 u28 28),Z1782,Z1782⟩,⟨Z2990,(R Z7608 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z356,(R Z4760 u78 78),Z356,Z356⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5361,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R (R Z2046 u104 104) u111 111),(R Z6829 u28 28),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨Z3395,(R (R Z7838 u104 104) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u107 Z556 107),(R Z4905 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1389,(R Z5637 u127 127),Z1389,Z1389⟩,⟨(R u45 Z2334 45),(R Z7047 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R Z5089 u78 78),Z970,Z970⟩,⟨(R u23 Z1586 23),Z6178,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u56 Z2750 56),Z7442,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4532,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1106 30),Z5214,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1858,Z6682,Z1858,Z1858⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7648 u28 28) u118 118),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z382,Z4788,Z382,Z382⟩,⟨Z1254,Z5431,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6869 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3460⟩,⟨⟨(R u80 Z603 80),Z4927,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1441,Z5708,Z1441,Z1441⟩,⟨(R u113 Z2509 113),(R (R Z7133 u28 28) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4126 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,(R Z5125 u78 78),Z1001,Z1001⟩,⟨Z1656,Z6350,Z1656,Z1656⟩,⟨(R u56 Z2846 56),(R Z7483 u118 118),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z276,(R Z4588 u127 127),Z276,Z276⟩,⟨(R (R Z1147 u94 94) u118 118),Z5250,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R u109 Z1918 109),Z6761,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z3158,(R Z7682 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z449 65),Z4831,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,(R Z5463 u127 127),Z1304,Z1304⟩,⟨(R u43 Z2218 43),Z6934,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3512⟩,⟨⟨(R Z693 u16 16),(R Z4965 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1504,Z5755,Z1504,Z1504⟩,⟨(R u49 Z2529 49),(R Z7196 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3810⟩⟩,⟨⟨⟨Z159,(R Z4182 u78 78),Z159,Z159⟩,⟨Z1028,(R Z5148 u78 78),Z1028,Z1028⟩,⟨Z1749,Z6450,Z1749,Z1749⟩,⟨(R u113 Z2928 113),Z7558,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4738,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1165 23),Z5286,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1976,Z6801,Z1976,Z1976⟩,⟨Z3326,(R (R Z7763 u28 28) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z505,Z4862,Z505,Z505⟩,⟨Z1342,Z5596,Z1342,Z1342⟩,⟨(R u43 Z2251 43),Z6980,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3575⟩,⟨⟨(R u112 (R u80 Z821 80) 112),Z5014,(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R u30 Z1525 30),(R Z5837 u127 127),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2604 113),Z7246,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5027,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1530 30),Z5978,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u113 Z2616 113),Z7275,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z173,Z4214,Z173,Z173⟩,⟨Z1033,(R (R Z5156 u78 78) u127 127),Z1033,Z1033⟩,⟨Z1769,(R Z6478 u118 118),Z1769,Z1769⟩,⟨(R u60 Z2949 60),Z7571,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z335,Z4745,Z335,Z335⟩,⟨(R u23 Z1172 23),Z5301,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R (R (R Z1995 u104 104) u110 110) u118 118),Z6811,(R (R (R Z1995 u104 104) u110 110) u118 118),(R (R (R Z1995 u104 104) u110 110) u118 118)⟩,⟨Z3352,(R Z7805 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z510 u78 78),Z4870,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,Z5602,Z1353,Z1353⟩,⟨(R u45 Z2309 45),(R Z7010 u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R Z5071 u78 78),Z924,Z924⟩,⟨Z1575,Z6090,Z1575,Z1575⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7424 u28 28),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z191,Z4426,Z191,Z191⟩,⟨(R Z1091 u87 87),Z5196,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1818 107),Z6618,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2995 u124 124),(R Z7620 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z365,Z4768,Z365,Z365⟩,⟨(R u56 Z1219 56),Z5373,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2053,(R Z6843 u28 28),Z2053,Z2053⟩,Z3418⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4911 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1397,Z5661,Z1397,Z1397⟩,⟨(R u45 Z2339 45),Z7092,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4052 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u87 87),(R Z5094 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1591,Z6206,Z1591,Z1591⟩,⟨(R u56 (R u23 Z2796 23) 56),(R Z7451 u28 28),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z244,Z4554,Z244,Z244⟩,⟨(R u30 Z1113 30),Z5235,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1866,(R Z6721 u28 28),Z1866,Z1866⟩,⟨Z3105,Z7664,Z3105,Z3105⟩⟩,⟨⟨Z391,(R Z4798 u127 127),Z391,Z391⟩,⟨Z1281,Z5443,Z1281,Z1281⟩,⟨Z2177,Z6875,Z2177,Z2177⟩,Z3467⟩,⟨⟨(R u45 Z622 45),Z4940,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1453,(R Z5716 u127 127),Z1453,Z1453⟩,⟨(R u113 Z2514 113),(R Z7158 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4144 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R Z5130 u78 78),Z1016,Z1016⟩,⟨(R u80 Z1668 80),(R Z6386 u118 118),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u56 Z2856 56),Z7509,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z289,Z4644,Z289,Z289⟩,⟨(R u23 Z1153 23),Z5258,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 Z1936 109),(R Z6783 u28 28),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z3232 u64 64),Z7707,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z475,Z4839,Z475,Z475⟩,⟨(R u30 Z1313 30),(R Z5472 u127 127),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2232 107),(R Z6953 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3525⟩,⟨⟨(R Z749 u16 16),Z4989,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1513 u94 94),Z5766,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2551 113),Z7215,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5046 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1534 30),(R Z6006 u104 104),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7280 u104 104),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z177,Z4228,Z177,Z177⟩,⟨Z1037,(R Z5163 u78 78),Z1037,Z1037⟩,⟨Z1774,Z6506,Z1774,Z1774⟩,⟨(R u60 Z2962 60),Z7575,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z348,(R Z4752 u78 78),Z348,Z348⟩,⟨(R u23 Z1203 23),Z5315,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2020,Z6815,Z2020,Z2020⟩,⟨Z3375,(R Z7812 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u43 Z522 43),(R Z4882 u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1358 u94 94),Z5609,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2322 109),(R Z7022 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3980 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z931,(R Z5076 u78 78),Z931,Z931⟩,⟨Z1579,Z6118,Z1579,Z1579⟩,⟨(R u113 Z2719 113),Z7429,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4468 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1097 30),Z5206,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u107 Z1830 107),(R Z6654 u104 104),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7628 u118 118),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4773,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1239,Z5380,Z1239,Z1239⟩,⟨(R u56 Z2061 56),Z6856,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3436⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4919 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1407,Z5665,Z1407,Z1407⟩,⟨(R u49 Z2490 49),(R Z7108 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R (R Z5101 u78 78) u127 127),Z989,Z989⟩,⟨(R Z1619 u87 87),Z6222,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7466,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z262,Z4562,Z262,Z262⟩,⟨Z1124,Z5239,Z1124,Z1124⟩,⟨(R (R Z1884 u104 104) u108 108),Z6728,(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨(R u45 Z3121 45),(R Z7673 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z406,Z4811,Z406,Z406⟩,⟨Z1287,Z5447,Z1287,Z1287⟩,⟨(R (R Z2203 u108 108) u110 110),(R Z6895 u104 104),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,Z3493⟩,⟨⟨(R u109 Z659 109),(R Z4951 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1464 u124 124),(R Z5731 u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2518 113),Z7164,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4152 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1020,(R Z5138 u78 78),Z1020,Z1020⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6410 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7528 u28 28),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z4688,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1157 23),Z5268,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1950,(R Z6789 u118 118),Z1950,Z1950⟩,⟨Z3237,(R (R Z7748 u28 28) u104 104),Z3237,Z3237⟩⟩,⟨⟨Z484,Z4849,Z484,Z484⟩,⟨(R u30 Z1325 30),(R Z5487 u127 127),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2239 107),(R Z6967 u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3553⟩,⟨⟨(R u80 Z755 80),Z5000,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1517 u94 94),Z5777,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2558 113),(R Z7232 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,(R Z5060 u78 78),Z904,Z904⟩,⟨(R u30 Z1539 30),Z6050,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u60 Z2648 60),(R Z7401 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z183,Z4254,Z183,Z183⟩,⟨Z1042,(R Z5170 u78 78),Z1042,Z1042⟩,⟨Z1779,Z6526,Z1779,Z1779⟩,⟨Z2979,(R Z7594 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R Z352 u87 87),(R Z4757 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5325,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2038,Z6824,Z2038,Z2038⟩,⟨Z3392,(R Z7834 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u107 Z548 107),(R Z4893 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1385 u28 28),(R Z5616 u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2326 109),Z7028,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R Z5080 u78 78),Z936,Z936⟩,⟨(R u23 Z1583 23),Z6150,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R Z2731 u118 118),Z7436,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4512 u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1103 30),Z5211,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1850,(R Z6666 u104 104),Z1850,Z1850⟩,⟨(R u107 Z3045 107),(R Z7644 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4783 u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5388,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6863 u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3452⟩,⟨⟨(R u80 Z596 80),Z4924,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1411,Z5696,Z1411,Z1411⟩,⟨(R u113 Z2506 113),Z7115,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4120 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,(R Z5118 u78 78),Z995,Z995⟩,⟨Z1625,Z6318,Z1625,Z1625⟩,⟨(R u56 Z2841 56),(R Z7476 u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z271,Z4582,Z271,Z271⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z5246 u127 127),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R (R Z1889 u104 104) u108 108),Z6745,(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨(R u109 Z3150 109),(R Z7678 u118 118),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4828,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1299,Z5454,Z1299,Z1299⟩,⟨(R u43 Z2213 43),(R Z6911 u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3500⟩,⟨⟨(R Z665 u78 78),Z4956,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1468 30),(R Z5752 u127 127),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u49 Z2526 49),Z7191,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4164 u78 78),Z141,Z141⟩,⟨Z1025,(R Z5142 u78 78),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6430,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2902 49),(R Z7552 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u23 Z308 23),Z4734,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1161 23),Z5275,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1962,Z6795,Z1962,Z1962⟩,⟨Z3318,(R (R Z7756 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z499,Z4859,Z499,Z499⟩,⟨Z1336,(R Z5508 u127 127),Z1336,Z1336⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6977,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3560⟩,⟨⟨(R u112 (R u80 Z810 80) 112),(R Z5011 u127 127),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u30 Z1522 30),Z5794,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2600,Z7240,Z2600,Z2600⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,(R Z5064 u78 78),Z920,Z920⟩,⟨(R u30 Z1545 30),Z6074,(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7413 u28 28),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z187,Z4362,Z187,Z187⟩,⟨Z1077,(R (R Z5182 u78 78) u127 127),Z1077,Z1077⟩,⟨Z1784,(R (R Z6554 u28 28) u118 118),Z1784,Z1784⟩,⟨Z2991,Z7609,Z2991,Z2991⟩⟩,⟨⟨Z357,(R Z4761 u78 78),Z357,Z357⟩,⟨(R u56 Z1214 56),(R Z5362 u127 127),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2047 u104 104) u111 111),(R Z6833 u104 104),(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨Z3397,(R Z7843 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u107 Z557 107),(R Z4906 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1390,Z5641,Z1390,Z1390⟩,⟨(R u45 Z2335 45),Z7048,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R Z5090 u78 78),Z971,Z971⟩,⟨(R u23 Z1587 23),Z6182,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨Z2754,(R (R Z7447 u28 28) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z4548,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1109 30),Z5215,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1859,(R Z6690 u118 118),Z1859,Z1859⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7649 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u80 Z384 80),Z4789,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1275,Z5432,Z1275,Z1275⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6870 u104 104) u118 118),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3462⟩,⟨⟨Z605,Z4931,Z605,Z605⟩,⟨Z1442,Z5709,Z1442,Z1442⟩,⟨(R u113 Z2510 113),(R Z7134 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4130 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1002,(R (R Z5126 u78 78) u127 127),Z1002,Z1002⟩,⟨(R u128 Z1658 128),Z6358,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u56 Z2847 56),(R Z7502 u28 28),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z277,Z4600,Z277,Z277⟩,⟨(R u23 Z1149 23),Z5251,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1924 109),Z6779,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u30 Z3176 30),(R Z7683 u118 118),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z455,Z4832,Z455,Z455⟩,⟨Z1305,Z5464,Z1305,Z1305⟩,⟨(R u43 Z2222 43),(R Z6936 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3515⟩,⟨⟨Z724,Z4980,Z724,Z724⟩,⟨Z1506,Z5759,Z1506,Z1506⟩,⟨(R u49 Z2530 49),Z7197,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3811⟩⟩,⟨⟨⟨Z160,(R Z4184 u78 78),Z160,Z160⟩,⟨Z1029,(R Z5149 u78 78),Z1029,Z1029⟩,⟨Z1754,(R Z6454 u28 28),Z1754,Z1754⟩,⟨(R u113 Z2934 113),(R Z7561 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z328,Z4739,Z328,Z328⟩,⟨(R u23 Z1166 23),Z5290,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R (R (R Z1990 u104 104) u110 110) u118 118),(R Z6802 u118 118),(R (R (R Z1990 u104 104) u110 110) u118 118),(R (R (R Z1990 u104 104) u110 110) u118 118)⟩,⟨Z3328,(R Z7797 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z506 u78 78),Z4866,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1343,(R Z5597 u127 127),Z1343,Z1343⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6994 u28 28),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3578⟩,⟨⟨(R u112 (R u80 Z822 80) 112),Z5015,(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R u30 Z1526 30),(R Z5842 u127 127),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u113 Z2605 113),(R (R Z7251 u28 28) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5030,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1531 30),(R Z5990 u28 28),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u113 Z2617 113),Z7276,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z174,Z4216,Z174,Z174⟩,⟨Z1034,(R Z5157 u78 78),Z1034,Z1034⟩,⟨Z1770,Z6482,Z1770,Z1770⟩,⟨(R u60 Z2958 60),(R Z7572 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z341,Z4749,Z341,Z341⟩,⟨(R u23 Z1173 23),(R Z5302 u127 127),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1996,(R Z6812 u104 104),Z1996,Z1996⟩,⟨Z3353,(R Z7808 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R Z511 u78 78),Z4874,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1354 u94 94),Z5606,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2310 45),Z7013,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3976,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R (R Z5072 u78 78) u127 127),Z926,Z926⟩,⟨Z1576,Z6094,Z1576,Z1576⟩,⟨Z2681,Z7426,Z2681,Z2681⟩⟩,⟨⟨Z192,Z4430,Z192,Z192⟩,⟨Z1093,Z5197,Z1093,Z1093⟩,⟨(R u107 Z1819 107),(R Z6630 u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2996 u124 124),(R Z7623 u118 118),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z366,Z4769,Z366,Z366⟩,⟨(R u56 Z1220 56),Z5374,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2055 56),(R (R Z6844 u28 28) u118 118),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3432⟩,⟨⟨(R Z587 u16 16),(R Z4913 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1398,(R Z5662 u127 127),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7095,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z985 u87 87),(R Z5095 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u23 Z1592 23),(R Z6210 u104 104),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7462 u104 104),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z247,Z4555,Z247,Z247⟩,⟨Z1114,Z5236,Z1114,Z1114⟩,⟨Z1867,Z6724,Z1867,Z1867⟩,⟨(R u45 Z3108 45),Z7665,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u80 Z393 80),Z4801,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1283,Z5444,Z1283,Z1283⟩,⟨Z2178,(R Z6878 u118 118),Z2178,Z2178⟩,Z3488⟩,⟨⟨(R u45 Z628 45),Z4942,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1461 u124 124),Z5723,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2515 113),(R Z7160 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4146 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,(R Z5132 u78 78),Z1017,Z1017⟩,⟨(R u128 Z1669 128),Z6394,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u56 Z2859 56),(R Z7523 u28 28),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z292,Z4652,Z292,Z292⟩,⟨(R u23 Z1154 23),Z5262,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1939,Z6786,Z1939,Z1939⟩,⟨(R Z3234 u64 64),(R Z7727 u118 118),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z478,Z4843,Z478,Z478⟩,⟨(R u30 Z1314 30),Z5475,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2233 107),Z6959,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3536⟩,⟨⟨(R u80 Z751 80),(R Z4990 u127 127),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1514 u94 94),(R Z5767 u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2552 113),Z7222,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5056 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1535 30),(R Z6014 u118 118),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7284,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z180,Z4248,Z180,Z180⟩,⟨Z1039,(R (R Z5164 u78 78) u127 127),Z1039,Z1039⟩,⟨Z1775,(R Z6510 u104 104),Z1775,Z1775⟩,⟨Z2965,Z7576,Z2965,Z2965⟩⟩,⟨⟨(R Z349 u87 87),(R Z4753 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5316,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2021,Z6818,Z2021,Z2021⟩,⟨Z3376,(R (R Z7819 u104 104) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u43 Z531 43),Z4883,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1359 u94 94),Z5610,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z7023 u104 104) u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3617⟩⟩,⟨⟨⟨Z35,Z3984,Z35,Z35⟩,⟨Z932,(R Z5077 u78 78),Z932,Z932⟩,⟨(R u23 Z1580 23),(R Z6130 u28 28),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2720 113),(R Z7430 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4474,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R Z5207 u127 127),Z1098,Z1098⟩,⟨Z1837,(R (R Z6658 u104 104) u118 118),Z1837,Z1837⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7633 u28 28),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4774,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1248 u87 87),(R Z5381 u127 127),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2062,(R Z6857 u104 104),Z2062,Z2062⟩,Z3437⟩,⟨⟨(R u80 Z592 80),(R (R Z4920 u78 78) u127 127),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1408,Z5666,Z1408,Z1408⟩,⟨(R u49 Z2492 49),Z7110,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4096,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,(R Z5115 u78 78),Z990,Z990⟩,⟨(R (R Z1620 u87 87) u127 127),Z6226,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7470 u118 118),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z263,Z4564,Z263,Z263⟩,⟨Z1127,Z5240,Z1127,Z1127⟩,⟨(R (R Z1885 u104 104) u108 108),Z6736,(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨(R u109 Z3137 109),(R (R Z7674 u104 104) u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4812 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1290,Z5448,Z1290,Z1290⟩,⟨(R (R Z2204 u108 108) u110 110),(R Z6897 u118 118),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,Z3495⟩,⟨⟨(R u109 Z660 109),Z4953,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1465 u124 124),(R Z5737 u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2519 113),(R Z7167 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4154 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1021,(R Z5139 u78 78),Z1021,Z1021⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6418,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7542 u118 118),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4692 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1158 23),Z5269,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1955,Z6790,Z1955,Z1955⟩,⟨(R u128 (R u112 Z3306 112) 128),(R (R Z7750 u28 28) u118 118),(R u128 (R u112 Z3306 112) 128),(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨Z488,Z4853,Z488,Z488⟩,⟨(R u30 Z1326 30),(R Z5493 u127 127),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2240 107),(R Z6972 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3555⟩,⟨⟨(R u80 Z758 80),(R Z5001 u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1518,(R Z5778 u127 127),Z1518,Z1518⟩,⟨Z2575,(R Z7234 u118 118),Z2575,Z2575⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,(R Z5061 u78 78),Z905,Z905⟩,⟨(R u30 Z1540 30),Z6054,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨Z2664,Z7406,Z2664,Z2664⟩⟩,⟨⟨Z184,Z4274,Z184,Z184⟩,⟨(R u23 Z1044 23),(R (R Z5171 u78 78) u127 127),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1780,(R Z6542 u28 28),Z1780,Z1780⟩,⟨Z2982,(R Z7606 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z353,(R Z4758 u78 78),Z353,Z353⟩,⟨(R u23 Z1209 23),(R Z5326 u127 127),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R (R Z2043 u104 104) u111 111),(R Z6825 u118 118),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨Z3393,(R Z7835 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u107 Z551 107),(R Z4903 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1387,(R Z5624 u127 127),Z1387,Z1387⟩,⟨(R u109 Z2327 109),(R Z7031 u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z941 23),(R Z5086 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1584,(R Z6154 u118 118),Z1584,Z1584⟩,⟨(R u56 Z2748 56),(R Z7438 u104 104),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4514,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1104 30),Z5212,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1853,(R Z6674 u118 118),Z1853,Z1853⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7646 u28 28) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z380,Z4784,Z380,Z380⟩,⟨(R (R Z1252 u87 87) u120 120),Z5395,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6865 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3454⟩,⟨⟨(R u80 Z597 80),Z4925,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1412,(R Z5697 u127 127),Z1412,Z1412⟩,⟨(R u113 Z2507 113),(R Z7129 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3686⟩⟩,⟨⟨⟨Z87,(R Z4122 u78 78),Z87,Z87⟩,⟨Z996,(R Z5119 u78 78),Z996,Z996⟩,⟨(R u30 Z1627 30),(R Z6326 u104 104),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u56 Z2843 56),(R Z7479 u118 118),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z272,Z4584,Z272,Z272⟩,⟨(R (R Z1145 u94 94) u118 118),Z5247,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1890,(R Z6754 u28 28),Z1890,Z1890⟩,⟨(R u109 Z3151 109),Z7679,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z443 65),Z4829,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1301,Z5458,Z1301,Z1301⟩,⟨(R u43 Z2214 43),(R Z6913 u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3501⟩,⟨⟨(R u30 Z688 30),Z4960,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1471 30),Z5753,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u49 Z2527 49),(R Z7192 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3765⟩⟩,⟨⟨⟨Z146,(R Z4166 u78 78),Z146,Z146⟩,⟨Z1026,(R Z5146 u78 78),Z1026,Z1026⟩,⟨Z1731,(R Z6434 u118 118),Z1731,Z1731⟩,⟨(R u113 Z2921 113),(R Z7554 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z309,Z4735,Z309,Z309⟩,⟨(R u23 Z1162 23),(R Z5276 u127 127),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1965,(R Z6796 u28 28),Z1965,Z1965⟩,⟨Z3322,(R (R Z7759 u28 28) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z500,Z4860,Z500,Z500⟩,⟨Z1337,Z5587,Z1337,Z1337⟩,⟨(R u43 Z2246 43),(R Z6978 u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3561⟩,⟨⟨(R u112 (R u80 Z812 80) 112),Z5012,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R u30 Z1523 30),Z5826,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u113 Z2602 113),(R Z7242 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z5065 u78 78),Z921,Z921⟩,⟨Z1572,(R Z6078 u104 104),Z1572,Z1572⟩,⟨(R Z2677 u120 120),Z7416,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z188,Z4364,Z188,Z188⟩,⟨Z1088,(R (R Z5192 u78 78) u127 127),Z1088,Z1088⟩,⟨(R u43 Z1789 43),(R Z6562 u28 28),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2992,Z7613,Z2992,Z2992⟩⟩,⟨⟨Z359,(R Z4762 u78 78),Z359,Z359⟩,⟨(R u56 Z1216 56),Z5363,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2048 u111 111),(R Z6835 u118 118),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3399⟩,⟨⟨(R u107 Z558 107),(R Z4908 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1391,(R Z5642 u127 127),Z1391,Z1391⟩,⟨(R u45 Z2336 45),Z7079,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4046 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,(R Z5091 u78 78),Z972,Z972⟩,⟨Z1588,Z6186,Z1588,Z1588⟩,⟨Z2759,(R Z7448 u28 28),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z233 65),(R Z4550 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1110 30),Z5216,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1861,(R Z6694 u118 118),Z1861,Z1861⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7661 u104 104),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨Z385,Z4791,Z385,Z385⟩,⟨Z1276,Z5433,Z1276,Z1276⟩,⟨Z2155,(R Z6871 u104 104),Z2155,Z2155⟩,Z3463⟩,⟨⟨(R u80 Z608 80),Z4935,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1445,Z5710,Z1445,Z1445⟩,⟨(R u113 Z2511 113),(R Z7146 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4132 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R Z5127 u78 78),Z1005,Z1005⟩,⟨(R u80 Z1659 80),(R Z6362 u28 28),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u56 Z2850 56),(R Z7506 u104 104),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z283,Z4616,Z283,Z283⟩,⟨(R u23 Z1150 23),Z5252,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1925 109),Z6780,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z3179 u64 64),(R (R Z7693 u28 28) u118 118),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z459,Z4836,Z459,Z459⟩,⟨Z1306,Z5465,Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R Z6940 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3517⟩,⟨⟨(R Z746 u16 16),Z4981,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1507,(R Z5760 u127 127),Z1507,Z1507⟩,⟨(R u49 Z2531 49),Z7200,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3813⟩⟩,⟨⟨⟨Z161,(R (R Z4186 u78 78) u127 127),Z161,Z161⟩,⟨Z1030,(R Z5150 u78 78),Z1030,Z1030⟩,⟨Z1755,Z6466,Z1755,Z1755⟩,⟨(R u113 Z2937 113),Z7567,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z330,Z4740,Z330,Z330⟩,⟨(R u23 Z1167 23),(R Z5291 u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R (R Z1991 u104 104) u110 110),Z6803,(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨Z3337,Z7798,Z3337,Z3337⟩⟩,⟨⟨(R Z507 u78 78),(R Z4867 u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1347,Z5598,Z1347,Z1347⟩,⟨(R u45 Z2300 45),(R (R Z6995 u28 28) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3598⟩,⟨⟨(R u112 (R u80 Z823 80) 112),Z5019,(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨(R u30 Z1527 30),(R Z5852 u127 127),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u113 Z2612 113),(R Z7255 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5035 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1532 30),Z5998,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨Z2626,(R Z7278 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z175,Z4220,Z175,Z175⟩,⟨Z1035,(R Z5158 u78 78),Z1035,Z1035⟩,⟨Z1771,Z6486,Z1771,Z1771⟩,⟨(R u60 Z2959 60),Z7573,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z344,(R Z4750 u127 127),Z344,Z344⟩,⟨(R u23 Z1174 23),(R Z5312 u127 127),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2017,Z6813,Z2017,Z2017⟩,⟨Z3357,Z7809,Z3357,Z3357⟩⟩,⟨⟨Z512,Z4876,Z512,Z512⟩,⟨(R Z1355 u94 94),(R Z5607 u127 127),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2311 45),(R Z7016 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3978 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R Z5073 u78 78),Z927,Z927⟩,⟨(R u23 Z1577 23),Z6102,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2688 49),Z7427,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z193,Z4440,Z193,Z193⟩,⟨(R Z1094 u87 87),Z5198,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1827 107),(R Z6638 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2998 u124 124),Z7624,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z369,Z4771,Z369,Z369⟩,⟨(R u56 Z1221 56),Z5375,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2056,(R Z6845 u28 28),Z2056,Z2056⟩,Z3433⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4914 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1399,Z5663,Z1399,Z1399⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7101 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z5096 u78 78),Z986,Z986⟩,⟨Z1599,Z6214,Z1599,Z1599⟩,⟨(R u23 Z2807 23),Z7463,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z260,Z4556,Z260,Z260⟩,⟨(R u30 Z1115 30),Z5237,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1873,(R Z6725 u104 104),Z1873,Z1873⟩,⟨(R u45 Z3115 45),(R Z7669 u118 118),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u80 Z396 80),Z4803,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1284,Z5445,Z1284,Z1284⟩,⟨Z2201,Z6889,Z2201,Z2201⟩,Z3489⟩,⟨⟨(R u45 Z634 45),Z4946,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1462 u124 124),(R Z5724 u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2516 113),(R Z7161 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4148 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,(R Z5136 u78 78),Z1018,Z1018⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6402,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7525 u28 28) u104 104),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4668,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1155 23),Z5266,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1943,(R Z6787 u104 104),Z1943,Z1943⟩,⟨(R Z3235 u64 64),(R (R Z7742 u28 28) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z480,Z4847,Z480,Z480⟩,⟨Z1317,(R Z5480 u127 127),Z1317,Z1317⟩,⟨(R u107 Z2234 107),(R Z6965 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3539⟩,⟨⟨(R u80 Z752 80),Z4991,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1515 u94 94),Z5768,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2556 113),(R Z7223 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5057 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1536 30),Z6022,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7399,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z181,(R Z4250 u127 127),Z181,Z181⟩,⟨Z1040,(R Z5165 u78 78),Z1040,Z1040⟩,⟨Z1776,Z6514,Z1776,Z1776⟩,⟨Z2971,(R (R Z7591 u28 28) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R Z350 u87 87),(R Z4755 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1206 23),Z5317,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2022,(R Z6819 u28 28),Z2022,Z2022⟩,⟨Z3378,(R Z7823 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u107 Z542 107),Z4887,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,Z5611,Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R Z7024 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R Z5078 u78 78),Z933,Z933⟩,⟨(R u23 Z1581 23),Z6138,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2725 113),Z7431,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4476,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1100 30),Z5209,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1841,(R Z6661 u104 104),Z1841,Z1841⟩,⟨(R u43 Z3018 43),(R Z7637 u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z377 u16 16),Z4778,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5383,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u56 Z2065 56),Z6858,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3439⟩,⟨⟨Z593,Z4921,Z593,Z593⟩,⟨Z1409,(R Z5671 u127 127),Z1409,Z1409⟩,⟨(R u49 Z2496 49),(R Z7112 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,(R Z5116 u78 78),Z992,Z992⟩,⟨(R (R Z1622 u87 87) u127 127),Z6298,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7474 u104 104),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z267,Z4566,Z267,Z267⟩,⟨Z1133,Z5241,Z1133,Z1133⟩,⟨(R Z1887 u108 108),(R Z6742 u104 104),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u109 Z3139 109),(R Z7675 u104 104),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4826,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1292,Z5452,Z1292,Z1292⟩,⟨(R Z2205 u108 108),Z6898,(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3496⟩,⟨⟨(R u109 Z663 109),Z4954,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1466,Z5741,Z1466,Z1466⟩,⟨(R u113 Z2521 113),Z7170,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4156 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1022,(R Z5140 u78 78),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6422,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7543,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4732 u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1159 23),Z5270,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1956,Z6793,Z1956,Z1956⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R (R Z7754 u28 28) u104 104),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨Z489,Z4857,Z489,Z489⟩,⟨Z1327,Z5497,Z1327,Z1327⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z6975,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3557⟩,⟨⟨Z764,Z5002,Z764,Z764⟩,⟨(R u30 Z1520 30),Z5789,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2579 49),Z7235,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,(R Z5062 u78 78),Z906,Z906⟩,⟨(R u30 Z1541 30),Z6058,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨Z2670,Z7408,Z2670,Z2670⟩⟩,⟨⟨Z185,Z4330,Z185,Z185⟩,⟨Z1067,(R (R Z5177 u78 78) u127 127),Z1067,Z1067⟩,⟨Z1781,(R (R Z6546 u28 28) u104 104),Z1781,Z1781⟩,⟨Z2989,Z7607,Z2989,Z2989⟩⟩,⟨⟨Z354,(R Z4759 u78 78),Z354,Z354⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5351 u127 127),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R (R Z2044 u104 104) u111 111),Z6826,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨Z3394,(R (R Z7837 u104 104) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u107 Z554 107),(R Z4904 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1388,(R Z5631 u127 127),Z1388,Z1388⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7032 u118 118),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4024,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R (R Z5087 u78 78) u127 127),Z960,Z960⟩,⟨Z1585,Z6162,Z1585,Z1585⟩,⟨(R u56 Z2749 56),(R Z7440 u118 118),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4528,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z5213,Z1105,Z1105⟩,⟨Z1856,Z6677,Z1856,Z1856⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7647 u28 28),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z4787,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1253 u120 120),(R Z5417 u127 127),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6867,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3458⟩,⟨⟨(R u80 Z602 80),Z4926,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1440,(R Z5707 u127 127),Z1440,Z1440⟩,⟨(R u113 Z2508 113),(R (R Z7131 u28 28) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3688⟩⟩,⟨⟨⟨Z88,(R Z4124 u78 78),Z88,Z88⟩,⟨Z999,(R Z5120 u78 78),Z999,Z999⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6334 u118 118),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u56 Z2844 56),Z7480,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z273,(R Z4586 u127 127),Z273,Z273⟩,⟨(R (R Z1146 u94 94) u118 118),Z5248,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R u45 Z1892 45),(R Z6758 u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z3153 u127 127),Z7680,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1302,Z5462,Z1302,Z1302⟩,⟨(R u43 Z2216 43),Z6933,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3505⟩,⟨⟨(R u30 Z690 30),Z4964,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1503,Z5754,Z1503,Z1503⟩,⟨(R u49 Z2528 49),Z7194,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3787⟩⟩,⟨⟨⟨Z158,(R Z4168 u78 78),Z158,Z158⟩,⟨Z1027,(R (R Z5147 u78 78) u127 127),Z1027,Z1027⟩,⟨Z1742,Z6442,Z1742,Z1742⟩,⟨(R u113 Z2924 113),(R Z7557 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4736,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1164 23),Z5283,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1967,(R Z6800 u104 104),Z1967,Z1967⟩,⟨Z3324,(R Z7760 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z501,Z4861,Z501,Z501⟩,⟨Z1341,Z5592,Z1341,Z1341⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6979,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3572⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z5013,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u30 Z1524 30),(R Z5827 u127 127),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u113 Z2603 113),(R Z7244 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R Z5066 u78 78),Z922,Z922⟩,⟨Z1573,(R Z6086 u118 118),Z1573,Z1573⟩,⟨(R Z2678 u124 124),Z7418,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z189,(R Z4366 u127 127),Z189,Z189⟩,⟨(R Z1089 u87 87),Z5193,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1807,Z6610,Z1807,Z1807⟩,⟨(R Z2993 u124 124),(R Z7614 u118 118),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z360,(R Z4766 u78 78),Z360,Z360⟩,⟨(R u56 Z1217 56),Z5371,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2050,(R Z6841 u28 28),Z2050,Z2050⟩,Z3412⟩,⟨⟨Z559,(R Z4909 u78 78),Z559,Z559⟩,⟨Z1392,(R Z5652 u127 127),Z1392,Z1392⟩,⟨(R u45 Z2337 45),(R Z7089 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4048 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z5092 u78 78),Z982,Z982⟩,⟨(R u23 Z1589 23),Z6190,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2787,(R (R Z7449 u28 28) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),(R Z4552 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1111,Z5220,Z1111,Z1111⟩,⟨Z1862,Z6713,Z1862,Z1862⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7662,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u80 Z387 80),Z4793,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1278,Z5441,Z1278,Z1278⟩,⟨Z2175,(R Z6872 u104 104),Z2175,Z2175⟩,Z3464⟩,⟨⟨(R Z615 u108 108),(R Z4936 u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,Z5711,Z1447,Z1447⟩,⟨(R u113 Z2512 113),(R Z7148 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4138 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,(R Z5128 u78 78),Z1008,Z1008⟩,⟨(R u128 Z1660 128),Z6370,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u56 Z2852 56),Z7507,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z285,(R Z4620 u127 127),Z285,Z285⟩,⟨(R u23 Z1151 23),Z5256,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z1930 109),Z6781,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u128 Z3185 128),(R Z7694 u28 28),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z471,(R Z4837 u127 127),Z471,Z471⟩,⟨Z1307,Z5466,Z1307,Z1307⟩,⟨(R u43 Z2224 43),Z6941,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3521⟩,⟨⟨(R Z747 u16 16),Z4982,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,Z5761,Z1509,Z1509⟩,⟨(R u49 Z2532 49),Z7210,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3816⟩⟩,⟨⟨⟨Z164,(R (R Z4188 u78 78) u127 127),Z164,Z164⟩,⟨Z1031,(R Z5151 u78 78),Z1031,Z1031⟩,⟨Z1756,(R Z6470 u104 104),Z1756,Z1756⟩,⟨Z2942,(R Z7568 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z331,Z4741,Z331,Z331⟩,⟨(R u23 Z1168 23),Z5292,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R (R (R Z1993 u104 104) u110 110) u118 118),Z6806,(R (R (R Z1993 u104 104) u110 110) u118 118),(R (R (R Z1993 u104 104) u110 110) u118 118)⟩,⟨Z3339,(R Z7803 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z508 u78 78),Z4868,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1348,Z5599,Z1348,Z1348⟩,⟨(R u45 Z2307 45),(R (R Z6997 u28 28) u118 118),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3601⟩,⟨⟨(R u80 (R Z824 u78 78) 80),(R Z5020 u127 127),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R u30 Z1528 30),(R Z5862 u127 127),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u113 Z2613 113),Z7267,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30356 ok30356)
