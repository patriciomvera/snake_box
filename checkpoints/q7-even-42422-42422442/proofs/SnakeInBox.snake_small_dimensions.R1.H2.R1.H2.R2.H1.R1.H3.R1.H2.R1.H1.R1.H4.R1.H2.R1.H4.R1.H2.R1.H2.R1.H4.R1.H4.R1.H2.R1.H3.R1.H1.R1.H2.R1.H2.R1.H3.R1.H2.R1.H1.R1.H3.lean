import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s34359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 107763548586026) (lf 57349)) (node (lf 88859811120685952419553314) (lf 6862900443329807499280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691372703) (lf 7822320299542938452008) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925283) (lf 140752454975524) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3383707) (lf 1153014974101405732) (lf 110511187370119)) (node (lf 24741897609229) (lf 927820696129224720) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 1080958476622889004) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 738665109706276872) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394254614662) (lf 89620801847326) (lf 1044928579018129450) (lf 927828394254614662)) (node (lf 62126769446929) (lf 8264979098121896673304) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843385361) (lf 7379562422871689527354) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856689) (lf 6272631652368769122316) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159239) (lf 102265521111098) (lf 1071961172301299772) (lf 12282159239)) (node (lf 1107989974220062870) (lf 8264961087021922041886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385241) (lf 131949449314380) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 8781451897892126474254) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3408215) (lf 11945869362) (lf 1597579)) (node (lf 3288670247) (lf 774698303832293392) (lf 3288670247) (lf 3288670247)) (node (lf 17181450430) (lf 94563100639276) (lf 17181450430) (lf 17181450430)) (node (lf 15906676933) (lf 129756532932668) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399556) (lf 107212048007184) (lf 936838887815741476) (lf 7379454317793767399556)) (node (lf 97318390292645) (lf 7822131139562495524888) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1080966172666970158) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 7231916385199915925512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605734408) (lf 900827139401121836) (lf 8781713122063677227050) (lf 10035389090457605734408)) (node (lf 864788446778294416) (lf 954846689524023320) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1080987069898670224) (lf 8855392020763685584954) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880243) (lf 8707628891700623392780) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959644171) (lf 105564055994432) (lf 140753326932028) (lf 3959644171)) (node (lf 991257) (lf 8265042151815214858270) (lf 991257) (lf 991257)) (node (lf 680011) (lf 14161117196) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 129752305074196) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 130854635290686) (lf 10000375941)) (node (lf 128104447402149) (lf 954842291477266448) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276696404162) (lf 7379535393577343860780) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 5239505895649074839560) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 864774695634100248) (lf 8707908128071660404772) (lf 42334217707533)) (node (lf 26941189349391) (lf 774702701878804504) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322785372643846045710) (lf 1008919572671741998) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1080995317913796814) (lf 8560172030501967134728) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 936845489248239752) (lf 107214866432046) (lf 9002866888664269963312) (lf 936845489248239752)) (node (lf 417813) (lf 6715371534432717832222) (lf 417813) (lf 417813)) (node (lf 134704738771093) (lf 7822347334334842257472) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 1153025967607234572) (lf 16577781943) (lf 16577781943))) (node (node (lf 1288046537603203086) (lf 131954482479180) (lf 1153049061915164752) (lf 1288046537603203086)) (node (lf 138001260109995) (lf 6862963506918730334248) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 1071979316391034894) (lf 6510321749) (lf 6510321749)) (node (lf 3326245) (lf 9002812830075578630164) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 17181802604) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 8265006115321614434320) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874309) (lf 7822320301741961707564) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 90169080578056) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789811215) (lf 107212987285534) (lf 140748628918310) (lf 43432789811215)) (node (lf 35737416622125) (lf 927825091356901400) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434573) (lf 8265006136212335362102) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 6051198665889813790732) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295441557) (lf 1008906383028650038) (lf 855781789896507442) (lf 14295441557)) (node (lf 7852236821) (lf 7600833264370896437278) (lf 7852236821) (lf 7852236821)) (node (lf 1777863) (lf 8855365006862502707272) (lf 1777863) (lf 1777863)) (node (lf 17248985325) (lf 127552879132686) (lf 17248985325) (lf 17248985325))) (node (node (lf 1368227) (lf 6198790635077291409424) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 7084369471799921393704) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668560) (lf 15570985064) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506491) (lf 129753378816036) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 134151828045866) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 8264852992934283558928) (lf 127005875314855) (lf 127005875314855)) (node (lf 105565935583390) (lf 954855485617045544) (lf 105565935583390) (lf 105565935583390)) (node (lf 7315726437) (lf 1071979318270083114) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499205) (lf 3506559) (lf 8707655926492527198244) (lf 110510650499205)) (node (lf 59926403964941) (lf 8855446040869469945872) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 100060658843694) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 8707601867903835865096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898509) (lf 864783498371137576) (lf 140748897353770) (lf 44531361898509)) (node (lf 91882494649641645491191824) (lf 864774696439644184) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178595529) (lf 8855301948771138011194) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314385) (lf 7674584201973245181964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677893641) (lf 900825483422752832) (lf 1044942872669356092) (lf 1677893641)) (node (lf 450585) (lf 837756397210255390) (lf 450585) (lf 450585)) (node (lf 8120901705) (lf 1008919574282502222) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 1044913185855340558) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3359067) (lf 134152364916786) (lf 1089541)) (node (lf 57727112241161) (lf 7379472327789397770256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 1080958476085477420) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1071972722542493758) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 1008913528579162128) (lf 1098968476816998436) (lf 2885804043)) (node (lf 130303739125925) (lf 6346436649659320827928) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 927847081589604398) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1153018270757289992) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 927848737165393964) (lf 801737494722134064) (lf 97316511015049)) (node (lf 1080969475564830864) (lf 7822347312344609701912) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1745107) (lf 1080966173204283450) (lf 1745107) (lf 1745107)) (node (lf 66528306045013) (lf 8707655913298387664908) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1532059) (lf 927851487487967304) (lf 8560226103384309628990) (lf 1532059)) (node (lf 1531963) (lf 1008893184392658974) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 950356287794053132) (lf 1007643) (lf 1007643)) (node (lf 3424537) (lf 6567779561946705330196) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 129755526299716) (lf 13221666949)) (node (lf 128104984289445) (lf 7822239221555506102288) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026937276495052932) (lf 8264979109117012951084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 630578718649188360) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797121270128132100) (lf 900827138058944536) (lf 9003074047650059616292) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 7379472332187444281368) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967755) (lf 116556286296110) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 8707800026287440527368) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 13086851118) (lf 1153029268558086192) (lf 10403094675)) (node (lf 7852236851) (lf 756691603917439006) (lf 7852236851) (lf 7852236851)) (node (lf 1098997070630109332) (lf 8265096213702441074752) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056315) (lf 8707908114877520871436) (lf 2056315) (lf 2056315))) (node (node (lf 10551816850382935736334) (lf 113262784872526) (lf 1153052360450097232) (lf 10551816850382935736334)) (node (lf 1126004372998013082) (lf 774711502937882664) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827023) (lf 14966620196) (lf 1827023) (lf 1827023)) (node (lf 3326247) (lf 1044916484390223892) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3506545) (lf 747687702123823140) (lf 1122313)) (node (lf 129204227498123) (lf 7600959357463881646096) (lf 129204227498123) (lf 129204227498123)) (node (lf 99135754527527676485877828) (lf 927836086473424940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 97865662087176) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 878304192522305566) (lf 7674638261661448142890) (lf 87420906365067)) (node (lf 35737416622097) (lf 83570937151512) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523123217) (lf 900819989085880374) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107241) (lf 93467883945996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 107214598504502) (lf 1098976173398392882) (lf 1237015)) (node (lf 4228309031) (lf 774706005379743774) (lf 4228309031) (lf 4228309031)) (node (lf 1728663) (lf 954873080219074632) (lf 1728663) (lf 1728663)) (node (lf 17181868268) (lf 17181032462) (lf 17181868268) (lf 17181868268))) (node (node (lf 3020234789) (lf 6862873421732043227152) (lf 3020234789) (lf 3020234789)) (node (lf 34638576148527) (lf 7379535391378320605224) (lf 34638576148527) (lf 34638576148527)) (node (lf 106994141370981130044981282) (lf 2097235) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 93469628776486) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 104465416306736) (lf 1335429)) (node (lf 1035927981128999074) (lf 6862945479326081286160) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362592317) (lf 8265096200508301541416) (lf 4362592317) (lf 4362592317)) (node (lf 7315693605) (lf 950367285326413872) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 878288798419763216) (lf 7010564478907416199204) (lf 110511187435657)) (node (lf 33538393350157) (lf 6346391613663047041048) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 1080963973643681838) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 765686707470549000) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175837705) (lf 107213926809644) (lf 8560172049193664806954) (lf 26939175837705)) (node (lf 132503030833321) (lf 8855301930079440338968) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 900822188109135930) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014928) (lf 1153011673955860492) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972861642219094152) (lf 927848738507571264) (lf 1062963868517138492) (lf 972861642219094152)) (node (lf 3691323417) (lf 837756400163045406) (lf 3691323417) (lf 3691323417)) (node (lf 14564368585) (lf 1080980466855444564) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 1153025967741452302) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 13959299132) (lf 4630585349)) (node (lf 2751766537) (lf 8264916043329066860560) (lf 2751766537) (lf 2751766537)) (node (lf 46734412161093) (lf 7379517379178834346028) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1062977069569114216) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 79172890812432) (lf 8707718976887310499876) (lf 13624254603)) (node (lf 130304007577741) (lf 7084306412609045069848) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 105561169854510) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856700463) (lf 1044909887320457224) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697043081) (lf 1008913530458210348) (lf 1153019372953288752) (lf 114908697043081)) (node (lf 133603213631667) (lf 8265096191712208519192) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 8265042170506912530496) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 855760899175579660) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627467) (lf 109962102505544) (lf 8707800059272789360708) (lf 12550627467)) (node (lf 34638576115755) (lf 927828392710619166) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 1044951121422778380) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 8560027921910960783380) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 129756331606096) (lf 2617319431)) (node (lf 1044931881915957412) (lf 7084387473004291375120) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302181895) (lf 864785691555921964) (lf 5302181895) (lf 5302181895)) (node (lf 108807456308923179341512744) (lf 1152998479547695112) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940485) (lf 1008895936929988632) (lf 792724797909237798) (lf 9731940485)) (node (lf 34637770743823) (lf 8264916047727113371672) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297862) (lf 7822257256844736544822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913489) (lf 1153051256106614792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 123158389325870) (lf 9002947953457562779696) (lf 7748434236364146507923)) (node (lf 499749) (lf 8855193846986918133790) (lf 499749) (lf 499749)) (node (lf 729111) (lf 1008911877701107776) (lf 729111) (lf 729111)) (node (lf 2056435) (lf 90169483231246) (lf 2056435) (lf 2056435))) (node (node (lf 999903581552459926) (lf 116561319755860) (lf 1153052362060709992) (lf 999903581552459926)) (node (lf 4094124077) (lf 900812289283047464) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401323098192) (lf 14966718512) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309867) (lf 91270471270436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 6567806592340562624548) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 927820693310636048) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614661) (lf 7822347323339725979692) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 114358336749576) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124972175) (lf 107212987531294) (lf 1153018273038991402) (lf 113810124972175)) (node (lf 26941055115281) (lf 819738700165857304) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395977) (lf 100063611813942) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 104463000387596) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268893331) (lf 102265520750650) (lf 9002866889763781591090) (lf 10268893331)) (node (lf 135802505322675) (lf 900806791724908574) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 954876376337989708) (lf 2023623) (lf 2023623)) (node (lf 210014640652350) (lf 1153011674090078222) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 774711505958748292) (lf 7600743184681767469072) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4228341807) (lf 7379562412976084877352) (lf 4228341807) (lf 4228341807)) (node (lf 1876163) (lf 1004399484933111844) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 127554489745446) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 129754184122416) (lf 1335431)) (node (lf 26940786663461) (lf 7600815242275805528080) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047702576) (lf 1080956277599633448) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 140752455073840) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 837759150552727568) (lf 9002812838871671652388) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 7084261376612771282968) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772278987) (lf 102259682132014) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 8707628889501600137224) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035389073414974177288) (lf 878304193461829676) (lf 8707800044979138199594) (lf 10035389073414974177288)) (node (lf 106114751733905) (lf 8265042148516679974936) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353681) (lf 102262635069498) (lf 132506252353681) (lf 132506252353681)) (node (lf 1990771) (lf 6567806579146423091212) (lf 1990771) (lf 1990771))) (node (node (lf 118757524668552) (lf 1008913531800387648) (lf 1071984262045827132) (lf 118757524668552)) (node (lf 532505) (lf 7822284265248361283614) (lf 532505) (lf 532505)) (node (lf 14564270233) (lf 122604673794056) (lf 14564270233) (lf 14564270233)) (node (lf 3244301) (lf 93468420816916) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 16375513148) (lf 9463472261)) (node (lf 7046832169) (lf 837748699420803088) (lf 7046832169) (lf 7046832169)) (node (lf 97926681115941660810297348) (lf 8264961094718503436332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 140753327874156) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 878296495538143256) (lf 8707745998485074772004) (lf 11476885643)) (node (lf 1062946280693907596) (lf 7822176175558769311768) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523106831) (lf 109959216431150) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192090831) (lf 7231979435594699227144) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936828446616682632) (lf 107213927415852) (lf 1062946276330930224) (lf 936828446616682632)) (node (lf 1089973376418857106) (lf 1008889887468552216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632852) (lf 954868679756578880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974963) (lf 1062926485121630220) (lf 974963) (lf 974963))) (node (node (lf 1261708) (lf 116559171977292) (lf 1153052359644790852) (lf 1261708)) (node (lf 105015911276715) (lf 8855446048566051340318) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 14966439950) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 792714902304587796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 129757942218856) (lf 11208302727)) (node (lf 1044931881915941000) (lf 7379562399781945344016) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15503843527) (lf 8855301941074556616748) (lf 15503843527) (lf 15503843527)) (node (lf 128108608430249) (lf 8559928836122088685576) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 107212585238552) (lf 882796790993616934) (lf 1171471)) (node (lf 61026049777679) (lf 837753097467314200) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092016033906830) (lf 7379562420672666271798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 639588116927201292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704425477) (lf 864791194952532022) (lf 8781713125362212110384) (lf 5704425477)) (node (lf 958501) (lf 6862963501421172195358) (lf 958501) (lf 958501)) (node (lf 974871) (lf 1008916274136842312) (lf 974871) (lf 974871)) (node (lf 16846250171) (lf 9529950222) (lf 16846250171) (lf 16846250171))) (node (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 35738356244527) (lf 1008898681950552104) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345441489) (lf 14966833214) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178801) (lf 11006345252) (lf 3178801) (lf 3178801)))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 8560054952304818077732) (lf 84122371432583)) (node (lf 33538393350187) (lf 79172890886160) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035269) (lf 8265096202707324796972) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 134149546344456) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 1008895937332641822) (lf 1153019372550635562) (lf 7600770206283894702214)) (node (lf 62125695672337) (lf 7084387477402337886232) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395921) (lf 954863184614424630) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363505) (lf 129751768203276) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546515) (lf 1008908582051905594) (lf 882809985133166652) (lf 10671546515)) (node (lf 855784546461073558) (lf 86869472034846) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 1080980466318344268) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 792711603769704462) (lf 17248821441) (lf 17248821441))) (node (node (lf 1026915284114751620) (lf 684626316250775568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309023) (lf 8265006128515753967656) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 1044951123033391140) (lf 1892547) (lf 1892547)) (node (lf 3408201) (lf 96768432144426) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 90117) (lf 3440973) (lf 114360618450986) (lf 90117)) (node (lf 88859811084653856798556166) (lf 7084261372214724771856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911309471) (lf 8265042157312772997160) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 1004396186532397094) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3408255) (lf 792723698397610020) (lf 110512261111943)) (node (lf 59926403964965) (lf 8265096187314162008080) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 837769590141796398) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 7010501413119470108680) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 107212987891742) (lf 1062942977796046890) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 8855274908481676066840) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192721) (lf 864793388137316410) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347153) (lf 6493992581253686394892) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253401) (lf 107214866939962) (lf 1098982770468175932) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8855256897381701435422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 8855392031758801862734) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 855761998687207438) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3424599) (lf 104465550524466) (lf 1335443)) (node (lf 26940786663433) (lf 6715389541134645952528) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441922736) (lf 927836086473179180) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906676901) (lf 129757338239036) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 954852740864573456) (lf 1044925280483246116) (lf 1138699)) (node (lf 97318390292621) (lf 8264852997332330070040) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 102262634922030) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177901) (lf 7674638242969750470664) (lf 16175177901) (lf 16175177901))) (node (node (lf 79724190736521) (lf 94568939356204) (lf 9003074050948594499626) (lf 79724190736521)) (node (lf 1080969475564863656) (lf 1008889885857775640) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8855446076609906933904) (lf 954865383637680186) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16846315699) (lf 1153014972490792972) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302683) (lf 105561169879104) (lf 140753461166140) (lf 1302683)) (node (lf 8120705065) (lf 8855337962174994251806) (lf 8120705065) (lf 8120705065)) (node (lf 1007699) (lf 14966423564) (lf 1007699) (lf 1007699)) (node (lf 3522833) (lf 134150351650836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3228003) (lf 17181425726) (lf 11074117765)) (node (lf 97318121824393) (lf 79172890640400) (lf 97318121824393) (lf 97318121824393)) (node (lf 954873085387358340) (lf 837764093791649836) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 5460866824533992112136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 864780748853870616) (lf 8781695104366632828964) (lf 9887652990688889487364)) (node (lf 61026184060971) (lf 6715389545532692463640) (lf 61026184060971) (lf 61026184060971)) (node (lf 12322920481182758551566) (lf 113257751363630) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 131957436268750) (lf 8707745983091911983112) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1204243) (lf 105564055535662) (lf 7674728336952530599984) (lf 1204243)) (node (lf 958515) (lf 6862945487022662680606) (lf 958515) (lf 958515)) (node (lf 134704470204565) (lf 8265069192104676802624) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 7674728317161321299980) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1288063580369010710) (lf 13087211596) (lf 8781713142954398154832) (lf 1288063580369010710)) (node (lf 855786745484361882) (lf 7084324435803647606824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 140751649488910) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 1153019371074240532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 17181818990) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 8855301925681393827856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 8265042159511796252716) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 91268592222216) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43433863553039) (lf 819744752982736926) (lf 1153052357631524902) (lf 43433863553039)) (node (lf 26941189365777) (lf 954846689523777560) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523155985) (lf 8855301946572114755638) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510795824) (lf 7674512144379207122956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117108257235077) (lf 1008913531129298998) (lf 936846584397135922) (lf 117108257235077)) (node (lf 7852040213) (lf 7822194193255813709854) (lf 7852040213) (lf 7852040213)) (node (lf 2023641) (lf 927851482454802504) (lf 2023641) (lf 2023641)) (node (lf 17181917428) (lf 129751902421006) (lf 17181917428) (lf 17181917428))) (node (node (lf 1400995) (lf 6346364587667236257808) (lf 1400995) (lf 1400995)) (node (lf 35738356146207) (lf 8264961092519480180776) (lf 35738356146207) (lf 35738356146207)) (node (lf 1153045214564909264) (lf 15571083368) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277117) (lf 130852890460196) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 17181261866) (lf 1106053)) (node (lf 127004935774343) (lf 8855148803294062952464) (lf 127004935774343) (lf 127004935774343)) (node (lf 105565935550622) (lf 1008898681950797864) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258181) (lf 116010288382000) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325701) (lf 3539327) (lf 9002803831672416895012) (lf 92919001325701)) (node (lf 33538393350181) (lf 1008885489422041104) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262138234951729288) (lf 927841584031383598) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 1153011673687425032) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854089) (lf 878307491728326696) (lf 8707718980185845383210) (lf 26939175854089)) (node (lf 91882494649641645491159056) (lf 7600923333064909127704) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912858284177) (lf 864793391090106426) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419314353) (lf 8560027917512914272268) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330573011789929414664) (lf 900827140743299136) (lf 1071964470836232252) (lf 10330573011789929414664)) (node (lf 991287) (lf 7822257243650597011486) (lf 991287) (lf 991287)) (node (lf 5973286937) (lf 1080977168320561230) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 1062927584633257998) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3391835) (lf 17181327410) (lf 872488965)) (node (lf 3288670245) (lf 774698305845559312) (lf 3288670245) (lf 3288670245)) (node (lf 1630403) (lf 94566053429292) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 140751649882174) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 1080971122617221136) (lf 140748494700580) (lf 9597722763)) (node (lf 130303739125901) (lf 756688303369289752) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 954868679756480558) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 855758700152324104) (lf 7584211047) (lf 7584211047))) (node (node (lf 114908697059465) (lf 954857689941966892) (lf 7674647272159237783600) (lf 114908697059465)) (node (lf 8855301943827363070096) (lf 8265069170114444247064) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1728707) (lf 900825483691229248) (lf 1728707) (lf 1728707)) (node (lf 8121131093) (lf 9002803818478277361676) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579283) (lf 1008916280780783688) (lf 8707908142365311565886) (lf 10671579283)) (node (lf 34638710399027) (lf 1080950779504328734) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765696388744587329562) (lf 1004399483322499084) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3359007) (lf 738671706776043540) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 130855037943876) (lf 13221798021)) (node (lf 128104447385737) (lf 8264961079325340647440) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 8855274919476792344620) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 7010393326728413020168) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887797121270329483268) (lf 89620398833688) (lf 1153051257985663012) (lf 9887797121270329483268)) (node (lf 34637770743847) (lf 774702703892070424) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 1080987063388209198) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 8707908112678497615880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 116559171977262) (lf 8560226095687728234544) (lf 12013707411)) (node (lf 3422855189) (lf 7600815249972386922526) (lf 3422855189) (lf 3422855189)) (node (lf 1098995421161226388) (lf 8855392024062220468288) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007731) (lf 1153049057351761932) (lf 1007731) (lf 1007731))) (node (node (lf 105014032031887) (lf 1008922875703066708) (lf 1153055658985029712) (lf 105014032031887)) (node (lf 1126002723126591642) (lf 819747494782418984) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826975) (lf 14161362986) (lf 1826975) (lf 1826975)) (node (lf 3162411) (lf 1098959680723976212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 8560036937906308562980) (lf 22541666230281)) (node (lf 837764100167843978) (lf 8265042144118633463824) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135164195684672269221896) (lf 1008900880974053420) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110232232) (lf 9127297032) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 113809185431691) (lf 864780749256523806) (lf 8560081977201117233194) (lf 113809185431691)) (node (lf 62126769446959) (lf 6863008534118911098904) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 954863182198439990) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363565) (lf 96766418878476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 864793393975787578) (lf 140749434224690) (lf 2080579607)) (node (lf 34638307680295) (lf 819741997224280094) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827015) (lf 8855446071655795523656) (lf 1827015) (lf 1827015)) (node (lf 210014909153390) (lf 738668408241160206) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 88255274378863047984037892) (lf 7084234350616960499728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 837761894768394280) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 2097363) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 96768163708966) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 107763951239216) (lf 1597573)) (node (lf 1035920284480454790) (lf 7084306408210998558736) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356260913) (lf 8855392010868080934952) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564549) (lf 1062965522348212272) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261177481) (lf 756694357259911184) (lf 7674647265562168016932) (lf 110512261177481)) (node (lf 59927477755949) (lf 711652307095502872) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302231115) (lf 100063611633710) (lf 5302231115) (lf 5302231115)) (node (lf 13429734148749316948012) (lf 7231889363602151653384) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 44531361882121) (lf 819749701120606252) (lf 8707746001783609655338) (lf 44531361882121)) (node (lf 106114751766673) (lf 864774699392434200) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353737) (lf 954865381221695546) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014896) (lf 747674507984289804) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118757524684948) (lf 954868685058244672) (lf 1071971067906097212) (lf 118757524684948)) (node (lf 8120623145) (lf 7379562407478526738462) (lf 8120623145) (lf 8120623145)) (node (lf 14564368537) (lf 1080987063925211232) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 1153049057485979662) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 15570108476) (lf 2483134469)) (node (lf 7046766629) (lf 8855211853688846254096) (lf 7046766629) (lf 7046766629)) (node (lf 55531042086981) (lf 819749695282135084) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 140753059438696) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403045515) (lf 107212048367632) (lf 9002866882067200196644) (lf 10403045515)) (node (lf 130303739076749) (lf 7379454317788934766616) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 954873077803057198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960527) (lf 1062924286098374664) (lf 7449960527) (lf 7449960527))) (node (node (lf 114910844559501) (lf 1080958479508570156) (lf 882802288551755824) (lf 114910844559501)) (node (lf 837769598262853778) (lf 8855392002071987912728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 8855337980866691924032) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 882782497342455820) (lf 2023543) (lf 2023543))) (node (node (lf 10403094669) (lf 109959216431171) (lf 1153035866970128452) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 8265096195010743402526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728715) (lf 1044957718492545036) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 9002749779680795328532) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 130855843250256) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 7600896307069098344464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893181639) (lf 7600923344060025405484) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 78074452492296) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11611021453) (lf 1008913529116033048) (lf 8560081975002093977638) (lf 11611021453)) (node (lf 61027123585067) (lf 8855211858086892765208) (lf 61027123585067) (lf 61027123585067)) (node (lf 8191291231262545068174) (lf 8264979114614571089974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913457) (lf 1153052355618258952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 131954482479150) (lf 8707908134668730171440) (lf 1220629)) (node (lf 499733) (lf 756691606870229022) (lf 499733) (lf 499733)) (node (lf 680007) (lf 1080969471739166784) (lf 680007) (lf 680007)) (node (lf 2056427) (lf 91268994875406) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552459918) (lf 1080987066810892384) (lf 1153052362329145452) (lf 999903581552459918)) (node (lf 4362575917) (lf 92364077383720) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802136) (lf 1728572) (lf 193520556802136) (lf 193520556802136)) (node (lf 3326251) (lf 93469494558756) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 765702100633337892) (lf 79791760533807327459983364)) (node (lf 1053944578863022218) (lf 954842291477512208) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147973) (lf 8265069181109560524844) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 127552476479496) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 927848736225869854) (lf 801734196187250730) (lf 113810124955787)) (node (lf 62125695672361) (lf 8264961083723387158552) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418185) (lf 8855364996966898057270) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 107761535320076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671562903) (lf 107214866579514) (lf 1153025970157371442) (lf 10671562903)) (node (lf 135801968418983) (lf 86866519244830) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630359) (lf 1008919572671742028) (lf 1630359) (lf 1630359)) (node (lf 1720442135784570942) (lf 747675607495917582) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1026915284316102818) (lf 7822104113566684741648) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4228341791) (lf 864783492532666408) (lf 4228341791) (lf 4228341791)) (node (lf 1876131) (lf 116009483075620) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 129753513033766) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 130853695766576) (lf 1597575)) (node (lf 2751782949) (lf 8264898028930557345808) (lf 2751782949) (lf 2751782949)) (node (lf 141300197744817) (lf 819749693805674540) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 140752455090226) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 878304191582781456) (lf 1153019372147982372) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 7379409281792660979736) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 927843783054671918) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 8781415865796572561416) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82209907429028706310520840) (lf 864785697394393132) (lf 1153035865225297962) (lf 82209907429028706310520840)) (node (lf 132504104607913) (lf 8855337958876459368472) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670280) (lf 7822347331036307374138) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986913395) (lf 765688906493804556) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 1080969474624847936) (lf 140753058463804) (lf 1269787)) (node (lf 991297) (lf 8265006123018195828766) (lf 991297) (lf 991297)) (node (lf 761931) (lf 1044957718224109576) (lf 761931) (lf 761931)) (node (lf 3293453) (lf 97866467393556) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 2097212) (lf 10000343173)) (node (lf 7046766601) (lf 864770297587679248) (lf 7046766601) (lf 7046766601)) (node (lf 97926681115943859833552900) (lf 8855256905078282829868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 1099009165123027054) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 89620398587928) (lf 8560226089090658467876) (lf 13624500363)) (node (lf 1062944631225090188) (lf 8264898033328603856920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 116553870311470) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 8560145008904202862600) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674638247921714299016) (lf 100066497314862) (lf 1071953475719888944) (lf 7674638247921714299016)) (node (lf 8929061901273685835922) (lf 1080947481506611224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974708232082422267924) (lf 1008911876090331200) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974951) (lf 1071933684510588940) (lf 974951) (lf 974951))) (node (node (lf 10335977612) (lf 116561319460940) (lf 8707908152260916215888) (lf 10335977612)) (node (lf 105015911211163) (lf 1008893186003435550) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 1004396184921784334) (lf 1663131) (lf 1663131)) (node (lf 3227941) (lf 801722101559345172) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 130857453863016) (lf 13355786375)) (node (lf 1400875) (lf 864770298393133072) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 864785694508711980) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 1152999579059339272) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43431850270731) (lf 878294296917508126) (lf 936839987327369254) (lf 43431850270731)) (node (lf 91277957943850287122169870) (lf 864774695634190360) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 864791189114060854) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 7674485122781442850828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876947) (lf 878307492667850806) (lf 9003074054247129382960) (lf 10268876947)) (node (lf 958485) (lf 7084324430306089467934) (lf 958485) (lf 958485)) (node (lf 12618104419557378146326) (lf 1080973869248512072) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 17249034485) (lf 104463134605326) (lf 17249034485) (lf 17249034485))) (node (node (lf 319523) (lf 131952335061104) (lf 319523) (lf 319523)) (node (lf 35738356244511) (lf 1080956277062221864) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564909264) (lf 14161576004) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211569) (lf 104464611000356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 8707628904894762926116) (lf 92918464454791)) (node (lf 26941055131661) (lf 7822347307946563190800) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 8855392013067104190508) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 17180983304) (lf 15906726091) (lf 15906726091))) (node (node (lf 927820697673220230) (lf 1008893184392585246) (lf 855777391849996330) (lf 927820697673220230)) (node (lf 35737416572945) (lf 837753098675372056) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843418129) (lf 8855446061760190873654) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191877809) (lf 130851279847436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 936853181466918972) (lf 12282159251)) (node (lf 1107989974220161190) (lf 6863008537417445982238) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 116556286296140) (lf 6510288981) (lf 6510288981)) (node (lf 141303419248833) (lf 7674638246268285353998) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1368103) (lf 6346391609265000529936) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 8855301938875533361192) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1044957720103157796) (lf 1892515) (lf 1892515)) (node (lf 3424585) (lf 97867943788586) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 127554758180906) (lf 90119)) (node (lf 88859811120682653817520134) (lf 711647911062257680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 864796144299327646) (lf 8855337967672552390696) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990819) (lf 1004399485335765034) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3441023) (lf 7674638258362913259556) (lf 84122371432581)) (node (lf 33538124898317) (lf 8855391997673941401616) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769540) (lf 864791188308672558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250155) (lf 7231862342004387381256) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 92369915854888) (lf 1071950177185005610) (lf 9346855575561)) (node (lf 91882494649641645491191848) (lf 837753101628162072) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 101553901283135817486237712) (lf 7822284280641524072506) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347121) (lf 6567779557548658819084) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13745439023113) (lf 900825483422728227) (lf 140750239547452) (lf 13745439023113)) (node (lf 532535) (lf 819742001653530654) (lf 532535) (lf 532535)) (node (lf 8120967257) (lf 954876378753957966) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 882783596854083598) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3473751) (lf 114361155321906) (lf 1597587)) (node (lf 57727649128487) (lf 6862963493724590800912) (lf 57727649128487) (lf 57727649128487)) (node (lf 17181450416) (lf 954857684640055340) (lf 17181450416) (lf 17181450416)) (node (lf 16443547845) (lf 17181597756) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 954870333050617872) (lf 1062939679261163556) (lf 1006739467)) (node (lf 130304007577771) (lf 8855148807692109463576) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710733) (lf 900825483422728238) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676909) (lf 8560081958509419560968) (lf 15906676909) (lf 15906676909))) (node (node (lf 97316511015053) (lf 107213927055404) (lf 1153051258388316202) (lf 97316511015053)) (node (lf 1080961228892078224) (lf 1080947480969445400) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080987069898621072) (lf 8855446063959214129210) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9224480056519836713138) (lf 792710504258076684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 107215269593152) (lf 140753863868476) (lf 1269907)) (node (lf 8120705049) (lf 900806794946347038) (lf 8120705049) (lf 8120705049)) (node (lf 1007691) (lf 950349690724188172) (lf 1007691) (lf 1007691)) (node (lf 3375385) (lf 17181081620) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 114362363281476) (lf 13221601413)) (node (lf 128104984289447) (lf 7084369458605781860368) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026930679425286276) (lf 7600896322462261133356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 864774695835664408) (lf 1153049058962374692) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 6862963498122637312024) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758518798) (lf 1008922871206674478) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 131957436235982) (lf 8781532959386884407304) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3422724115) (lf 107215269134382) (lf 8560172052492199690288) (lf 3422724115)) (node (lf 4094058533) (lf 7084306415907579953182) (lf 4094058533) (lf 4094058533)) (node (lf 1098997070630109380) (lf 8855365002464456196160) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131113) (lf 8560226075896518934540) (lf 8121131113) (lf 8121131113))) (node (node (lf 1288063580369010702) (lf 954876383787122766) (lf 9003074071839315427408) (lf 1288063580369010702)) (node (lf 1126004372998078634) (lf 7822194198753371848744) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820749) (lf 140752454795278) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 855765297222090772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 17181868148) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 864770301345923088) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 8855337969871575646252) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 93467615510536) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 43433863667727) (lf 878301993499017246) (lf 792726996932493354) (lf 43433863667727)) (node (lf 62125695688749) (lf 1008889885857529880) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412361) (lf 864791192066850870) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488242360368) (lf 90169349013516) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14295408773) (lf 1080963977066709046) (lf 1062947375842558002) (lf 14295408773)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 8265096218100487585864) (lf 1777815) (lf 1777815)) (node (lf 17181917420) (lf 130851414065166) (lf 17181917420) (lf 17181917420))) (node (node (lf 1466531) (lf 684626311284719632) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 819747499211669544) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 15839518828) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 97868346441776) (lf 1138821)) (node (lf 127005875298439) (lf 711647914015047696) (lf 127005875298439) (lf 127005875298439)) (node (lf 105015844192414) (lf 1080956277062467624) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047258149) (lf 122607358148656) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370117) (lf 734170311808974864) (lf 1153018272636338212) (lf 110511187370117)) (node (lf 26941055082509) (lf 1080943083460100112) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 954863182198259758) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 747672308961034248) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898505) (lf 1008913530189774888) (lf 1153025969620500522) (lf 44531361898505)) (node (lf 106114751766697) (lf 7822284261949826400280) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353743) (lf 8265042167208377647162) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 8707601870102859120652) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119307280490633) (lf 105564055633984) (lf 140750642249788) (lf 119307280490633)) (node (lf 4362526745) (lf 8264979101420431556638) (lf 4362526745) (lf 4362526745)) (node (lf 8120901657) (lf 8855446078252865290324) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 1071934784022216718) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 12751192124) (lf 1409359877)) (node (lf 26940786647049) (lf 7600833256674315042832) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 6863008545114027376684) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1071972723750453328) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 79172890550288) (lf 7674701308757696561188) (lf 10403029131)) (node (lf 97318390243469) (lf 6715371531134182948888) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 1008911876090232878) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 882780298319200264) (lf 7584211023) (lf 7584211023))) (node (node (lf 114910844559503) (lf 954870334929666092) (lf 8781451916583824146480) (lf 114910844559503)) (node (lf 3959873587) (lf 8855364980474223640600) (lf 3959873587) (lf 3959873587)) (node (lf 1990867) (lf 7600959383852160712768) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 1153018271025725452) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579275) (lf 1080973874818842696) (lf 9003056047545201262654) (lf 10671579275)) (node (lf 34638710399019) (lf 86869472280606) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827019) (lf 116007872462860) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 7010501419716539875348) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 17181474884) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 8855256889685120040976) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302198343) (lf 837764096744439852) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 7231754255613330292744) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731940491) (lf 107212584878104) (lf 1153055656032239652) (lf 9731940491)) (node (lf 25841409253391) (lf 7600833261072361553944) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 123153356161070) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946257) (lf 8781695088973470040072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403111059) (lf 116561319460910) (lf 8707800048277673082928) (lf 10403111059)) (node (lf 7852154917) (lf 7822176178857304195102) (lf 7852154917) (lf 7852154917)) (node (lf 729159) (lf 954868682172563520) (lf 729159) (lf 729159)) (node (lf 1007723) (lf 1153051256375050252) (lf 1007723) (lf 1007723))) (node (node (lf 105014031999119) (lf 1008922877850550356) (lf 8781713156148537688168) (lf 105014031999119)) (node (lf 4362575931) (lf 837761893560336424) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 14966669354) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 140747420958740) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 8707610890496253411364) (lf 40133852274697)) (node (lf 1053944578930204834) (lf 8855337954478412857360) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877768) (lf 1080958476085723180) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992018976014504) (lf 104462731952136) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 87420906365063) (lf 878307491057238046) (lf 8707655929791062081578) (lf 87420906365063)) (node (lf 62125695688721) (lf 7084369463003828371480) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412305) (lf 1008906378532192310) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107217) (lf 97865930522636) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691192343) (lf 878307492936286266) (lf 7674701316454277955634) (lf 3691192343)) (node (lf 105015642841255) (lf 837756396002197534) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 1008916275747618888) (lf 2023647) (lf 2023647)) (node (lf 210014909153342) (lf 7010501416418004992014) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 95119098552453) (lf 7379382255796850196496) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341815) (lf 7822257249148155150376) (lf 4228341815) (lf 4228341815)) (node (lf 1925349) (lf 2097375) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 11140562982) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 114361021104176) (lf 1138823)) (node (lf 1035927981061849222) (lf 7379454313390888255504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592305) (lf 954855488033030184) (lf 4362592305) (lf 4362592305)) (node (lf 6778560549) (lf 1071979318672736304) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 774708755769425936) (lf 8707664933691781955620) (lf 110512261243017)) (node (lf 59926672416781) (lf 6715326495137909162008) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181279307) (lf 864793387331960878) (lf 7181279307) (lf 7181279307)) (node (lf 13429720636300764741676) (lf 7674611221371986198536) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44533509398541) (lf 878301994438541356) (lf 1153029268155433002) (lf 44533509398541)) (node (lf 132504104607917) (lf 900803493458673688) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085524113) (lf 1008908577555447866) (lf 123709085524113) (lf 123709085524113)) (node (lf 8892402629997261095088) (lf 1153012773467504652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972861642219094152) (lf 954870336271843392) (lf 140751447654460) (lf 972861642219094152)) (node (lf 8120623129) (lf 864777994974527518) (lf 8120623129) (lf 8120623129)) (node (lf 15101272265) (lf 1004392885984198664) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 1153051256509267982) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 15838576700) (lf 4630618117)) (node (lf 57727112224777) (lf 774698308798349328) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 7600878308063751618604) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 1071986467847127148) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 878288798956634136) (lf 7674728330355460833316) (lf 11476787339)) (node (lf 792728653582860428) (lf 756688305382555672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114897932) (lf 1008916274136809518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 1071931485487333384) (lf 7449731119) (lf 7449731119))) (node (node (lf 114910844559497) (lf 1080971124496269356) (lf 936845484885508144) (lf 114910844559497)) (node (lf 1089973376620322978) (lf 954846691940007960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632900) (lf 900825486644019264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991351) (lf 936825693676208140) (lf 991351) (lf 991351))) (node (node (lf 10335977612) (lf 109964249989192) (lf 8707908145663846449220) (lf 10335977612)) (node (lf 94905178124558541550600218) (lf 8855392005370522796062) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056403) (lf 1062972117002059788) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 1153011674492731412) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 134154378182736) (lf 9597689991)) (node (lf 1044928033423917192) (lf 7822257235954015617040) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503794375) (lf 7822284272944942678060) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 6493893499862860808200) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11610988677) (lf 1080971123154092056) (lf 1153018272770555942) (lf 11610988677)) (node (lf 61026049810447) (lf 774702706844860440) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 8855274924974350483510) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856716849) (lf 78074720927756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704425491) (lf 10939727918) (lf 8781695110963702595632) (lf 5704425491)) (node (lf 958525) (lf 774706000413687838) (lf 958525) (lf 958525)) (node (lf 974919) (lf 927851479636213832) (lf 974919) (lf 974919)) (node (lf 2056379) (lf 93468018163726) (lf 2056379) (lf 2056379))) (node (node (lf 999903581552427150) (lf 1080987068958376032) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1423172670715281452) (lf 927833887449923624) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 193520556802128) (lf 1826876) (lf 193520556802128) (lf 193520556802128)) (node (lf 3391789) (lf 96768029491236) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 7231889378995314442276) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 1008885487811264528) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 8855364991469339918380) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 129751499767816) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955783) (lf 954870333990141982) (lf 8707664936990316838954) (lf 113810124955783)) (node (lf 35737416605713) (lf 8855256894083166552088) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388905489) (lf 927841586850152502) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192074417) (lf 114358605185036) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893319) (lf 927848738104918074) (lf 1153035865762168882) (lf 10268893319)) (node (lf 105015642742935) (lf 954849988058660894) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 1080977167783411788) (lf 2023575) (lf 2023575)) (node (lf 17248952545) (lf 8781397854696597929998) (lf 17248952545) (lf 17248952545))) (node (node (lf 8412490009117514285188) (lf 8264825971336519286800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638307647519) (lf 7600923341861002149928) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925351) (lf 122606552842276) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 130853024677926) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 134152230699056) (lf 1204363)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953567408) (lf 837764092583591980) (lf 12953567408) (lf 12953567408)) (node (lf 15638241445) (lf 116012436029500) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 864780748316999696) (lf 855774093315112996) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 711652309108768792) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772246155) (lf 954865381221548078) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 1153014972222357512) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389090457605750796) (lf 878307491996762156) (lf 8707908131370195288106) (lf 10035389090457605750796)) (node (lf 132503030800529) (lf 900803496411463704) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008921229322158224) (lf 8265069188806141919290) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577896691) (lf 7674611223571009454092) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959676955) (lf 1080971125838446656) (lf 1071986461069115452) (lf 3959676955)) (node (lf 335897) (lf 8855301933377975222302) (lf 335897) (lf 335897)) (node (lf 1007709) (lf 140751649439752) (lf 1007709) (lf 1007709)) (node (lf 3293455) (lf 9932603412) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 114361960628286) (lf 11074084997)) (node (lf 97318121824421) (lf 900799095143514128) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377215173) (lf 819749698234925100) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 140753461166163) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 107212584632344) (lf 8707800041680603316260) (lf 7453250302387237781643)) (node (lf 1062946280693858444) (lf 8855193843688383250456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028197556295) (lf 123151745384494) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080995317913796814) (lf 8707718961494147710984) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 936845489248256140) (lf 107214597963822) (lf 1098975073886765104) (lf 936845489248256140)) (node (lf 499763) (lf 6346436652957855711262) (lf 499763) (lf 499763)) (node (lf 102762974726246480931749908) (lf 1080969471202000960) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 1098955282677465100) (lf 974903) (lf 974903))) (node (node (lf 1212556) (lf 123156241842252) (lf 8781695128555888640080) (lf 1212556)) (node (lf 138001528610987) (lf 1080950780041494558) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 1004399483456716814) (lf 2056347) (lf 2056347)) (node (lf 3260709) (lf 7010564470111323176980) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 17181769832) (lf 10134610055)) (node (lf 32438747504683) (lf 7600923328666862616592) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503777927) (lf 900814488574951468) (lf 15503777927) (lf 15503777927)) (node (lf 132506789388457) (lf 81372987424776) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43431850270727) (lf 774708756708950046) (lf 1044926379994873894) (lf 43431850270727)) (node (lf 91277957943850287122137102) (lf 900803493190025240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523156041) (lf 7600923349557583544374) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454063665) (lf 1152999579327774732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408787) (lf 107214598144054) (lf 1153051258790969392) (lf 14295408787)) (node (lf 4093943829) (lf 7379472335485979164702) (lf 4093943829) (lf 4093943829)) (node (lf 1777875) (lf 109959216463944) (lf 1777875) (lf 1777875)) (node (lf 17249034477) (lf 107761669537806) (lf 17249034477) (lf 17249034477))) (node (node (lf 352291) (lf 131954482544752) (lf 352291) (lf 352291)) (node (lf 4362592315) (lf 92367030173736) (lf 4362592315) (lf 4362592315)) (node (lf 123709958062288) (lf 14161674320) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244337) (lf 114360215797796) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 8781415881189735350308) (lf 110510650499207)) (node (lf 59926672416811) (lf 8265069165716397735952) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595131529) (lf 954857687056285740) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 6272631650169745866760) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394321764490) (lf 1008913529518686238) (lf 882798990016872490) (lf 927828394321764490)) (node (lf 62126769446953) (lf 7600896311467144855576) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 1008906380142968886) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 134149814779916) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546503) (lf 1080966176089964602) (lf 1044939574134423612) (lf 10671546503)) (node (lf 1107989974220161174) (lf 7379517371482252951582) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385289) (lf 1080987063388209228) (lf 5973385289) (lf 5973385289)) (node (lf 141303352131776) (lf 1153018271159943182) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 30239724216359) (lf 711647909048991760) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405495) (lf 864783495485456424) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990891) (lf 1062965521542905892) (lf 1990891) (lf 1990891)) (node (lf 3457353) (lf 11408998442) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548871) (lf 3490125) (lf 129753781469226) (lf 548871)) (node (lf 100616656707719) (lf 7822131135164449013776) (lf 100616656707719) (lf 100616656707719)) (node (lf 105565935583414) (lf 927833887450169384) (lf 105565935583414) (lf 105565935583414)) (node (lf 8929278100447367282850) (lf 1004417077522071594) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 3473791) (lf 8560081973902582349860) (lf 92918464454789)) (node (lf 59927477723179) (lf 954842293893496848) (lf 59927477723179) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 900819985864507438) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 8560027915313891016712) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854093) (lf 107213658374184) (lf 1098971775351881770) (lf 26939175854093)) (node (lf 91882494582086001678942224) (lf 7379562404179991855128) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085573321) (lf 8265006138411358617658) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 738667308729532428) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 900825489529700416) (lf 936856480001851452) (lf 1677910037)) (node (lf 450601) (lf 7084387480700872769566) (lf 450601) (lf 450601)) (node (lf 6510288921) (lf 8855446074954330406990) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 936826793187835918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 129754318340146) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 7084324422609508073488) (lf 7046766631) (lf 7046766631)) (node (lf 565315) (lf 1008900880973807660) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 17181696060) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 1008895936393117712) (lf 1071946878650122276) (lf 2885787659)) (node (lf 95119232770189) (lf 711652312061558808) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 105558217064494) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152620) (lf 8707655911099364409352) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114908697059469) (lf 927836092177694764) (lf 1153052357899960362) (lf 114908697059469)) (node (lf 1080969475564863632) (lf 83570937397272) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 696403) (lf 1008908579166224442) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 109964249628744) (lf 8560172060188781084734) (lf 1269899)) (node (lf 8120508441) (lf 954849988058906654) (lf 8120508441) (lf 8120508441)) (node (lf 614427) (lf 1004392886252634124) (lf 614427) (lf 614427)) (node (lf 3408153) (lf 6493992585651732906004) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 127556503011396) (lf 11074183301)) (node (lf 97318121808009) (lf 819734302119346192) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 7822257251347178405932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 6493884492663606050824) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797121270329483274) (lf 878307490654584856) (lf 8781713118765142343716) (lf 9887797121270329483274)) (node (lf 61026184060967) (lf 7084324427007554584600) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920480632667160590) (lf 1080980466318344238) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 131407344877774) (lf 1153029265873731592) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10134659219) (lf 109964249595950) (lf 8707746005082144538672) (lf 10134659219)) (node (lf 4094058517) (lf 7379454321087469649950) (lf 4094058517) (lf 4094058517)) (node (lf 972894631594852500) (lf 927847084408291392) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872496543863466164312) (lf 8707800028486463782924) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1288063580368977934) (lf 1008919579315667022) (lf 9003083079038570184784) (lf 1288063580368977934)) (node (lf 1126004372998078618) (lf 8264916056523206393896) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 14161313828) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 936830091722719252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 6494001601647080685604) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 900799095412162576) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874249) (lf 900814491527741484) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 96766150443016) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81605370723237347941498886) (lf 837759151492251678) (lf 7231916403891613597738) (lf 81605370723237347941498886)) (node (lf 62125695688745) (lf 1080947480969199640) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434569) (lf 8855337975369133785142) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 91268860657676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 954846693886673028) (lf 1080971125167358006) (lf 1071954575231516722) (lf 954846693886673028)) (node (lf 3691405351) (lf 8855211861385427648542) (lf 3691405351) (lf 3691405351)) (node (lf 1728711) (lf 8855392028460266979400) (lf 1728711) (lf 1728711)) (node (lf 16779215084) (lf 134149948997646) (lf 16779215084) (lf 16779215084))) (node (node (lf 1351717) (lf 6715299469142098378768) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 7084387486198430908456) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 15973736558) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 17181212708) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 11811651632) (lf 1204357)) (node (lf 819747502366670982) (lf 756683905322778640) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1581121) (lf 8855364989270316662824) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 950363986791481392) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001391241) (lf 878285499884830736) (lf 801730897652367396) (lf 92919001391241)) (node (lf 59926672416805) (lf 6198817661073102192664) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 1008906378532012078) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429734148749317144620) (lf 6494019600652427411464) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44533509398543) (lf 94568939110444) (lf 7674728333653995716650) (lf 44533509398543)) (node (lf 97318390276241) (lf 8265006119719660945432) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573265) (lf 8855337977568157040698) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419117745) (lf 9002749775282748817420) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84122707067016) (lf 107215269232704) (lf 1044949469739221052) (lf 84122707067016)) (node (lf 8120705079) (lf 8855274911780210950174) (lf 8120705079) (lf 8120705079)) (node (lf 15101272277) (lf 1008922872817385556) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 140747018305550) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 13153894460) (lf 2483101701)) (node (lf 57727649128485) (lf 7822194185559232315408) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1071979320820219984) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 89619862323216) (lf 8560145024297365651492) (lf 11476770955)) (node (lf 130304007577765) (lf 6862945483724127797272) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 1080969471201902638) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 936823494652952584) (lf 7584210991) (lf 7584210991))) (node (node (lf 97316510998665) (lf 1008900885470511148) (lf 9002812845468741419056) (lf 97316510998665)) (node (lf 102816619585683) (lf 927825094175735832) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728659) (lf 7822320312737077985344) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 801717703512834060) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550660251) (lf 109959216431139) (lf 1153052359242137662) (lf 12550660251)) (node (lf 33539064487979) (lf 8265069173412979130398) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056415) (lf 122604942229516) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 7674584206371291693076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 127557308317776) (lf 1006706695)) (node (lf 792726454291169416) (lf 819734305072136208) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6912860231) (lf 7379562415175108132908) (lf 6912860231) (lf 6912860231)) (node (lf 108807751488355205487820840) (lf 7674476113383164837896) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11610988683) (lf 927848735823216664) (lf 765703200144965670) (lf 11610988683)) (node (lf 61026049810471) (lf 7822194189957278826520) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717199) (lf 131949449314350) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946225) (lf 1153049057083326472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013756563) (lf 123156241842222) (lf 8781587024572645507120) (lf 12013756563)) (node (lf 7852154901) (lf 8264898036627138740254) (lf 7852154901) (lf 7852154901)) (node (lf 974937) (lf 8855446067257749012544) (lf 974937) (lf 974937)) (node (lf 1007675) (lf 1153052355886694412) (lf 1007675) (lf 1007675))) (node (node (lf 999886538786652302) (lf 1080980469741125716) (lf 1153051262549065832) (lf 999886538786652302)) (node (lf 35738222026797) (lf 864783491727212584) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401323098192) (lf 14161412144) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244331) (lf 1153035863748902932) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 6494019616045590200356) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 900799098364952592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485861384) (lf 94566053675052) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227))) (node (node (lf 113809185431687) (lf 900827138461597726) (lf 9002803834970951778346) (lf 113809185431687)) (node (lf 35737416605737) (lf 7379517368183718068248) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434513) (lf 1080963973643862070) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107185) (lf 9395732492) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691241495) (lf 900827140340645946) (lf 8707718984583891894322) (lf 3691241495)) (node (lf 105015642841239) (lf 864777994169073694) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 1080973869785677896) (lf 1826967) (lf 1826967)) (node (lf 210014909087806) (lf 8560027918612425900046) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 125905692598437) (lf 684626313297985552) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576082975) (lf 8264979106917989695528) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 950356289404665892) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 114360350015526) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 127555160834096) (lf 1204359)) (node (lf 1384489) (lf 756683907336044560) (lf 1384489) (lf 1384489)) (node (lf 4362575921) (lf 1008898683561574440) (lf 4362575921) (lf 4362575921)) (node (lf 15906709733) (lf 140751649767472) (lf 15906709733) (lf 15906709733))) (node (node (lf 6198790635083801870468) (lf 107212047761424) (lf 8781451909986754379812) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 6862900447727854010392) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996939) (lf 900822184887795758) (lf 5167996939) (lf 5167996939)) (node (lf 13429734148748914294828) (lf 8560054936911655288840) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 44533509398537) (lf 837764099630121004) (lf 8560226092389193351210) (lf 44533509398537)) (node (lf 132503030833297) (lf 7822320290746845429784) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178546321) (lf 1080966172667117626) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818463007429755056) (lf 6494019602851450667020) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118757524684936) (lf 1008911880586788928) (lf 1062977062656868412) (lf 118757524684936)) (node (lf 532521) (lf 7600923336363444011038) (lf 532521) (lf 532521)) (node (lf 15101272217) (lf 116007604027400) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 90169885884436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 15972810812) (lf 4630814725)) (node (lf 3288670217) (lf 819734300642885648) (lf 3288670217) (lf 3288670217)) (node (lf 97926681079912863791333380) (lf 7822239236948668891180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 140753327775852) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 8560172045895129923620) (lf 13624270987)) (node (lf 1062946280693907620) (lf 7600815246673852039192) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 1080973869248479278) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 140746615652360) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 792713258540826760) (lf 94568939716652) (lf 1044931877553012784) (lf 792713258540826760)) (node (lf 1089971177395601554) (lf 8855446045267516456984) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762089264516544363790356) (lf 927847081589702720) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 1044912086343712780) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261716) (lf 113262784528460) (lf 1153049061109858372) (lf 1261716)) (node (lf 94905178124557991190806554) (lf 954849990474891294) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728667) (lf 140751649472524) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 6567833605142233874452) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 17181573200) (lf 10134560903)) (node (lf 1044931881915957384) (lf 837748703581650960) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13490512007) (lf 8265006130714777223212) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404841) (lf 639585917903945736) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 774698310208405636) (lf 89620399194136) (lf 855775192826740774) (lf 774698310208405636)) (node (lf 34637770711055) (lf 819738698689396760) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 837769594302578742) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 6493893502061884063756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704458261) (lf 13087211566) (lf 1153049059767681072) (lf 5704458261)) (node (lf 303125) (lf 6715389548831227346974) (lf 303125) (lf 303125)) (node (lf 581655) (lf 954873077803089992) (lf 581655) (lf 581655)) (node (lf 16846315707) (lf 96766553096206) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140077751713934) (lf 123156242038880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 954855485616799784) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 14161526846) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457327) (lf 97867541135396) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 7674611236765148987428) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 1080943082922934288) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013061) (lf 927836089292013612) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 130851011411976) (lf 16040960235) (lf 16040960235))) (node (node (lf 711647915559436422) (lf 1008893184392323102) (lf 8781451913285289263146) (lf 711647915559436422)) (node (lf 62126769446957) (lf 819738703118647320) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 8855392018564662329398) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 127552744914956) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282175639) (lf 954870335869190202) (lf 1153055656971763762) (lf 12282175639)) (node (lf 135802505322663) (lf 1008893184392413214) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002143725928598) (lf 1008922871206674508) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248952513) (lf 765690006005432334) (lf 17248952513) (lf 17248952513))) (node (node (lf 1026913085091496068) (lf 8855121781696298680336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4228309039) (lf 7822284270745919422504) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1004417077119418404) (lf 1990887) (lf 1990887)) (node (lf 3375433) (lf 17181229094) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 17181311024) (lf 1335435)) (node (lf 57727112241189) (lf 756683910288834576) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441922736) (lf 900814488306303020) (lf 140750441922736) (lf 140750441922736)) (node (lf 16443613413) (lf 122609505796156) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399558) (lf 878307490117713936) (lf 882795691481989156) (lf 7379454317793767399558)) (node (lf 90673421238059478307602444) (lf 7600770210677578252312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053955576127045770) (lf 1008908577555300398) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177957) (lf 792708305234821128) (lf 16175177957) (lf 16175177957))) (node (node (lf 10035389090457605750792) (lf 900814494413422636) (lf 1153049059365027882) (lf 10035389090457605750792)) (node (lf 132504104607889) (lf 927825091357147160) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360086160) (lf 8265096210403906191418) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16443662515) (lf 8560054939110678544396) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959644179) (lf 105561169854499) (lf 1099008059235991612) (lf 3959644179)) (node (lf 991273) (lf 864777997927317534) (lf 991273) (lf 991273)) (node (lf 761883) (lf 140752454746120) (lf 761883) (lf 761883)) (node (lf 3375377) (lf 114359142055956) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 129755123646526) (lf 13221568645)) (node (lf 92919941079177) (lf 79169937850384) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 7084387488397454164012) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 140753462091886) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 878304192119652376) (lf 1153035864822644772) (lf 1155085)) (node (lf 26941189349415) (lf 756688308335345688) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758551622) (lf 8053686318) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 131957436268774) (lf 1153025967338799112) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 936845489248256136) (lf 102265520603182) (lf 140749300006960) (lf 936845489248256136)) (node (lf 417829) (lf 756691601904173086) (lf 417829) (lf 417829)) (node (lf 134704738771141) (lf 105561169952832) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 140746884087820) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 123158389325900) (lf 9003056057440805912656) (lf 1302559)) (node (lf 102816351084699) (lf 6715389554328785485864) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021966727823514) (lf 1004417075643023374) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3309861) (lf 7674647256766074994708) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 130857722298476) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 7822284257551779889168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 7600959372857044434988) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 7674512142180183867400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 25840603766799) (lf 878296495940796446) (lf 1071947978161750054) (lf 25840603766799)) (node (lf 1450033) (lf 83567984361496) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 7822284278442500816950) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 81373255860236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268876933) (lf 927848737836482614) (lf 1153052358302613552) (lf 10268876933)) (node (lf 7852236837) (lf 774706002426953758) (lf 7852236837) (lf 7852236837)) (node (lf 1827033) (lf 8265069196502723313736) (lf 1827033) (lf 1827033)) (node (lf 16846332141) (lf 114358739402766) (lf 16846332141) (lf 16846332141))) (node (node (lf 1351843) (lf 5829855753602429288464) (lf 1351843) (lf 1351843)) (node (lf 35738356211759) (lf 6863008542915004121128) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589668568) (lf 14966980688) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391803) (lf 127554355527716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325703) (lf 3359103) (lf 9002776810074652622884) (lf 92919001325703)) (node (lf 33538124898341) (lf 8855364976076177129488) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668971721) (lf 1008900882584829996) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846282987) (lf 6493992579054663139336) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394321764486) (lf 1080971123556745246) (lf 936842186350624810) (lf 927828394321764486)) (node (lf 62125695639569) (lf 7822257240352062128152) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750363153) (lf 1080963974181027894) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057856721) (lf 17181016076) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282224791) (lf 1080971125435793466) (lf 1062953972912341052) (lf 12282224791)) (node (lf 1107986125593821334) (lf 819741998700740638) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901717) (lf 123153356161100) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 7010564466812788293646) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 6715326490739862650896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405471) (lf 900812289551695912) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925315) (lf 1062972118612672548) (lf 1925315) (lf 1925315)) (node (lf 3375437) (lf 104465013653546) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p34359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cfe1fe841ca67b068c97b45cf8b0613f42e753078a524c1a99dc06d1ce14ce68ed8026a66f00ec03c921325c24cd606681b8a66704940dc53318ea21d8a997c51109ad4cb6036818aa65710c482248398b9620e2963c5cb08024b1c02a81d4a58f172c20092f7258e06ac01353038b0613fc2e8483987fe47aa3d5c7e70fd2220441d87ab10724c0c0e15329a5c605ac993c83d03861ed63f687b4a64b40e41ac8fd8a64704ac0cb53218b7a1d8a98fc35f21354c7641a87a990e61ea298dc7550ec54c663f387e9110220ec3d5883903864c5e2cf85d2a5934b2443f531585d2407a97cc19d0ba220c4440816b07de4be297dd2fb0f554c4e26686c0a62303c4269530f8a521522986c41720214c2e2948544a61320ec41c530782c21522982c14b066502860b592d2813f027c00580a0a60715442e9530180da11aa97fc6af0edd4bf60cb80ab00aa4b8297dc88110614be63d581c2a5ef172c200817f03a14bd62e9883111021eac43f92ce81db05f407652f3835a03a40e752f190624bbe440887ea5db054c0db52eb906247a2974c161036d4b9e39e83f90ed94b96201817f23d54b8e2c385d2a5c3057c0ad8026a5bf171c2ef52dd88a612320abc5810a4e17040ab52dba41e14e2969c3db033a070a0abc15725a54b66237881990324b5e43e87f8903721cc40d52d58a4e15ec969c53925a3483c8f447a7903221f43d352cfa40a070a966c17703254b2e41d87b290eb20e441d8874a59322043f352478b8e491a963c1ad03a107ae01b81eaa58b16442a347c380ea1f0c43c878a8c83190431f8576a5871a0c35f414f8bfa18040a78338a58318042fa805904254afe30b8664a57b185c35352bb8cfa02bc1558270a57302e42df52b78cfa09b242cc1e510b14ad633b82baa56719d416a80a904c5217631c824525091f8e42e87e2a56318cc35f52af81520b3413152ad83ca0db410852ab816a09ba954c427095610ea953c7cb0f6d4a960f2871f066d1fce41787f2a54749fc3db52a18bde1a9a94fc45509194a7615180af04d54a6e1518270a5271b2c949483f8d9620fa94cc457004d032605380c8a52f07942fa85fd042a005c19d529583ca005400e82150bee0cea949c6710d1d4a462c88576a43b012490e484b90d6212a947c7cf0f063f22946c5fd0d7d1dfe3bf800890ab1a142df47d990d62152185c7d9061547660ef91d8907f19c4316883e83ef077c0fb483f8d1e17a44288879107d07de30e81f6a517188c944c1df03ed11262148448a50f18cc3335283a506214a942c05f04251e5e3cb928390f61f6a940c62703e7077c0f9524f83be493a925c1df249521660a592568f0f1e1c42c527f90f21f0a93ec1df009618a40fb47c78c6619923c0c7c30f02214434747838f061f1a93dc67304c149e633c92778cf616fa93ac7230ecd0c1618287d98f8621e43ec5273885a16fa106c607004e083430380270e8206041c052718fb20c1a0fcc1df0c4e1c7c0fc800f066d49be3e287cd90f61f32932c23d03be49bc0fa85eb0bda4992937c00b001a084c2fa826ea4db19f4137526b83be07e2934c429009618a4222526783be18740f947cb90f21f2a932c213002a09ba931c5650701498690981baa4bf1a54064925d90ae1e6e417879aa4b716442a4525990d61fc292bc71f067107c60ef81f0a4ab077c025862903e9494e42a87bb90d61eea928c687017609c2927c6270e3e0ce400781f890871e0c42185e8a49b1a0c137524b86660cd400785ef03f1491e2c785dc9f93077402982cd040503fe44087aa81fb03f400a80fe94d329a49238fc909e6137453f4a69a4963f2453684e114d1492e9258d5b09c63582925c4fb09de3552924c1e5034a06a419c52478a0213d42748d74a48b13cc32391ba9f9329c453b84e714cd3ec67e48fb106c2428a7e4c35f06c63f22921c0510c5e080a920cbc90c96319a91fc1e52426009c0a581b4a47b34d41cc8b1ca477095c127861d0cc548e62af855d034e48de05d85bea46b02d433e8272a4672b040ab8c2496a72d4c5a38ba50c922e8a3fec8670ff948c62e385950a2a1772076c0ed244d2d4e9188b530c8e2d42918c64b0c9a2ef2336c7090cd719b42f5866aa45f1c3c194522d86020ba4573522b85da0b8c62c52298b8e14a42c78576a44f068c0e752018b924802912c6830d81488e342826ea4430f2c90fc7590eae181a247c1ad004d122624785610911487621485430c4a112290dc1df0c5207e290ac0df242919fe340867f0b7d486624c85bf0cfe136290bc5990329485654980e3153d484e0d281a7004d48462cc8196a41f20cc906c87d103102f60d680bca417124c257520989361362903c1df03c20952408c889097e1e263c48810a40b15643b652038b8e141c900c45309ad47fe22985c70a0e134a8fec7550ecd47ee73183671cd11b1634182728d871b142fa86c2a3f306743a781c523ef1db48fac7b3107622221e2c26b04de06660d486850d0e16fa0c7c1990aca063a1e1c3c50b7a0f0a8f9c62d0cea1ada8f8c6190cc547be06986a6a3db1a743528606a3d706bc0e851e98af617042e951e7834607428f2d1e507320e2467251e596260e1457b51e382de070a8f0c50323bf161c2eb51dd8b8613e42c385cea3b702b405885bea3b3011c0fc51d782960cda8eac1d903d5) (ReplayFast.packedGroup 6 0x1e2443453e781a206f29f2d22727c705e401353e18aca489a563cac70742316a9efc14b20494f767ee835120614f6e2a3930f27b3189422253d78eea17829eac74f07d62f1a9e9c49309814f4630691d4a79f06a40db53cd8ba220cc90692f8a79705e40a853c98d161da22f4c0090bd14f1e30d844488df191c23753c58096486a9c9c0ff26fb20c42eb53498eaa0f1a997c493097d4be63958538a5ab012422252c78d5e0fdc3b852b78d5a12fa957c61b08814aa62298484a53700ec01f8546a527060493dc05b0aed05ee0bd8026a48705fc96343c583c60f12915c599272548660ce937ca3f3161c97c4bc98b824b52440c585269121f62e4921890f7010c90d487987e647e2177c2ef179121ce2e4932e83d718540f548718c124a4a435c1e3256d219e0f1929a90bf076c957485b8c1e4aa2429c2e92455213e11492429077077493d41ff83b607fa101c1db040508060ed820084c70774131425f83ba097a132c1dd04c909860ee8260886f109c21b4439884e10e221dc427087514ee293853a8a73149c29c45358a4e14d229ec5270a7916ae41d85aa904f20ec413478f90d61e3a415c87b10551fbe43d87ee8f7321ec3dc484590f6214a402c86710091e8643387a0904721cc411484190e621c2412c87d1049200643e88008fab21f43ea4829910220a23f2c7e510bd20be3f2884e8feb1f943fa479d905e1e723c8c82f0f211dfe43c877e905b21e442d45e9908a17a2415c8410bd116ae41685aa905320a42d54825905616aa2adc8250ab5208e411855a904f209c2ad48219042156a9e1c73515531d3c0ce8aa8a78318bc102c1db04094efe1dc826d0bfa09ac00e8338a77b068c9ddc17303a14e162cc9384a60b079498252c58a524b129a1c5c726854ace0ee92b2a557078c955528583c24a12076c5cb01d9489e2e59226a46b078c91a525783ca495a9dcc63d2449488e0f19222a413172490446c583c61b12220c4290881111e21484468e4b14b439241518a5e05420fac1df03e908560f0821484d7078c13545e18b8e17822eec5c70bb9084e0f0821284230784108420f83c2083a2a5c5290a95151e2948546893f10b424f44438852110a222c4290889134e2e484d28bc7171c2f1427383c609ca136c1e304d909c60f1827084df078c13744d58b921352268c5c909a1135e2e484d689b3172426c433983ca0ce219dc1e506750cde0f2833686670794199433583ca0cd28ebc1e523ad07562e581d4839f172c0e751eb8b9647aa0e8c5cb03a1074e2e581d28f67100c3d952bb83c64aea42ec1e110b949460f19250a4cb0a8493253b781a203349d953b582ea48429d9c02725c205c40c853b18b8e14643ba85e0a75f00fc04b41d78b96075a8f3c5cb23cd4eb6356876ea7570e741bd53a98b9603b40668123004e05e491353a783824e962d384c0a74717dc33245458a521cbc2a253a181a205940da539f836e06e40b2815d273b0334013539b8b92114c2bb52f38b964bca9ccc40302fe0df29cbc2ff0dc91fc634887d98fb21fc2403c83b100d4b5e226920b08d64b5c400481982ee0652234c81908d14e5624484870c3218dc33253938a2e02440c8857309194e460b581c2a71f13f4372538d8fce10629c5c7530ea2181a9c4c5bd0ecd1fee43987faa70f1a7c34c8606a70b05cc0488190a707137463545df8b8e1dd42ef487f910221fc3b653818e9e0fb439e876ca5eb4bd49bfc5510a9e2f1a9a2c5c726894df62c2874f07e64bd2988c5cb08a6142c988537b8d161d929bcc0bf09654dde40487f68a6f149c29b53758b96165c2ef53738c9219346325371889a11b29b7c8090f3d4db60708c528f0b13dc6284009801220bc3c2524d83c649329b5c3f923c54da611d8e8aa5b715cc0c847ed8cd641723d1c7ed0f4520264408808a4db18cc35e4bc985fa0bec5194bc18e6a2f025e2c1e324d92f0e3ba85da97831abc372877125de2182432c86710c9151621e8544977f0f945aa4b3d910e1f5e43387d695530fcc5e347b38b9605fc0d781d6884716a43b6437b86f62f045e18bbf267a2cf45e285c726861de42cb8aa902d6108c1f9904288472f0c5df933d167a06745e483d703861ecc39a874f107622243b6437b97862efc5e283fd035206dc0dc80410b8e4d0c3bc87550aba108c2f091db0266035a1bcc3790aea0dea5e2cbc3177e4cf459e92db178206745e48bc5155205ac39a83f30e9e2f1e8fb81c2978b2f0c5df933d167a4b6c5e0819d178e2f242c283f30e9e4bd42e08bc526cf05849b352db97924b6c1d08aa8a5b706a40db92db178d4d9e0bb859303254d9632386e4a5cb172c9724bc397920e6c5e15363899a03f29b0c4930d5a20443b852c9a59210629afc7350e9e1db29aec09124214d6e2e3877b26894d66906886ea6af021403c8026a6ab1ddc18f842481d3172c0d181cf01da03a409592e10321496e294925a8fbf21f43ef53538a4e10c429a53518072035a97ec1a30b9605cc2cb922703724bf40db52db82a62f242c292e9178a149c2e091e90e564b6a5dfcbc907162efa9a7c44d103f220440f855aa5cf16a497345498a5205842c985488bb7171c28985950bb51fae3f687eaa69b221c407c867101d4d2e05580d6a6931cdc3a783ed0eda4d1e97885d2a68b14642f053438ef2177a9a0c3fb25fd)) (q (ReplayFast.packedGroup 6 0x4e9e03693a6a9ab16742e954d38ee24bc42e846378afe1634598447f8b8a14e223ac47f08ea15da31ac6370c6a15daa68c5c10a71533e59a85871b1d4c7ea6587650ed21d443138730a34b171425993ef0a7145de13f828b21e143368669177263e45aa8bbc349069a42aa866d0cd22ee4692a5bd4b72979533627b949ca9771a8c06b549da93a1742a5bd4b7069252eaa65c623056649aaa5ed039297a40a2a64c167008206e2a63c4310a6d53161869222a9871c7c8eb54c1801a09baa5fc7550eca52d41e554bd868a3f92a5dc35f1fad52dea5b9020a97314342f054b7869a3f62a5ac2ab178952ce3aa83caa963167c2ce8bc6a2ef0d148bb54af84ce181aa56c59525bd1f6e232904c8f9b1f343ed54ab9daa394c0888f56a953114c284848ca94f140c2ea54a5812a05dc90854a3887e0594962547da8fa1212a50c773293f1aa4389549d90fe20c2a4dd21915894bee97d9474a9334bbc9af5497801a02629e4c727279112b62be84aca92b1abc3b8549385da1abc3725491816a009a20fc3fd083d523e176811ea91b0fec612548b87f62b02a44c3fb1835521ea0984c4a90b1d3c1f8876ca90701a40fd8256a90302bc137547fa87247a2a3ec03f089151ee18d841ea8f320f43d1811ea8ef314c616542987f650a2a3ac5c10ba151ce8fa8770a8e30bb4a37c0df023d50d62189186a5ff0fc497f43f587ea50a606f81c698b716fc1e48c598d0e02ec1374c5587de0712629c19d07e61d3c97a4c51808649aa32fc6590cbe181a627c0e1286a130a61fc0e1023130be0ce942896b707d40058212958f1fd43e0486f8c421112225cac710de0584225491d835a03cc0e7491b8c8e162439a8493089a1ab425f880d101e518444385a30ed5112e563844b10de165c2a3930f0c4a4b7c29485c70eb606f48ed804501ae48c4222486f958e112c2cb92df18aa112c3ba8c590896316c56385970e6a15fc62885c51236054c3958539241a21bc3a3839f0c8e0e2c1bd8c4f185e0254a2f491b8896316c56385970e6a15fc2ee8c51123624749e78c3f0e56314c5ad817301d2068ca37922698a71d3c2e28527089606741f9876d110648344128535092610c46298507189d4f560b793d4a8df06440da8039269551b6070882aa8d7171490593ef0a694d6629a93590e8d50364068885281951863fd882308da05a4a3054698e7a208c442543da87a0702a33c3d723d521de3da887688972b1c225859302c2063c94d93db08962b1c2c98161031e4a6c48d891d0102484c9745465a612174a9edc1610b264f6aa31c571091951860348196a8bf05dc0cb545d88a61342a2dc5a50965516698485d4a8af124c41454558ac615d40c85453808a110aa28c5750325513e07081c4a7e3113499753e98b8215ec278843127d1478e077802698af4fc429c444b8896313c62b8c550b8215ec62884f1086217448f18832a89b484c0db544b8e561d1aa24c08f031d4bce0b992f301da4b82a23c069031d5116262810b0dc94f361988724944f198428b831d0912096402487858c521122225c78518ae31542e0857b158e112c04680910102289c62d944502a61cac29c920d10664f32a22cc5b123624749098ac7036a4f3c06b80ab287630fc2e0921916b550ee0b99226a79b314427c85d0a457413c7f7821f1fb9112e62a85c10af650ec330844b02a64f3491554438aea065a915cac72876198462a844b18a216642468c5b08a6314c26f943288972b1c2cc8191245605cc5138b5b08963142a20c80f106d50fe0b98196a87750ec1bd53cd89b64f3462d543d8aae1302a1dc39f18b54db626f932e889713e42bd85c10ba220c4404844b1066200407f8ac70b324db42848c530926038426085570382066c0ce8c3f0eaa06ec05f920b096610bc345848b0e121d929b6c4f90af617042e888311012112c4198ac70b32121c21791e3a81e316a225c45326da112a3c2cc59158e166462b8c550b8215ec3c28a270a06316c2e89433106203fc9e78c3f03262b1c0bb8173185e2d6c1f5819d23c550e69738830a86f05d49d954358b4e07023c2cc59158e1664048878518b650cc0c88177071630baa19c57b02a64fb2074c17301d150c6048818ea85f19dc353542d901e221c3b852d98862171496c8536a857038443c542987e64e42a13d1db0082035aa12c0450889508e39191d6a84305b439e882711121daaa00d401110d507e25f934d0ed54e9e0b580e103161ea49d3541d81ea489aa0dc883241a14e2a0cc5950bb9505e10487410c85505601f8098a82306a43aa9410a7ab06749ea5413901e1ec2a08c7650ec616fc30f867b0d4d503e906872b0a69503625f940b8b4a1daa9b5d1db01ad4b9e07f92ef25ce4daaa04c58f0bc5501e303940589321ae426854038ce218243288691108b21144245401901e130a9ffc7350ed547de06f83fb23ee071a9fec03b01314fee05a924ca74f1ebc40693a6a7f31cd43b644cf8cfe133c24f53f788a6134a225c44b08a64fda415c44d0981193e327882b10914fde9e98c52a7eb00fc221417b830205ea9f9c0ff1062174a907d20f0a694fc690688330ba512b62188537095a4fbe402881ca7db17049e653e581da049c06680d127c94fae262934d0edd4fa629b920d10661742234c5c5086211a429b45ab8b5622223c4c4bf0dbe) (q (ReplayFast.packedGroup 6 0x366c1fd83f1170d57de2e09218abeb034c0dc55f380be083a6cdc3e51b3557c665480e1147537ee3388690990b0f9c1fc8c849b37172c1ee83e716d936566ca823b046237ea6cacd9b04663652af7c059042536ee02c820e858336ec16055c5ab8a379caf6c5c92bd557162e486c3181e379a5a5cb4b2b8957ae35786ad17a9303e2e48bdb0d6a303a5a5c5c90b96038c06f8b4aa7ab1cf49ea55e98c06009aaf3c7bf0f36030aaf2c5c118a5578e2e58c9507e62dbaaf0c0512ba1577e2f682729c13090c02c863d042537062e58408840b014410242c19c120b046e055d78b92172caeb55dd820603f2ae4c5c90b96040c08b95c8abb71b4c701c62d0ca136ee2e485cb05860b1c1648e031b76017c0558100abb3014c16c95d0abaf048c07e55d589be5272ae9cbcd07e62cfaae8c63104050c0e33a8302ab9f1a8c3be55cd8dee1b0aae5c0b50d89571e2ea85d70b36571aae4c0fd1b7d571e2a684c0a8eb15eca3a55c58b92172c59f80e117a9570e328882f0f911e5e02a80f886071e5c18155c18d921b0aadfc63d25094a9e9538262ab7b02d402f8100ab77165c96f55b986a60d5c8544e839d0608cc1188ebaa15f0fc41fd8b589d0742bc11d8e82a35b42bc1ac91acab6f00bc8ea55b58cfa0a9495555b38c2256c49298690aa4318b430695212b614c4e33b863d0dda4c4aad8c03323a956be23d92688f9b19d416183070f2f1f3413140c5860e1e5c06255ad81c213b49c981c4ab571ad43b755a9889a139426055a7937626e401350938b2e064a6b0cd611ab613946ba4fbfab4e3efc1ab9092ab4f0cfc1a08fae9aab13dc6aa55a589c2139c6ac4d5589d613f46aa4d6189be13c46b04fcf9f9e0d5c85f40bd81e602f261fc4e3187d05262c184e50ba102ce0a480b3004d568e2c185d6907f182441f52ff8e9e4bfa993c54d0aae4c9c2e855a182fe10040ea559f89d61ab4ace876b0a9e15542e89441097d56764438889101e4c2425f854d0ba150b635692b70e7a50b2042c593010a058c0c8559b82c2164c2a3930f0c4a4e840da80cd088a0244a1b8190ab333c94841829b2271565e1368273015e0af2acac03f0c36564e23e8444ab2319f431182a90d4d563e32486471805417e82f901b0db2416a556c39f07160e84556558d871233f2ac5c38b07422bcaac4c1610a8d561e4328836a6e70b2c49f52418c4218943b45071a0e244fc84682971e593cae84582971e5541c683890ab051a3cfa838c28b05223c42797cf2f2202428c13b91369e5f3cbc13c828b20f13cbe843827f21d53c661bd937324823202782cf051e5e43cc14b8f189e5f09fc1408f2e9e0b41c484782851e0955ceab990811e460a5c8845573aae60a1413f8f10aae755cc8555585ab0a42841408f34ab0b0a1413f8f08aadb5614ab68f1b05063c1aab6c2892ad9561679c90a50502440aac1d583050a0a5c83d55839e4209fc786558185124642abfc1250266134aabec6e9257d55ee4ec8647135555e631181f4a21b0ebc8865577aaee55e44d684f7134d55e627e84f1138155de4ea89ab09ce271aabac7a310794bee2bd92faaae73cfc1409108aae33ba413f8ee4aadf428479a828d226955b614d9072aad7010c0f8507fa0fe432413e908aaad3097480555678d0609b2ab2c24703e1558e1c583a115ad558631191d8aabf188c0f9555d8b1e4b7aa6bc73529ad556eaad84f90a062c92aadc9f709ee27baaacc5850ba5555e26195558b361742a54c6612951554e2e185d0aaa3170c27b85d0aa9f03d40798026aa9b042c7b4554b83c2077c1295549808e012c2a3554782de1cdc2c283f9296250e6a1c85d2aa8b1644a545543835206e2aa0c5a5097d54fe8f68764aa7b145c330848caa77190410a55398936009aa9bc67b093d54d62c8848caa67399c23290129feb0b147fa55318bea198aa97c041008a151aa96c16527cd204635a844d092620443b9552b834606e22adc4c1101e156aa11c3c928460f0a2f4d213273d123ea8681d503a605f4247444f889e17a2a94c1a7034a021c03d8026a997010ca655527815603eaa92d3c504a54ea6078813d027e03449d45523812604faa90c6512a3f20bc3e0551d8e9e5272806d00d201e0ebc7fc551b8aca15cc24555198c1a47549518202aa2f17f4398516387a2458aa77c09329dd545606981bca9e75454a79834b068e3f62a8acf9b20420d747eb531f80864c7aa89c5c118ad4e76068939c87d30fa457455118a2e05029e5c1ab2795543e0bc8838aa1b05e48f3550b8ca2542603a87911099541e2668520aa0b137ca81c493098554063518764a7c705f49f152b789e6124c22692b6a9ff143c2f054fd8b2a14542f154fb8c8e4172a7cc4312099521ea4381c8a9ef06940db54f5834606daa79cf9d068a3e5a7b3c10b1ecd4e9e22693a6a9e309aca765235856a48d415e54ef8cc2145c24454eda9da53c4a7790e5052e3c5aa78c277051a0a2c78d54ef84fe0a0479254eda9da420c781828520dd53b6a768f01052241caa76c27b04f23c1aa75c5f70e6153a602394e78c4e49aaa72c1b90b7a1d8c3b2861f0e62538e2fe86a696f7538ca7283fb07e22deaa72cb6b07e6320aa71c3f707da0fe45b654e18c8e2f02a6fc0d703715376006801d02cd18de2c28636a9b71a8c15b54d980921122a6bc73d15ed) (ReplayFast.packedGroup 6 0x11a28b3c67d22cd572608595c8981f57b46074c8587f63212af1d5f92bc535866aa8d60ab4b13acad247c78c321f1a963c73d258d56e61ad95b8a99f18dca6743f582de0fd2ad6c6252b5955f6319957c817b126c05e5565807a55920f5c0b504d507660ec81eaa53b078c94e485b806a216ab2fc1731071596e2c78546aca7165c9a145458b221512b20c74f07ba4fe2849c1772125589e35695410edd1f861d987e10fbe4b2c4419640aa73135c26a845b2a714a462949290ac23139422684beab3f16fc267c0b7099d55de0d781cea91f01b4a47530d892656a2962c74f2b3d47be18983028f5f1044986430381a60ae2160c2c1037a2444009802502ce0c0c19bc7792ab90c0e21482c1037a004c488802502ce06e40cd81532a560cdc9aa85ff0be20c0c35383132c7610743b083d72616589c2bc9653272205ac3d780ff0f6a1ea4418888b031601a40a084db0bae5842181c2c1037a004c488802502ce06e42de952b066e4d542ff80210ece150418183132ce50c0e00985ff004217c4138926b2cbe0c0c18c92c4860717c4009926b0bfe008413885f90cca0c0c8f792c5a9da0e8445c51ef885210b42ff842b0bf204d409686bf0916136428d4303802610b42ff842b004217e400d92c5013a04e435f84d102010b06160935523de2444b3e8303258b10a421585f90be21644b344303a6aa0b04b2d80d32cf20cdc2ff802104e247bcabb9676858317c400980d32cf249ac19b85ff004209c49aa91ef1222040c216842b0bf204c40998127084a59f4b2b840f085210b42ff852b085617e42f886bd0a361644962848b261606cc332875b0b7e085c6fa82c1060559f60098603004a17c40b387312cf758e43b356798ef217840998424acb710b42ff842b0bf2596ab3bc5f90bfe1af48019053206241441439666acc325ec9ea8962ac4f23c447f890311fa23a445a85c309ee1634b2e561192f6275497f8950866f4d540d495430eaa034c8f78765066e17fc010841b04de0f2219bc1a90bfe180c0128021267e0cdcb0849118852180c2f8958926aa2444aa1875523de5982488d3550852562430185f10e6217fc2f889112c72589c3b350c9a1920d548cf8359214959d62b1837ea19343241a8919eacb317e42f886692c8e1992488c5f10026244413a926b0c060094ad3c339296d4bee07884d89223180c0128339002617fc2fc85f12b4e4bec93589110eee1afc49a86af212d4beead385ff004209cc0a984292b12004c2f8831301a60ad4944808f083a050409b83d709b603643bc92fb2cb225dc9f68982a5f70f5c3bc952b0372596497d96750ab221e2ad3d63b0c06009419c80130be249ac86652fb87ae066cb2c96752b4e4bec4e8567591ea4fb4481567384e60ae2b38c4932b3d59be2c7930aacdb10b42ff842b0bf2143cb2d566b885210ac2fc85f10b2a1454b34c485090e024c332566792521ab449a5653917e1d3cb2956658b9258bab31c4292b12180c2f881b90b7a59863988766a37b46ec8a586cf2379597e2f8801324d6180c012833913ba260c4e189390d1a0f448b2833f2149569e1eb8013004a008400d858527da25dc39a874f293a170cad353ed8b0a4fb2b2ec7352a39596e35f84d0acb327644e6897b0e6a15fc395874f0eda220c906847f137d595e35f84d8acab091c0fa565391b2234c46a88bf119a16142e184f70e6a0fcca4e51ef8bfe17c48f7565181a61a8c0dc964f8b7a1d92b26c6ad0d6a254ab25c9d90716258ab24c2e5178155eeabd89d4ac8f145cb155645885210ac2cc848aac87546c9085641833a58fe1f992ceac7b15640e1563b86261092b1cc5bd036d58de18d8424ac6b079cab682992b050eee1dd85beac67565c15b56318eaa1d92b17c42d0a56513e0d487550b7d26de1f9944e935326dc26f84f1135126de4db84e5134d56262c99588ac5b10b429581a30b7d58ae214842b01221664243543589ba50d2b14c2491c19589ea8a86a6a5f74bec0e15167854a1a9a84bd097067e0cf48535097a12e0d448b35625a4d60c34944562385ca43b2b10c95111fa10b42158021003622a407b80df09b23d9435889c6ac3f263c218899490cf02bc433561d81d6126c26952a98a124aa2ad6c543088d38167028c2301be28b2702c0e51c094ca62e485c70b962d9463980e5184d385697893809c0b03845104dcd8b0a56b26dcc59d0b524ca2181cdd11b7237346f380a9060536f6aa38c1a85830b047028e1505aa36f2b0dc00b002a035ab0cc0451c3f18842244e0794c234ec27a8d309bef37dc703827f1c3d585e2e485c70a415856005800d020137fe35a8c7696b718e411e861d16b536d635a8d469b5f09ac136800d2c15369e6ff8daf1b4e0a646da5613909e0f226f2cdd51bca0a646e4561184de0f2aa5ac1e503c60f2a427c0af2969076e0ed884ea97f0f2c05794beac1f078c13885ff004d58362e18c52aaf3010cabc560b8bda07d2b03d6071b915826057826aac0f374413b8dcc9c1b187402181f49beb37246f2828f1ba137c631c82109b5737c46d58daf0516369a6f8ce0d1be20a446fa4e0d851a0a5c70652a3a54607fa711c19d272137fe6ff829b052e388ab02c7910f7d580e2fa86a69bff37d414e8dfeac0318e4affc6fd257d573e3b195cf0ecd57f60708db8abf719cc13155f98b96)))) (q (q (ReplayFast.packedGroup 6 0x2c041fe971713ea1ddc9c287552e1251ec39787650a52059455d92890d462b4406081e91e223804b8d5713ae265c5eb8b972316015c5e3a783f327f2220c3ef819d0eee5944b8b8ad0ae470ff4b8a57218bd64a22b8fc62725115c761f983fb193d5c6e8ed94baae030e2cb804d25a4b63492b8cd10921e20a2c8405703a4b611142a55701ae025c0cb88c3a115455c0eb808b2d07422bcc3bb9711160206a41fe9702ae231cd49aa971113e95c5e1e883b504ba2b92b8ac31f08395c4e4fa87352e2321e406f8ae4ae1f1cd4b5e570d8b92114c948570b840e009ab80c38b2e015c1e2e185d2ae035c0459656f78b0a170cb7b5701ae0e0e8454a877726aa1cd42c285c313be5c0427c8a970e9e52741eb947b073e2a3ab83d3552e0e5c041d096eaae0306a41fe81bb0eee1d54b8056eb8b865bac90c89e8add7170c2c285d3106203fc27c873518a65baab84c3fd03521ddc9c287550eca0f1c34f83310e615c1e2e1970719f7279c27c85850ba620c407f873519f55c1e2e185850ba620c497787352daa0fecab1570587e25272931c56324c55c0e3aa81bb2e03584c3b256f987e64d7ab77c3fb14715baeb638ad8a70b1ddc98d4cfbad8e2b5a596cb2d2dde33ec4cd8d4f133a4e140a9816125e6352cb758a62a70b170c9de93852df25bca9c2c4f109f234cc9c28a6299f70e2c67d56ff89f2527267dd65f267a4ef41eb8cfb12ca259c66a85c30b0a1cd43a7949d09e213e46738a4d2dfb4bcc9c256f9a5ca5be468456ef965a5bbcb7656fb89be3512b7cc58507ae5972b7bc72b241d5bc60d196f123cd5bd60789226ade3074c055817caddf4cf457a4b2d965a353cb7796f32dee5bc439396f5165a353cb7796f32dee1cacb78c5850b8634cc0bb920f2de2352ab7bd6ef165a5bcc0bb96f902c25bdab7ccb2d1a961cacb778b2d1a9e5bcc0bb85850b86174c419920d08fe054cb7bc599073e065404a8bfaadeb15246a556f38716338ab78c5932d855bbe59696ed87422c42b75c4f927d95ba631094d8adcf1cd4b71520f89e210c490785d0980b28740368c049a4b49a42a54b2d9a4a2cb2b72c73525de5212a0dc3f30e6a1d3c395941b0ed95b8e278949cadc313e4aa956df834e06e2b4ec0cd0b324d74048857302ea50dcb4a969d03c2077c099824eadaf1d9c995d51704dd36362788a6c9a4b5b5c9b38d2517722ed42e1858523d220cc906872b0a6a0e7c2188b51294a2e8a692d36702ee5b649958d8d1a4a1cd41f9857f0e5606743a7876d1106483423f835306821f82995c5c32dbe054c0de818f03261664a29932b02621492b6fc5850ba620cc9068c5325f23482b6cd36703521d54aa183fd267e0f241e380af05460cc4427826f0ece17b4398532b8b86314c6908d0f09e24caab6bd6d707162e0ab6bd6d7071633eab6bc5c30b0a174c419920d0b0a551cb6b81a9279e4ba40a992f919ed2cb659696d8adbb115cb4a56db87a209741da55c580fa1232596c3a12b8a2cdc2e187350b0a174c41880ff25de2b9c1fd876d0ee216a435486b5038a2cb406c80df2402142c4fb55c5ab8a5b661d08aa4adaf4864aa38cd4adab36e43b656d38b864b8aae2d5c515e95b468eb92a50bde17f43538766ad97054c9e74af587420e2c57a55c5ab8a5b2ab67c3f32a395b2e1d096caab8b0ff49e781a90eaa550c1e483c700820cbc0b385292b895b3618c933eab8b02bc9e78041267e0a8c06b924d063204bc33581f1078a3654ae256cb966e2c0c2e19218ad931cac9a956c787f6037ca4e96c58b520712b61c16127b65b0694d8190ad7f06a4afa56bd82d62aa2a30c64728c15aee323864914295ae63589502ad6f002c00680f6ad6b165428392dcad670bbc17a837aad63124c07081c12d5f504c26042fd85fa0bdc1bd54c981fe4bbca64545b90c2218c97788010eda1674a2d56ad8e821164914567382ba059401354c987ce4d669fc85a9272121a607f92ef038a16a49fc480789f6030434684b50dce201c434517fa2de0e2c3238ce2a2df16242e284310e564d628b2c493089a59ca71ad4c9036d38c67098e310da638d2885c1a7019e06e287ad0f5221645bc1d7917ea1eb459488183ab21e945961d883ad22c95aae13885ed24d55aa6215852b0aed5a9e0d380af017659d40da85bf0a525372b52c68d0dc5552e2f985fb0cc6552a95fd2bf0c2e580aa1bc565286d5a8e22d851aa0ff41fcb51828f04ee448ab51d15b050643bab50c55d0ad2064aa28c56328a15a6e2f985fb29b25a6ab4fc5bd03695a76b228599012203449db85f30bf61124b4dc6652a355a66218864d236d5a5e0f281e106fd59d62de81b8acb305dcb3a8196a5b7158496d564581225964b225695891a121cb49c61b08915a4602a80390135272e0b089cb139a4b82b47c8a914620354909568da23645d41d7919494fb13ec27b84e114f95a2e2ef851f0bb95a2629385c510495a1e279864725b15a1639a96838d5a5a063b8967fa69a540a042d589260e02149ec48e582ee023c0cb48e391c62394013567d82ea02040c85677ab120584983872f088a01140de55178bda545ab39c7350e9e1ab4a0f56698b2a141c2ee55238a2e548aafcc50f0bba15842b284d30b76073aaf6c5c5298d05f60be8147004d2ace3248647156556ce14d95b2a5b315f496c44698afa) (ReplayFast.packedGroup 6 0x442c0ae86c91f9e59cc103924504ae020c3a283a12ea21494b9884f3229549160bd92450cbe1cfcbba5245a4d2198c98585f706725c2a23ec36f0e4e103c0df841f254211cc0b28545221611f43b387532e9111f60df841d081a0dbc393840f037e107c950847302ca151434e86a51632442c0ae841d0d9209cc15a8fcf2ce65cf4ba6970b040e4c2c127825108fa50927e7c6c90bf21afcb104b1991a25c3c4bc447388e659ea2a2c40f037e107c9508fcf0d1a1b24b81926b19f6151430e83a10a4a491458c570386de1c9c212840f037e107c9508fcf0d1a14a4b818dbf0eba4322b81c529037236aca7681a707894a868a0836f0e4e1094a96970302ba107420781bf083e1b2495095f501a6442c2de87670d4a1a7413982b525125d9420652a1aa5a0b0420e81bf2542077c0f8926b0bd201ec30e973ea54310740df840d06de1c9c212952d2e060574160841d081e06fc20f973d2a5a1b24950976b0bd224bc34690c8ae075c0cb3d436f866e0dbabb7c6472eb947de0b591f6ae8f163c98793d92cb55ca623d929b0889516e0d985be86eb5ca41e4436f86de06a41ba815d02ca1d5491f945b2e520f2c1e483fd08364a9498d5729ae72550aa2dd14106dd4ca697792c6a47f5da48a0d33f2b1521de077851a86df21dcac5840f037e107c1b7854185be5cf41868fcf2e3a0e8434689f515ca13ec06087350d5e0dc6a2d96a486df10941b7887706ea057420781bf083e15043b3875106720dc22a0c375083a103c0df841f10ee0dbc8a0910b07ae05740b2921d0a8221643ad923f03be5c7c1d088d313ea5cc4572802709f62f0432286472e8e5d4291fd10b02ba059429482bd056e5d240d981e30bfe1a1c013817b0b7e15b41bf82072e7945067e7868d22825dcc8ad514182ca14a4a74875b1b7e06e4b9494ec9b7f1b2406b96eb26d602ac2e496072652148453e8dbe86df0dbc212512f817609ca1b7c375081e06fc20f88772ede1a940ae81650ec25dc4a659141221606e42d8836f06e30e84b98912f067a44f21b7c6c906720dc41b785f70c0648fcbba97510cc6149432384f3237d5dd622b9290a2835c748a0977387425cc2bb8c3750ec2103c0df841f2ede1a940ae8165083a442cb9e86c9296e5d360f2833906da17dc301974caedf10940ae86c929c60ce40b28cfb2ecf1d84a5b54e38bde538aba9c28b2195486e33e827090ef562cb9e83752e3a103c0df841f2ece0b040b28319243657d48f780d322165d4c0cd81e3029e17a40bd807b040e0dfc0a0813704ae1ccc26d80d901de1914bb7858d02d621dc3a3576fad0a2caa90dc15d02ca5dbc3b387510ea659d419c826d019a5c2c985921b2ed641fc49785e8aedf0594a74976b2ede17a40f194ed125d5dbe066967307422342bb5c07b040e093abb3c15d02ca1b24bb597672b155db60ef81e305695dae212976986325cf2bb3c7612e7a5d961608319083a4a84069869d221609cc15a81df0bd201ec1038141026e095c07793c70a36164498552a1aeca06e40d392a12e164c2c310844524d6024c12c93c702814a860a792a124915d9606694cb2eca5c2c9858621088a1a9c0498601049e081c2f4576583ca0db42f4807b049d0dd69e78374896b0fec1fc8c8e896312c42cd84b4aec34bbc9fc575f98922fbc34681e905e64222ac9c3f307f2334a7e7cc492e1e2b421bac3752e7911ce0de847301aa0ac47e74375881e06fc20f83752ebe06dc0d381a50b7a16ec0de9761061a035420e83d70ece1cbc92b958b2b26077c1d088d313ea5cc457292132e1613ec5e082070a8e191412b808324d15d8e2b1856506fd564e18682b703c606f406a81b7034e0694ba485ff24265c2c103854704a2564c12757618d9206fc06b800b00860114a9794a30a961584292925701ee134c53e8fbea3e30964127863923e15d7e23981bd061a03547e7d703084911ce0de94cb2e4e06dc0d385bb0d92035c35380452a5e528c33b854b0ac21494268876114fa3f3a1bad73d036e06942de85b1037a0334a9695150632109420e82c12e061d9c397925724d6562cb858547088a024c12c824f08e60ddc1ba9290ae071d84b939702aebb0bb45e0575b8c9230029e3c479278d5d660a583c6aeaf037c176811caeab132c2df5753a3de442c139575187422c62ba7c67d04e5553673d954d203d5d36013824f04a2020c331574b862a1092ba4c273056d5c2e2b2856306fe5a5cb85574788ae020c245574581c21302ba1c055012d5d067d081891ce95cfe12b820708195cf61d0839f15755cee19a94f2ae730a8cb75572d89e65cb2b9bc6252e6b0114224487790ee0722b99c37106de15dab98c9f505da2b92b97c55f0b7d5cb627d8a6aae57495ca795729834e09aab92d72515e60e4c55d57278c3e18842a55725872a0e9c5f157238afe16246b2571badd60f2ab8bc49309be1ad4ace8770ae271ad40719502ae13115c246547ba42606e220fc41f2a8e51eab63c4df2aa551ee20f83652b15478e1e5884f2a8533ee311926a93c31914a41441f965a51ec2e183a1083e4d5467d441f965a51ec1d091e3073e16142e187350ba620c407f89e109f25b1c20f831b155527864f0841f8eee107ab80c0ef027d5bae05780d6a3c70e849aa96ea81d703ac8f149e1863e0c6c4f0547bae022cb41d08af32e26)) (q (ReplayFast.packedGroup 6 0x151412c824f23e2196490881750429151615394e886ff2acc20e40b183f609440af815b02a627b42078777165a4cfca529723016206e40d3837f00d201fc7d88d0c86ff529499f8177083a065c6b296592e1608242f88911115255ec331852509f6413a058c1fb04a2201ca52933f02be27b42078777165a0dfc2a2807f011e14947d8910b180a1d74a6580d71b7e02ac058856709a629f41aa8e1c8a8b1074a52933f02ee057c0ad8777032e3594b2c8545040e30140678fb18e56272a602c72b1a3d0dfe0fd8251100e27b4a529723083a4cfc1eb815f02b6054c2078777165a0dfc034808f18090dfe20e94a5267e05dc3bb81970ac235941bf96590a4a08242a287670b721d4c35f84d114fa471c8e286cf22a115162af855d0eba532c2a291db2e15359619c836d0bee48ea403c9ed294a5c8c20e933f02ee0f5c0af815b02a6103c3bb8b2d0e4e1d8492b88072cc606e40d3970b032e01a403f8d0d957a272a403c15b267e495c39394a52e46057c0a9840f165a0dfc4038069180b2af45418d65198a13ecbb74abd8b8a14e4b4388171a1a5b9465a4807a94a057c0ad91f12cb2552ca748627040e033caf4873086ff2444066970b11c909460fd840f0eee2cb40df93cf2c7206f40c781b72d4200e42d881a506fe1c9c3b394cb100e4dac158841d04a210340bb81930b32563c3358fb086ff07ec0db81a7034a16ec2d881bd031e00e4b509639279e27b42078777165a2af420d812f26d60c34158837f0ece12d4b309737180a1664b3e8027196f17cc3028730980b1494ac7866b2356469c25391a8957b07ec0db81a50b7606f4b1c93cf081e1ddc596825106fe2af2403c18f2a2a11f44034abd883a4f3c559c1bf08190dfe0c7803928a205dc0c996970ac2166440385252b1e19acb48809b09a6016453e837f24ae46fa128c5b1031e00e4b509449012a01fc9b58275156617cc2fd81e103be198c1284ab38a4a069c0d280272d1e17c42fc957b09f6198c82749edab12164c0b092e92cee4d9c21494a32cfa484c4b0c38b12c1208626c86f709a516ae05585aa895f16942574807922203349ab45ab80aa03da1b8c38106f21cfc19c436f812254420fdc36f03f620841d087792686165436485ab06e22acc3f643718ef2178426d93430b2a2adc370842105be0f5c40389ed15ba2b2435787350d1a03041b848078c8e2af460285c50862201c5e08ac0980b2f045714abd978227922d5c779268616545808ab90d9219ac55985e10a1e136c2ae85c70dc258ec21082df28220f5c5e085ab15c65a6456e4ab986321b8255bc30d08492abe323916e8f0b012c3c24a6d8886514c508c049037920862e386e1104229b49a187790aba16545808ab716662c6c2188a11061a2b4ca088ae7247e2abc5814ab78ef2178418a87070eca16f40db81b90082537406b4a6d863e48c418c8b3316362af4335877916025a62410c6e10b8e4d0c3bc855d0b2a2c0455b8ab9013e208453695a7180a39ea536ca8514da55fc50e48218bc21634a5c87070eca1d5439a83a710412ae63bc85e1063e0c4c09994e4956f2c0418d830d282248fc55b8d0f18ca55a465b4ab7a09a402c2188d21198e097463d4aaf84ba44522d5cab9155e2adc29385c50b552866a07880a94232af433596988b5706743a784930b564fe2410c16b2c4620845548e7b00da2fa2410c527142a28645088493089a06743a796891041588e0b58aa917d9569e0358e7aab1701b473d557f886201c47634b3180e23b3a595c09f1cf52c0692084408dc31de4212441f8bda17d433241fb86de07ec1d0841f160206a43aa86e12b16588a370c319279e0b94b92441f87420dbc59881fb081e06fc20f8637033a1d3c1f993f91106221c906968910ca2b942498b2b0922171446888d305be1abcad381532afe27d427d86e1292555fe0db81bd034a069c068957f2d4f116c013558b87fa562ab3dc7550352588e1e493cf2a860104b9c523fa53a5b7c1e242e58eaa06a41fe97591c6907ee1b7840f037e107c31b83a116620b940fd46e18dc61d14251853483f71cd44fa84fb0b8a2b94b9880df0d5e0fec5e087710c8a19243a28883110e2aec90687a10fae219429a82dd0dc607ec2558257094301a408d42e586de0e84598840f037e107c31b84a12d7e4f3c99f8ad102a62bcc572868d05ca4b1c3578883110e4834432847f0e8a1b82250c3a106de103c0df841f083a0f5c5988b01033a1d3c9fc8883110e4834b44886509262cac2e48b01166218dc57286af2b4e054ca8a81bd247e2b442a082e504ba5a94b0c84a121cd569e2e295a6ac43120c33555a788fe14dc3a284a309421b7aab3c1a506754a860498256a47f5a9c1354d1f98f2347c66286af0d1a0974172923ea48b1cd4a4a523fa2b2559c876514188fe3f3ebb088168a830974346962288e702ac07b436f866e0dba1bac14b06710dbe1b7872708e615040d493cf0eaa4c6c0b2841b247e0dd22a0c473081e06fc20f97690a812c663a0873f23d9151630195a688fb17cc30086a688e74504950841d06de1c9c20781bf083e11cc0b2815d0a8a2c6423e92450ece1d4419c973d081a1d4c88581651f9e59cc0bd81ef040e4e2c3a0837ea48b06fc20e840d08fa0dbc39394cb037216c420781bf083e4a8423981652516151434e86a51632) (q (ReplayFast.packedGroup 6 0x7ee05881fb09361e228bac0df01c22b8224dc39b093536fe39a942a94331dd4286940889370e8439a849b161603842718dbf161a45d42e2857f0862286491d4dbf8742126c58584e301c21cd46df9175960e2f0c58892372d0536fe2c7849b0206117cb45449b8742126c58685270b8a506c58391ff15f21d548ba86450e560e842bf87350e8e21b491b8dbea2eb114c283859522f6121431291750ecd47fe39a819d07e61d3c43c93f901b2220c8ff946d89222092a0dc3a109362c34a0d8b1123531cd4557449b8742126cb348b0689370e842c7852928362c4446188c70b8e117c2c4864707662be40d48755235216fc0b2849b093259cc22d838b15da05ec2bb96ad0e7e181c397966f0c421d9a1d9c735033a0fcc3a793f9110622143ef88410e8e0d541a183b2a8372f0c3ba850d160e502427a8b0d08622c048d9478987361e227d8c5c52d9136fe39a92ef10d23ec43b84789816207ec1d089eb24624ec45838b110c8e13cc3c48b0b1b7e143c7418b0c8f134ec45889231160e113424984f30c8e45943568af90f125afc346844aa81f165428385e2a76b13ec0709682a6f30adc15a868b26f14d668fa93f8a55f1a1c24f529989c6482a949c2e902393a0e2188e82a47f138c260523b89ea124ca36523787f62b6a901c555265d47c62159298a39713d409051c78eea54028e2c68b096146febae8caaa35b0fecb2451ab9a3e0f2a8d4c1bb0b1e54bcba34ab3a7162aca8bdc50708a61654a3e96b4a2eb188430b8484a2db037c3d0948ea15b033c0bd4fb181b21aa49014e83a08a4abc8274dbf8a1e491a6b2c2772155347e91b83c48f87076c02887c2957b2af40134303862e0c0a686c72f0d4a1d9a602c0ff25de4d625f7c72f0d3e1d9a5f1c4e101ca5ae20fdc0b103f52af60bd820700f603bc22d806695671d943b1872d23d927b64f683e307b6327a4f6cd0707de32b24e5c0432e3d25860bd977483f70e6c1d08b0e816307ecb2980b0921b17e430187432d51201e2f885f90cc51516216849b25c112d60d385b702ee5a5cb54929325c10dfe2fc842b0bfe10b4b2b40b183f602c425a837f02b615140d4931b0eaa550c95294be8a8b12d405881bf081a10821bfc0b106fe07ea25ac1fb016212d41bf96d926ce151232fc06f09ea193496c454582a60e7c40344b586fe1094b6c840f06360c64a528b2d0a4a5cb48ca8355067a472c42c917486ff10940de818f036e5a8401c812f0b6216f49b582b10ec909462f985fb0cc902c63bb81fb04a2056c058841b06fe12d40d487552a860f241e382a32da112d60fd89ed04a20dfc25a80b108361ddc9828be32b26197c4b08545010224322a2d2110a8a442c192496182be24449ae80912d3a05d4b4d947a8cbf103c596815f0cd625841898abd03e23a0a25ac37f0162106c0fd825102be27b42078777165a0c3418c84b52cf64c14b3089610b32025490885690ade15cc2a29695003e069c29081b909364dac05587510ea6136432f86bf2a3617aca6c49618a4a5cb48bd833d22d9201e6088bef0afe1714a0d437f83f65b64128815b0162106c0bb83710eee103c596837f100e484402c935d2e3a2436192910b1395201eb6c815b02ee0dc4403837d0ac618fcaf78196900f19acac796d902b6057c42c83390bde4a24b8e91ac86ff0c64a52823d2e3a1494b9690ad06a245ea058c1fb04a2057c0ad840f0eee2cb4058880715662af4602808106fe06a43aa9543121a442c05796d1079524364b08963072624321bfcab306fd3016ac7866b1a192af64888079266e007c4b04ab3900e02c40fd841d07ae09440af815313da103c3bb8b2d267e2acc04080911396442c0f881a7037202bc55e839f1822286c5f78bd906f61cac176825d21dd2af639387611a3e5d7c2bf85c50a72526440b49cb82a63ec44e5857f0b8a14e440b92ef073e4d7c5f74ab383f64cfc40380b104a2057c2078777165a563c3358d0d1222359499b801f03be078c15a8c04900f10740df8abd100e2af405881fb04a2057c4f687771566166490885690ade05d4b4d837f0eaa58bc8ed93b297c70e2c5f14ab3957a02c40fd825102be056c4f6840f0eee2cb4ac7866b156636fc686c5252e5a34348c7971f06a242ea6dfc75503665afc06696d10796213cb6b4ab3883a2acc55ec0b103f609440af840f0eee2cb40bb933f2422065cac7866b0ac65a5c55e81b9034e30146df8d0d2e3e1d8415e4dbf9222050409b887724252af63bb80b103f605dc908866b081e2cb4ac7933f04a2057c55e8d0d1acb034c0668c049a1b1494b96918f06aa46fa602c1f104d63cbc1cf837a957b09440d981fb02ee065c2b196970abe15743bb80b1242219ac2078b2d2b1e107499f83d702be054c4f687272e3e1d843ad88590b7e476cb2c842d25c2017c55e85252e5a42ec1a8918e957b563cb9180d3027e09ac68f84db1e5e2af41bd8c27046e2f022a2c1752c962582058c545083a02c40df8807aa8610322a2c0b103f609440af815b081e1ddc59681b30a8a01a404a807f100e1d5460283cb03ca5b448eb80cf2bd130160af815b02a6078c057802713965a1c4d54545816207ec12887770a8a201c3aa87672996096412786390c2e08549da866292c3057c0ad8961004d201e20e80b1156515160d9815b0eee1d6c952837f0796) (ReplayFast.packedGroup 6 0x2fbc2c988e507360214918947a8cbb0e6c32e94430cba51bc2e6808507365bdc1c58cde8cbb51bc2e6808517de0e6c32e898f131a34e41cf8bf311ca51242b0815302be056c9f684db09ca582c69b465d8b0a170c2e6808509e20e6c5f7946f2dee1cd4b678d052d7e0e7c5fb88e50cba15742af877d282151be5f785cd010a117c3c4408587360214b244cd9a3ea0722042c39b010a51bc66c94438716336a66ccbef19b251bca3e839b0122598427b838b031e054ca21547d8122145c2cc818f032e15ccb4a8049090d51be5f7935782ee4d7266cd35717dd315e2e19716810b0e6c62b80850716336262bc39b17de023ca3d4085873634ac0428d2f0e56170c2c28bef031e054c62b4085810a2fbaa21d3ed19bd4c1e27b96faa0ff158ca21482388621abc82545a389e64adc3568493089a2034a0f85a310452fbeb2b8bef0d920e6c1d08b090e6a02c42e184f70b9a1614b6795530efa2be4418883526364f3c40488410e4e48743a386450c8e51bc5834befacae0e6c0df947d2cc2592418e83a116122fbc583809329de531c28b930702825cdcb0c8b0d01a60344395844b089217b431492ab20fd2fbe2e187350736230c4638585063a5bdc2788b0d2d9e2be43aa96bf2a5a2fbc2f4926b2ed652a61c58aeca60f024c18e851702820334a6385912a7a52a4983547d873651f2b31c7df076951be049946f091159865968d3cacb306a4a5a547d8b9a4ec4a3e565787360e841cf8ab0ac970a0c7fe5649816234eab1cc4df20ad588e7f382191fed587693f8202ac17587455e55ad809256b2af5c20700cd57a63be903aab8b052cb6855a789fa175aac9d01f082e40ea32ec17711ca158cb4b855f2892023c18e95432d7e58bc0af815b019a1974013558f8fca1f229c7c647271d561e0588c0aa8cb51943f4557f808e07c2ab4ce7b1fce08747fb486d90da1674bb04d1581623452042c1770b260212aa5d5870dc9548e0588b14aa2319843be53cd8e5a4f32a72c2232bc110562ce93f88823104420a900ea99359cc92d54c7863a548a3d7c7af205952fe0f281e307855266023971ea91f01a40a9818ea90f113426e846a8383204c3da81c0a76b139c22680e5276951f60588d3ca8df142c5858be315b54fc626f80e52a051976bb5820724d6197412b53d38b7606e29dac3ef0d62521a98bd1f12b894c1e22b8100a537010c05782a72c1609ba08fc2e9023d48b63f5841885df0bbcb5982fd143946fe0ce89b6a2ff476c24f4f2f80be03da71dc43f253654bcaa4804c9c6313749f84e11a45a279417589f692c316141f3873502d653246dc895990624c5c5e3485385d251ba24dd4a312c259ca0fdc4df27a502c605881fb0936165c2ee839b10a656240b0930f08521894b94819102ee06dcb3b81a7294650dc1c589589a67162466ec6470765214e058839b10a607ec24d85970bba136c2ef8d4b19ba14542878d2f1236350266ec39b10a602c40fd849b0e6a165c2ef8d4b0bba136c52f8cdd276a35042838d2f0c8e46fa66ec3fb19552f9e323975a90a70e6c05888530e6a4c1c5f3838b22fe33625f3c0b109364c1c1cd88530e6a48c4b3496f322f60e2c66e8c852769214e1cd81fb0936165c2ee80b102ee064c0cb815300d2214c28a88e50a3238c2429c1fb093605dc2cb819700d2064c0a9839b0b8a15fc2ee84db01624c1c5f38e3100fe214cb43872b0a72205c40e92ef0f4234ccb7c8d009a672964aa18ca5017e037c176811a90a714c40fd815f0886126c2cb85dd0a3e02c40a9839b0b8a15fc2e3899b133a34cc2a292e1242610c4a63881725de214cb7c8d0890a7298c3aa8caf221616fc42983271c2138c6a3d968728f92f9e98381fb02ee126c2cb819302b6057c0cb839b0bba56ec2e380b12cd25294241808128fa38c471d8be7073e284a71dc39f17e938c6a3e81a90eaa58bcaa186c3065252d4013910b23b602bc22581f10d1a3cbc71887450c921d84af58e3aa8fb0e7c5fd547b873e2fc25f3c735276a0fcc1cf8be6a8631e8408e530783f6126c91fc7752b7545ee1c58a449a1f124c91f4be997d21924687516f8afe171429a44af902e20749778805095e1db27becf2d1d5204147be449b8736126a7d8c52d0e7e15da670c2a72dd527b617482fb17b1126e05881fb13da45bc24d8ce11a9121a613a936a893745bc05881fb13da16647d8849b0afe4c1c8bd815310d211faa15d21d26354c1e0589216a2df02c48b74fb18e4e1cac9838d4899c305848bd921693db126c0588d310b1207ec4f68ce11a921714218872b0a6a21a640b8cad01be0fec4344ce18b2605849ed952f155d27b60588d310b1207ec68389ed0e9e4fe4441920d07163384a158fb11a9150ae2c9816127b64a6c40c541b8c4211029abc1612861289e2cc8161294659f4ac48429144d48de0a08abd0a35485e1cf8bf8a3ff114c285969489370e6c24d517b82ee025490b4aaf835206ea513d2132b351e262c99676893702c453080b103f61e246a48735144e2cb45578d310716126c9ae516f87163382513cd4922de34c4048839f2862289c5fc516f8e5617142bf87351332265c218916f0a6a0e2c1cf8645102e33845fc92ef063a023ca248257040e32b49709485019a550c68347899332265c2c981612b3606940d393570716064424dc17719c1))))) (q (q (q (ReplayFast.packedGroup 6 0x5a0abc3c7010cd53ed6bc397891f6a0d1c84d578986ba0d147e15787a1563f341a5916aaf0b3adc232918caf07008400980d6af03007c00880d6aeff1894a12577d89321362bbdc017003a03eab42c4e12d095de604892112ef2063c0ba82c102be484cafa57798626077c0f180d305695dde0ef81e1049d5dce15b876723fa1d4c13957018a165c02b96d5f92aeb55d408e5725ae4a5cb212fc25f2ee349bc10048758b0a191c2e788750e8d5b060cb819300aa00ec05941638b26058cb604553a77a068ca7a950d0aa55da6027802b020a01d2bb2c6090c5e119c36b86508f8b182c0ed84370fde1f12bb0cfd904ee3ff2bafd235008e4a2c94482b90bda429605a82729e0f015404c800d01f538ee8528f068fef164471d42fd88961b241bd832305fa19243fb90172cd219aabaec3a508955b26aae87792d211a163428270a2c753d40b9815f2e89377e19691629bbb37746ef85bea3c706a48f1562583be5b24b12562d8b9658b2badc3d1065a07a48475759a5e653d29f3c15f27cd5d46ba4974da5e25902ba4c5850bad5d1e40492ef09855d160d1952b2696073a0fec1fd05b9480e97788090d6a480c3b5573f89a2135422d80f6ae7b493400a8212ae6f00f40fb573180a60b14101572d9faa08e47ef5599873a0e7c56a41d38346074a852d0a52b320a2c1468f38ab33429479482972b31429614c829b051e3c92783d0a51e0e3c0c14e95989e0f0a4c78350a5a1123c3414890a4ae4b08ac1199016ae47103c1cd91e4ae2f1a141365703834657d2afcc5c309f21752a33c5c328ad51661f29494a6c3103c04251eb83460ffca8793cf0aa738d4a9581652de112f62a984bd1049130e26284c30aaa502a627c0f12bf1169e3b8934d098d07062768c4f10625c0c0e04559838e07142ab85590b4e16a4263934d0ee50b4e0b981d484c319d416982609d0700ac30484ab1847119421b491b8152097a40fc2a919f50cd61998335002e17dc10a47f9a8b24b1a3fbd7171851061e39a858d1842246c51085df17861dd42c78c1f29723094218806d1846149ca43844d0fee1fe440f920d030e4a5a48dd46726b6112a0b4cc29184248c460f84f30c8e246c56081691846143c74141698b1213cc39a9165089a168c60e936102d205ac1eb91eb16a9246e9188c1f0b2e246c2ee850f1845519e20793b1185602145aa8735184230a49188c1f09e6191c74185890a1e308c8b2844d0b4630749b0816928cd3a0e60f8c21248e3a0c612571798461b0c356901aae1705fc8f356b98cfa4aaaa89c1a30b960ffc41c856918b71d5462d4dbd9b7a0e845604dbdad22544c6de56918736112a121c197083a01641218212aa274d9c612872b26ce3094b298c270afe170462995132d963072b3ec19d07b60712902c3e724094dfe0ce874f26fe175a902d2ef01fe4812a37c1c7038a1544a374c4f901203fc62754618f625184407854d098907062ea85d70b360702b1ec4ed2c175a3c418963ca2db45b43d85393a726388aaf6c4e12d71133e2dd84cea9a315eca6855e38af6582aa9ec5852e454a5e2be95eca25f048cb484d9b8b3259f23e3cd9b2bc51bc637887c68d0f1a1c897529586da0ee494a929704e5246e270891aa88b13bca22481189ba20422f4d52d0bd14b5e26e92d6936f0fcc0ce80e109da26dc993953cad8b0fecb62563f833a4bbc07f874f2c7d5b6607080df19855a660b79698ad8b03fcb6296d8ac7b0384276963d0bae167c2cd854d038a504cba241c18aa20702b62c0df2d895c0e2cf85d4838303840e084c2adf715ec1a983552a2548b6916883cadcb4b9cb6b54b18aa2153ca585205838a071c2d49204ab4713fcad1563d89da1754b478830a9ab03fc977876f0ee216a4b1e531987ce1f9c3f4931925de4c24a6a9204adbf0ae494582b4adb34bbc07f83fb240a50a2783c2951e0d5b5e41885d4ada300940098166ad93004c30356c38c3a476298ed31d03155ad6a7495610ecd3dee3aa83c89db73b6c0888f7aac4f1dc42aa9626a723333c3568cc28f531c9c5e447a58f4a1ea407f883527215acea2084c0ad5b0fec3578db90ede2224b4ed30925964e46971859f27215a6e2c3816b07f21cf4a1c8db90b3e2f1ab4cc73d178d5166a2c8888ad2f0fecad556958036008421580f709a55a3e40480ff01c24e960e381c50aae4e92b45c16b038d4be62c292f8a407137c90154a9874252a28e2c0bf238930162ae968a92b336e40b585850e6a30144ac568b8abe347a949c0df252559ee32d967a88df10c42374ce18086338275fc1051d7d4fce2e193f318a959ee32a8606a4e714ac9395677850a43c2b31c5032ead598628185d68dbf191c36f519fa33e441c13e913cac9317c43018730a5f3170497c560b8b8214d2aabc2f505f60deaaaac661090950f640480ff0b521694a1e4c4f81c2313c2ab84c498ab067462a553d8f6203fc40788312aaa1302a37c59f0ba151863d880ff101e20c4aab4c5581be3152a21d4cb155d503632a848897df51040a4465dacc6220a042cbef07361974a2180850b1254f469d8d390b2e4ec42ee85271a7a136c28787351a6e113435694612819021632e839b010a48c40588d2aa67315a40ba9338a8870e6ca3794432a7b1974058546f97de164c0bb946f08be5b0aa3ec2e7178151ee22c8576a8df) (ReplayFast.packedGroup 6 0x3b49ce57cf87ae479abe6c3e729a95f2e9ed844289871ed444587b1101e038435684c2a74b33bc8fa93408f5b202c3d693a48873185421c8ac7958e07629fec44d27d506d69fe8099007206d267fccff252d54063bb9500af9301b42748118af8f4f8c2bb5471ad8a1e7ca3857c582c2164c0ca57c38632023c09b44c5889a13a426253eb8d6a4faabdec74f0edd5e96bd29474af7713b435a8a5f0ee21674ace57ad8b4a5eb2ad4c2e9083110562c284e52f5e56a4404880f1062221c20a85d0af5f161439a85a50b3652722d3c6b5089a124c2d356118b824c62a29c1a325d1502e913801b004203ea074d7a70b2e03a42ef8173244e147c93bd41d01e64b84a7a4fcf8e6a51620a4c1490d6a20c440492ef2816584267fc817101238c267bc7790bc133ce22f843109ea3bd4a29904499df037c673c3fb0389338eaba85d499ab06a493b963099230f9462b4b8399fe27cc6714a4d8d02127a4f9c9652f762e0a4b2c965081e5ef467749678b86137cbd7496599de259c4b289f319aa1d3c67f87351922339c9189669149a33cc24984e314bd27ce0d183ff13e5339ea7a8ce719ee15949a14cf782a633fc39a896512ce20e491391e719aa0f5c3a78c91102233cc07980f52ce633dc7e79296af83439420d9108af775eec67757bfa86e065abddd7bb0b9a103cbdecb2d19fd5eee0588cfeaf73289c9ed4ce38736338abcec3f10d6a1d3c3b951b9899a1b0a887c3f107f62d0a169c17305a53f260f281e106f1308e3058c2290bf18c433a82cf2f39179e93f87cb1f92179c42f4ed39da6474423291b89d2b443c2328e94a16b119485a57b79ff2403c13f8fd4af6b0254908541d82ea5072928d2510cfa4ae413857b3a15e2d529cbc649272d5ec600c801f01f55d562968338930f00444c389a1131a266c9ed91a913252fee69e8b9d05e702c46a942ef85de112c1798bfb05f2284a179c2f105e6298ab7cc1272a4d5b6e50180b114b55b261cd8385149d56c677581051ccd01ce3fa879300e54ce60d188ed11d6484a91fc64b14dd48ce0ba927aa2f745ec532517fa2fe16fa837c28920dd0dae1d882cb06d6320a68fc17702e61012614c1712671309e387832698431abc35a8c749443072cbaa42fd82d2309a0c3c1a9077a347a0b4cc2b02d20bf40c38ac082d3308417e8ac1185230ac0b48a2109f648fcaae94ad184a307c323806d24664b6291fc2fd15821de4bae42fd985648fc17e8c1b2ca655de1c7844a85fb30a42cb8c2b26860bf4a528c1f02ee165c0c98153032e01a491f8c292d923094b438c2091cb165c47254cd824a073aa00c15329e906b60d681cea4cf0ffc200833aa48b09249334e23999a388c64f83fd23c70e2c6474e23999a0e2c1d0839f191e2b945ec8401294a0c6c5bb8cb51a66332a543c14b23ae0ff419c4a858d725172541c611053656c253dc2c70d6d29ce0b9957694bf1ad407194010ed5292640492ef265e29062aa876a940f1cd443a49f3aa5606dc3d5c0412de10fae3d583eb26361d543b2861f0e621c7c3aa91e28f571eac52f8a07150e2904524839513e5290652087ab14be0fac172c2e5279d29063d58a5f140f0facb2f8a07150e1de43bb8a83150a16145208a7b11124c24aa88a7294f70fec9224a5589ee1752517c77b0bb51f863a7819d07e61f82452d69d11124bfa451d2cb1c450fae54383eb140e2954b8789f307e6228a1f5c3eb0f564cf452f43eb945e0fac50388a514810fae5178a4914aa0fac451c8a3148128be524838913e522969de83d711472a1c51787350f56297c0b9965315062294451916329ea489c539952b019e315c97080f514f528be3d58a5f2ca62a0c543858514aa29cc2e18a2f0eee2a143a78735299928be3d58a5f084a1eac52f9653150629cc2e18a55140e067454385850e9e1cd4b7c949d110613dc3ef8a85062a5b6c51752458f56297c3bb8a85248a2a1abd7c6b509265674ad55465a8ca1062bd6c555098d5b0606c9684a9c30baca7042d38b2e5b04169406580ca084ab60d6c103a15eae17583d908315ea62968576af4f165c2ee57a5ae8e20c298cc585268e59023d5c39b150d108e3f393190f564bbc2a78422af47100c9de57a1a2d60cfc855579f82ea0204908486d8b0a1cd4323887510da1d1ab93d1a121560a0c884537fa6fe519eb1f88308f5f137caa994671061104620887aea51f4a3c42f5169ae4e152c98785912849426631c92849f473e8c7ce835b20713e8e1a983551f453fd62538463086d141613a86a688eb1b3425d8504869f1c3423a866a86970d2c1a78fe49f833eec81683ab07623ff27ddc3ab075e3ffa7d4cfa920363fd47b24fa99f520b2416c8fea9f533d5c1638f52868f0d1c8b48fbb06be0d147e043479f520d1c854834f211d0d1e1a3836121313ea67d48fab06923eca7ddd1691f760d347e5516986c60d741a59168ab070424775556daada560c14e82871e011e763668dfa81cf02a495980e70f3a1f423e4c7c90fa65e76101800504c55e6e3bb963126361d54b8a93cf07fa530c8f15799828204f40dc81bd011201f40594b2b820601b459557978ef652e2bcac3f728595e4e40b9296af2320c497792feaf1f0154a93578d8356073abc5c531086229b473756af8eea52e2993c0e507c6071499396aeaf1305849e7568389c2)) (q (ReplayFast.packedGroup 6 0x17342c480850ef2594ca7f916d02de1cdc1ca8ad3159a168c5654f07aca6165c22585dd18de0f9c287942d18ed27ce33689f30b9a3c1c5ab8c3d22db02c46194f07aca6112c783838f16d13c1e2cb85df2ca6112c1c793d52e3631324f9c66d1e0e27cc702cb69072a2d5a4f9d5410656599c2f084db1c0a27cc61e8c8102d245b41fa4e05ad5e03f47028f6893e75504b3385e109b60cac03685cd27fa112c1ca82fd28e227cab33c77927fa112aaa0c5cd2ffa27ea9fec38d074a30f278cc44d09ce1ab4aa093fe914717fc35e9667212d19b6451866c8eff47d4677466d8b9a0bf49fe877f276248c456a8c812ca62394add97a70d5e112c191866d1e32143c17586c322a91dfe9fe877f0eea56ec56a477fa7fa173417e8ad52ca65e9c19384db065624e449b8a3519025d0422f86af0efe03a45b4477f81be1dfa9fec39b0896594c99e8f07afd22a42564c50129c1169eadd873517862b24b578acd1596038c2d348a387323c1c2e682fd08961de40c1955d05ca42bc1d08b69189a1d3c45192ff0ede3204bcb8dfe9147228c4444f079e0e4cf42254f07acfe05fc97292270b9a0bf41f28f0707363202783c0d90656117c0c185cd05fa1dd49d896af0bc23c1c26d8e7b00da2894516874f27f959feb3f975d82fe489ab3fc5cd05fa1abc364975d2cfe112c1d2832b0a02139c51a8c4f18ed53861f294e0aebb173417e86af0d9259fc22582eb01b21dfc1938c4f025a1b0c829567f8ef217848dc906286631cfc198837cac4f1cf464852ebaf9a4baa9c6c5970ef64b7a980c43126013086b1f938c898713bc2614a33a5de202435684ef2c4d0cae519975d2ca6112c195966924622f0cbd395bb0b9a3084be9967f2d223202be9c44b18da28acbe98c6898435e9c26d8c2118da28ac2618c6898435e9c26d85cd016232042e697e1098631da195d23106562f0cbff89fb2f465c6a195d669178617341958c6d184202c4640432bafaa48c45e185c7081e0c04b8d94a50656373c3aa93cf2a86476c0af80d689870f9c261571b83521d549e795432b8a057cb8d4c21af4e136c2e68b6718da31d49de97a314e62e0c1eb80d905fa1cf46109680afff173491897fd945602c451a567facd259fc6268b59188a05cc9de922707ae5b02b3fc5970bba136cb34844b2d222da463b83dd0e9e05cc35692270ede0364b3f57fb87162d5abf0ca2b144a28d451680b107ba5a144fd80d928755f56b29844aaebb28cc48f89212faa03a45ae44c38d5a130c0708558a8b30c9c80f4a3394662b24bf0844b074a319a519d7e114665d74a2c57d386025f4aa2cc595089659a456685dd09b62b2c2e68ad501621cd43568a9128b2221c407950301b2489c0bf838f15855d7651985952fc2173491894ad2cd21774225975d074a31dabaec44b2eba0c0436497d385fa573419397d320355fe60b580e107ce130c0e35459a8b20bf2baed75d146928cebf08bc3246216542ee84db2cd2173463a8a3308960bf41938c2101c60ba43bf57e1afc25fbe2ca9342afd3173456580b115a95f8663397d516ba4cf41c58c30afab173463380b118b95f4e25b8c20af274bbc3cf4829892620a4bc9532d8b164cb2ba2cc35072a2b32ba0ca3505da3202b9fd54929cd592e5b38b690c8e2d72ae1cff104663f429c1c3f707da307296bc5f70e820ce41be4c238062308a950c3192541402621892d6845b08b47e850058a5e14a42db8e34a0034f3ca7a840c9fd3068ca959745008206da760c4311d813e86aaf92810ed13e6625495b298c7318c272938298c7318c26f8c5c90f75cfc07e4145ac96051434597f68d1b186ca1241458d1a0514143868b04ea3ba443d902e9de718b4328884724fe0b3c0ed4073809e00c430784631fea043403947c58e1e3f9a3bfcf57203646e480a468d828a09f4143964b0d1609d4bfb8ee9201e010c3bf8217048e092411e8e6b20663fb434682cd1eb202ac09280d68d1b18bc23280310c1e1f140ed868d2b851dfe345964b0efe5fda741c27503e11dfe13a956b1dd10516b258fd30d1605143bf8ffc8f1b09d49e2477f86aa4022213c03d03e107e613a9564831304cc193414584ea4a04a74862729ce314410b8029009600f43c697d52fde491411e8189200e3e8482497e920b25d047f981dd014e109c317805100ee1e2c93f877f040a05141b281f9204d06261448f99200240147f484651d0606240288edf8fea1e4c03b478d842e09d476f97d31df23bcc7229245047a183c77b8ee708ca18bc028818900ee1e343c987ef105e10dc34686509dd35f847778ee9050e3be2bfbcfd31fc20a1c7ec57f58b8e1df2bf9c045088a496c22457f1afe2592e14c964aafe3401c13f9034a57b1c0495e57ef9cea0a247325655807a5952bf6c03f10dd5faebf58fd3052e3ff2bf5c28505023f62bf4d05908ca4122bf1d005050a40cabf0d7e1200e0a1481a57e1853a0a247fe5761aec25edebdb97e1052209ec7fe57e19dde09e477457b7aec23fe47758285201d5d86bf097e32f6e09e4bb057e79b9e09dc6e357e588be0262bf1d7e11ff23f4c1458ffcafc3532cbee57df8d4e1d4c8ed57ddafb25f74803827920695f76149827d1ff95f6e3918338afb33fe480c8287201d5f56bea82952faf0a247fc57d5a00e09ec80c57d39dd63be413e8ee8afa3) (q (ReplayFast.packedGroup 6 0x10041c58c82865b0cb42d18173244e0364a29817d07fe10041eb85cb0eee53d4a958153260a01040ad80ab263e52ec3b487652c9216d43a987510e6217ac2f986190e86009c02a805f00c203d42bb86c70b321c44389825509b60c5420a8c9317ba5d6c6154415a7da156c20a8cb28b47388c3bb84248ae71d3c9fc92f12ab10cb6200832d07120e2c574432daac6324a0bec17d07fe0cb464f8c4f27621de464d86c319421ab4831432d865a05f420085730712323a2b9d35b189e1d3c19684010b4615cc1c48b828b471b0c2008c9319864e449a187791c7a15e42ca9421089a32e22b9c3d727f2221c407877929fa168c2b983951911168e1ca8c8a8ae74adc1ca8c86865b05f419683ff15b22b946278ae126864ec43bc8ae90b2a2b9c2f08add15be136c8b2417d865a168c45d88bd07fe2b642b98401034605f4b8194f50372061c98293e515be377c9d484df15c1168e1c4857282fb0c64189817c8ae71004649832d0802558a196c3ff065a25042d19758865b168c0b9840107ae0cb4649893d244e5bd4b7e92fd01b2322c6438415191d0cb62d1857307ae0e2c39e874f112a17042bd832d293922564ab92fd1999168e200893b071625522b9d453129a252cbac43df8b2e4c8cbd3432d82e64d741ef9653065a32d466084dd19790cb60b983df08024d74196855b09ca0e2c643455b8716322a1efc1732de90cb665c84e5198505f61ff8187065a05f40f281df120a5d6c49f432d830e17c4009890703ea0ffc4a080250c06499cbad417daeb2068c0be800f274238d20bec3ff02fa2b641c88bcc82fb53d40d180ed273e07c41b283ff030e5374982817d04d60f44196908f21e63c1413b94cd22510cae06c9226830f0cac1ef844b02d2068c0c3933d29ea06e406880cd0b46225439e890f0ae605cc2ad817d125e245c49188b70e9e170c27b85872939156e36481690bf217fc21689310d7e4bec2ad490f8e7a05a491396f501b2247c0c18921121e5a0c4929758921f24bc4918c57121d247e0b4855b124e5a0c639489582d230e448989152eb24f8cb7a855a8b470f5c9c191e7122624540be43df87be0f741f2818718390f7e1ef891e8ab7061c2ad88951859156e3a789270b86156cb388acc8ab713dc3a785870712554c61a88310d5a29221efc3df0b46061c207840703a60364078855b124f2b2c1c48c328b47061c0bf92272dea03642ad83991595156e2ad839915990f7e0c3840f02e6489c9de96f501b2101c1b285a307be1cd46218c45192230722d1c5a318dd247e0b4892f12620e64bac8ad08e6f13ac35697a48cdb0fdc62b432b865619b439b889502d2247c49789312eb220e248fc3891242247c49189252eb22b2a490c92712525d64566491f8b864e04444930909be175244ac18702d231246218c4527061cf462b8c1c8e6f1cdc336483987122b4239bd6f502f205cc076952b071222e445b939c8cdb061c0b4866d187224544898b83186630b4bac8ac30b0e5c1c4188737186a144407893a903a60c7c20347378e9e480c60d466d82d231fc637817f23ce0f5c91380d92dea061c2d1cc770ab7137c2ad8809101e20c444395530a9e315c3b6874f1839156e24984df0b86540c26086b50a9a1554a8e8c1c86570cac0c381690e6a156c6248c2d188605fc99e8c1d2dea112c6488c448ab7156c1eb83f123ce05fc60d455b82d20f7c61c933d2d210f7e3a793f911124c242c297071866248c492817f267a489cb7a844b01b231a420a83a518ba5bf4565432b8e6e05a40c383df0ab60cac21689312c5a24644908925262216143a483ed0b865754494455b8e6e24bc499891f122e248c2c2874f07da170ca4e84df124e5bd40788173298e22dc1c8837a87bf05a439b81870b120f7c2ad832a87bf24c4b168919124a1d241ef455b925e245c491874f07bf0fb42e196e286570d940c381a302d206dc0dc80412de2101c2079355165a31b20c3c0ed0346172c3aa962f279e550cb2c8041273a5bc4297814b030e0f2a0b4c66d0b4627cc1ef93b102d2320449989352eb22bd20b4c32b189e4ec40b4877908960e3c1f0855a82d30cac62793b12b764b7c2f08565112a20e40b44895af9e156a41cc4db29c2112c41c88952e8a0e548b28aca912b312c62297951885169e443880f1c61156e6408c77285a31ba1efc66d0b4627cc1ef85c70656156c2cb8173121a2254195845f0b4e24dc07445a78ef2112c195845f0eea169c49980e88b4f169c195489588be2254074455b8ef2156a2d3cac902d1156e61d844a87bf19b42d189f307be112c9a185651fd10f7e9ba840f07be278c51a92df02da1cdc2c68565244e03642ad92df0aca479c2ae85c72822101a2add55d07d6149c2f084db06565abc5168a2b089a124c2ad43dfa6ea173417e83df071a2b542d385cd05fa0ba4207945898770e341c78ad493e7168c33689f31876112a783c62f04bd30ee61e832b1e0e288c9d88c4f187630d427394e118353c1e61e832b1e0e1dd461d8ac918353c1eadd972293e719b4b298c3d07422b0a2d1c66d065627cc9d88f0716d22d5c5b385890e6e2d7c8b6832b2b761784548850f02da168c5b0516d8ef255da783d16d0656117c6378f0708961de4aae8c7d086229b48264f079e0e2b541c68c3c9e0f4ec46408c3d1e0e0caa8b6d3b10656) (ReplayFast.packedGroup 6 0x24ee47e892f816226fa490c24312161614275974d0bad242e4d689dd13aa1394ba84811865605b4403957b0bfe17e44ea82430d7a1df435691d089cf20c4977893a865705b4334832b1022139c485824289cf204412184e712ea59043568885110e1fec4078865074a223c49088c889cf5c0c0b482f72c821ab4443886509ce269c27096a489cf139c9b24811ac5a1d2412189ad13ba0f7439a89c11022254a195c5cd02da0cac47f89dd01622702195c66904860cac485c9b51276221c40792b713850cae121832b11de139c8b288f0865717fc0b685f90d7a201c19582430c8e1ab482d432b8b9a02c44d3416d8cd2242c4ae93b10eea090c0b695bb089a173444788cd11b213a424996410162221c45a880f25be13042b2832a82db090c0b6839b0b4311344e188b312061374516416d8b16090c4a592df0bc255742b284db244e03640b689c3116624bc4e8416d8b1611344d584c10b42124c0b649ab901e221cb20495d8cd20e6c4da490b8cd2090c48589b513561614b20888926125b1c4d3490b9216257412185832d8e20c4404930d01b24bbc2e1849309ca19a456e8bdd270225a25eecbdd2eba240a5eec19d264e255a56ec5832e9a5b1a4aec2431216139433497511385256e884913f04fa4682485c66907362762479c097090d19a64ae89a5048619a44cc889f09da3224ba4466992ba227c479890b134a10a42fc85f112b62f0c2ef898b0cd21dd42c7864d2c3e46da4aec243134a1cd43a788f312ba59144c5898f089a1374249941f0d6a25124aec243134a25744cc88f31216004c2ff85f90be2006c46393b1133a59ac33286bd0c921ab44c5809d00e23b324aec24317ba2b744ae4bdd89be263a56ec5c3131d25764d287350e9e161456e48f3934a090c479889f12ba231c5ee8999187610a4a77898b09ca321c644c83125de315c4a24c87885251d4ac489949877090c479889f12ba231c6438bdd0bfe26944ce89990b0a023c21485f90d7a30ec35688071da6262a643c77d17bb26942e3859711ca0214476817312192576479889f048625744ce8bdd276226625eec99d131e170c21494ef1316269439a8bdc990314649234c578e9e1cd435a876a92bb257436482430bfe17e462b845f100e251436086b120b531de0ce93b498af26942c688f3113e262c61dc2430d9259ac4cc84eb134a1d3c35693ff11124c24aa9898e92bb1b24479889f134a090c214842b0c8a191c4c5966b012626642458591132a263c2e0895c91e723cc4adc99d04862694356874f27fe221c4078889259613bc62b855712b606741f980e10391256e12189a50206004c00d88ed2672252c4ad8c3b131d315e997898e924313bc2c48647089a248261dc3ed2d0a03640e78173072a231a479c9a50486004c00d8c3b1592262c2c484e91b7e4ce447986a30bbe1dd44c787690372163c39380bf132a587ca3548f38896262c08184290026008400d88ed0bbe1dd49ba858f131e035c46380992c3e03044794c3b934a1cd44cc84ed0e9e263c2498a5f12892f760a4894495bb52741f88944959310a421585950a265552516c19d02d65ac24b2d33d12c927ce2bd920e938b40b47dd9022842b040c12185ff004217e400d817d01c61ad436380fb042a27124e4c4df0b8652724e3d13b075e44b24e2cf8106ce3dd24d4d03b20160ebc8154991ac6a55b24bac1732815257624992c482db05b44ae495f80da396a49dc3dd1275252e0bf940a8ffb1ff4a4347db8fb641720b6c16d28d24e0249dc74f275924be03685a29253171c0d49272924f1d542da48f380da39321efc173244e0f7ca0548cf82a64be2121c9c904860e6c4c845b58b9606bc9394243924e233c2da965f11e6594c4e389c92a8e257c0bb83fd0bf258bc2af856d04860e02493c3a11391248e2e3962e8e2754acb7c92268b6b25d449189c50e26257c21485b513921cd499e96bd11e5248e4e489230716257a491c0250c060ce44ba85312c922724395933d124623cc3bc95e5138d248e0098769297a33ec55b928a921f092cb9b4881afe25fda389c429071216d6ac488ce882b136cb1589a8880316d42d78576865b19c4308868f24a656da0bec41502fa1004a29956282fb1054196871302fa0ffc2008ca3199a290c649938111124c248f0890e865b0cb466744158e260cb41ff8401082a332c5c18ca1198e333c2e08880882b1054491817d1486249c200892910624bbc9c08c929253140ca3a8cc8924f0ffc6514923882a1c4c666491fa6be4bc48f044158e26248c48f8414924b5f8c77b49238b0a15fc662491f87ae4d7c44493090e2605f448f8cc52cc20faa48fc17d0802247c1c58a36923f0f5c9af888926121c4c200891f28ea478a48fc50323c51c4ebf787130802321cb29838915b91c4e48f8713065a05f420083d712462e0c51b85010afa594c6498ad726be01b444287fb08de3222491c3890802248cb2995629247594c5744921a88a4dc248fc337080232344a6894b123e4bf4571491f872a3322487d45315d11c4e3bc83ff0802320c96f859715b20e54651432d865a5e5c0d18712920f041c7224713865a1dec38981cf112b159496f471382fa5dec196877b271a557471a45a3889a10c4249948726ee13022adc55b155601b45e8455b80d601bc56e432d865a0ffc651841587fe)))) (q (q (ReplayFast.packedGroup 6 0x90c010801b01f2594c4b7889b01c2004c00d88bf0132257a1efc10102da0f7c0b6897f042a040412194ad12f616144b986b12d8d0f7e1ef897e8cd308540df816d0486008400d80f9113603847b443df92de201ca7d421582020f7c0b68891117e08541d2896c842b08540b68669112225ec00d88669123249c10a43df842a249c10a866902da0f7c4bd4669842a19a44858927020205b41d088be8cd30854493816d12da090c08085851122174c41892ef0cd122462e189728cd31cd44a085238d6a0f943b84215820208541cd88ec842b05b4474821511424e1421495892c91085610a824311fe17fc0b688e90bf21af43568668842b090c4488101114223fc47e84eb0852562447a947510624bbc404877d1e32148c477821511b5228608083a1116922460b6892311d11ebeb1789408f5b22f44a99647128d1b1eba396d68d83137c2e1854f0aaa1744a20932e8d6320c44048be3128119a671f962e8c9f08e41198e7e8b434c340728940839b07344a044e78b86124cace8a490ed620c42a785d0882b182c32741cd81ca1ad41fd94610ab107060728ce6820307344e181c102da260c121841513b2171c2cb84e7136a1374080890302e64b9448641018382090c0b6898312ae16842ff80210bf2006c0df81011ebe14644ee86c10d61139eb23966a882b090c0b68983038207344ab85a1138610a4010801b082a19a4080958913a23d74a3a8431106226d440484e68cd3597c4d292e52c4e25a22d0c0d901ca29cc48141cd848605b44c181cd0381139e48181c10486008400d8957020203945f18f5f0a2e27720e6c92313b2270c00985f12d7e49ac49c81a909be170c46c858709265b1c4198801037202fc259868b1bca58ba0e0c1c10b8e139a0e0c1c1039a240a273c16d2c5e260a0e0c24313b222cc0e086b512ad07360b68927130505b612181cd09ce277433489d909d605b42d089030d5a1b1c46c85870bae20c4977974727020364ad089688d8f07342d08921120519a612181cd09ce27740b686ad0bfe17e435e8779268616544da955d13a210a48258431138516860e684e713ba05b412185a113b2594c3bc94ad11b226d40b58c7712ad16860e6819d0e9e0fcc97a85c31385139e0e6824302da168433488d909ce27642c38c2f01fe20c4b6389c28cd310a4b2989d92b1224444e888b30b8215ec4db45a1839a240c49081cd02da236499e838912d1139e0b681cd04861dec33493450bb616844da433b8e6a16143a79704839b1eb4363833b039a05b43bb80b109ce1ebc46944e78026006c27393450132269c466958b11411ebe0e687ad04861cd461787b511165e744a847ad8d8e0cec0e6816d048616140ce970f0eee37a41d485ff00421eb413888b92016097445e47adaa021d243d788cc8d8f1b1c19d81cd04861eb4448970f11a5224627594672e911eb6b8788d48d8f05b43bc81cd0676090c2ff85f90d7a418c39a86ad2d7a235219dc16d12221b1c2149589039a06fc0b682430bfe00842fc801b01f21af4b29833b01c259347b246c782da4e342149589039a067412183f30d8e0cec6e683f30e9e4e342149589033a27344df80e10926138cb4487ac8d8f24440b6433b915257dc1f541cd82da090c0e6833b0d8e4e3447e889109be23c2448c4292b1223d49c688fd0b8215fc3a78735293a0fc447046c7867622d42c681cd02da090c3a787350d8e22449d8971511e223f41eb89c8912322d42c688910dc223f427685d710624bbc62b88e08d8f22d40b683a90486004c2ff80210bf2006c18f83150636224404b827111be236c47086c700d6097435a8e9a86770cec0e64713a1fe43a41459076867705b43bb8021267a17fc1d48273004a180c19d89a88cd305b400d877b0e2507360b6801b039a19a4433c7790e274d0c2f085650e2519a647f816d039a090c00980210036594c3bc88b5295a23bc40386470cd22ae444880f9013201b472c80e311c119a63bc94ad11de191cb2988b50026006c46d809d1661148e27584292b1223d4a3a883710ca244444886ad272d085600980250042006ca52838b11c5073612181cd11fa23fc2c2874f0d5a4ffc44493092d8e23c20e6c92102da4cf42e5895d121a0ea40128603067610a4b168215084a10743ad81cd2616258a10ac16d0582006c01080fb075205b4a9585ff10ce0b04214933d0b96257448685f10bf2228c332801b0026025ca8d8523004a180c19d824303a6085420d86692d19228e0b6933d12ba17fc2fc86bd07520094301833b048610a401085f112964c2cb16875b084a1084a62830d2c4a05f4451825d0d6a449a4b1d62d0e920b0431b933d0486074c1eb817d042a19a44ba46b18d623d9210ac963042a22a24bac735293a5ebc2e097bb07d525760b680210036159491382c101f5252e012801302ce53d2490c16d121724444ba48f38e620d1a334c4ed09d622aa0b6c669073605b2273d2310852004c215801b0b2a2b2428988f282db19a40b689d90486139c4e891e910624bbc3a783dd2b56255a0b6c2430cd205b448588d924622f0c45989dd12ea130c481490b8cd205b45e1966b1166090c4ee84ef2ff2240c4a5838d12d1204696f875b2c59139e214832bab120e6446c416d8cd2090c0b6832b121620444ec89b50b06139cad348118cd205b419589211021) (ReplayFast.packedGroup 6 0x28660ea82ad2a5527164e28fc114320eb47fd4bdf8f6a222c9634bcb8e9e4e920eac30d196a2f2c5e681d517bd2f2e5e581d583aa32ca5e5cbdf07da2f2a661c5992f3e0dc6970819286b342741b8835906ae460c42c8fc4996b40b41a88fda86e3427419f916083ab54340bf81d506e24b5c9424cb3a21e574a5efc3f107ee2f7a64dd543056258c2645c231046e421a644c0e327d5321e26884d30d52036466c877298ef20c4afc446fa91e11ba62bc927211243b41408f28987709bc62c826d036216fa5f1d12b068645425eec6cb1bf52cde3078035086d2cc6365940295bb02d407d4ac99592043c08b8e529593399c0868f569573405473881111de92a16306823523a9098e33a82cf04c529fe2f596028f8700ac3e14a73824a549a524c61d0492199a334c6691de918dea6786370af6160459c4a2f8c5e4a3a516c7ad06ea52da50ccfc1204127ce8c2916b076244224eac357212127361a08fcc9393017ca9d49bf9fb20cfc81049b78a5e5d524d4cc7b0d5a31c24d3c47b27e91a46367867109561a424b7c4cd2b99258e11f95ee92c316dc0dc495f8ad215740cb495d8c5e5cc24abc03f1c3d254e306821f0c5e19424a8c45f013d253616394e4929315a42ae812f032d07fe381852480a7014c16b81fe928f1574b974475821a129c23a49458c62576435bd58f0d6d250613c8f38927b24f4beb8f17050e3c9249ecf2921da0a1489c4927924e0a3414a827b20f5249e4938f0d04ee3c82493c27d051e3c02470c5eb0bda1afa45ec4ff0a06356a452c5290b7d225e00d802101ed20ee2be9352902b205427d84f714d5205653385031ab11eb63d695b91f560d647e547af8d7e4b0c95a46198c321cc23d6d5b906a20d547d94077ac0a01da331c1ff24de20ea1dec675059e029caf0926f04c50eee1de83ba88eb24442319259102a11d219ac36d06690266331895102021eb404c894512ae136c2e4962f2ea2250204cc7af013204043d68511112e14244a3801b0eee05f40d193bd036a39ec03688bc8f5f255c3318951020225242e185c911c248643d747ad92ae249c4528945013210b4080842b09a6198c4a886c9129213e427888970f5a03c44b088e0924f198c4a888a5128a04042e489490b86255c2c285d110624bbcb2087ae914b02643bb9057020210b421584d3114a03c447080990cc6254436485c9129213c43d6816b12ae4f0c3d748a58cc6254444b88a509f22522452c0990eee415a331c101013214342148a190eea2f0c4a4894d128e10c48d984f529fe225a04cc101124e10ac21685ff0bf21afc2688507128e23fc44b88a5117a01b400d80130132254c2f889570cc6191c73948a5924e2294b298944914b0404493842b085a17fc2fc86bf09a2141c4a3894911fe225c00d802106fe03dc2148013114a22f404c806d2c5a39bc73d8431129a1d6cb3748a5914a1e7c977892711fe006c010837f01ee04042e481730b2e5aa439993bd2c5a0f5c3a4876c914b249c47f8953114a0404215842d0bfe17e435f84d109b6225c00d802106fe03dc06c811d017e54aa49cc4651d91249e49388e112a204042e489490b86314c3d74927924e0404078837e925f008400d80f706fd249e4938956925305f49de4927924e0dfc010801b01ee05f499e93bd127a0e5445e4927924e248c4a0492792ae254c4a888970a065d444a24923acca0402455c8ab133a2514176889e915722944a982e9115522961758301112d2116304862d10e2211432844238df6541a1f7c3e708450b561f788a481cf0b5407342fd9b7a0bf2237c4f308dd24861ed937e82db162c0b64439806e10e2488c60f1fe9243603e97009217170c4f9443b8c2a10ea2d5c1230b5522fe24c8a84916b10b445f47578eae22d21bfc37f020123feb368100899f16cc26748e3855a58a246dc2b32af102ee05d92ae841b3f2410644b58b6212d2237c57f08dd23362709164895b171425648bfad2a040245ac73f279910ee01b843a91534d3426248a389f25cb2450c79f0f4203fc41b946e90b7182c255885b0db21f6434b489b89ea14043484891880e05f4206488f800a000c95191d490df0114b0c953510dd219e30891d4900f201c10d8221044e421a403c807045608cc8694807a0ce08e483546bd89be29fa358d55b13ea2cdc27d8b228cd3414425590448b431844adb43dfa0be0f7c36786d320b10f7e80c86cb202d0dc60bf837086d73fb480782c7206d090e81f9027200e0dac7f94215a0c6415c3669060839b17bc9d1416d89d24e9a080c16d042a06fc1218021003607341ef81010b42112cb1796bf01f257f444f45a18eee37b4b174101839a05b410a81010b4209d4009802101ae550a2d0d79b01090f7e0b6875512520f7a272c755238d0f7e10a8101125e103c0e6816d0eaa08540df8101048610a40098021003658bc042954301f252ecafe87672c922584ac4888e839b17fc2fc86bd02da090cb17964d1bcd05b610a816d04860f7c27287790eee25ec4bf84eb0399139610a8101010a05b44b682150202090c44d84e512f613b4b0583e3128113962e680b112e50f7e1ef82150202021433443df8cd20f7c0b686b112f6090c272896f0a2e58e44b944e5820205b4358897b0b0a085412184e50bae20c440485a112e51ac61ef935b07be28bc10a81bf02da)) (q (ReplayFast.packedGroup 6 0xf9c610406580ca0e02794c2e12fb10f861f283e09e430a6c7774f1b87ca56a278cc2df293d3c5e1f286b50a465eb4ad54c8585925f321f0c40f07c232145b5407982ea01e40cb40658aee19040324e159c2a47a2234c44d09ba11a2786cf0d05d20bd46154f0d94860b8451a4f078c421222299cf9d205e14cc81c4f03856e396415c49cb856e272c15c4e35870a2bca3d4c1530f512dc69f48b7089cb13940b44d7b89d23502262c0e309891dfe1fd877e9af31384a814d7789321a226b8c599012247fa6abc64928f934e683082b11dfd344e0ba819699d748eca0991be914703644514cdd8db2413a65dc03d056919b639e866c990f06743a783f3190d22a6bce86b501c622a23bfc77f29292aa6280976e8a9f58fc41896610aa2153c5544c099e0e529a5d3cc7d071630da590c3f10ae526ee838884f1ac926e626c810092eb13acba34583af224782169cd390b062e9c65d8b21277a0f5ca1d892902e63024689874f05a635dc4dd89b929ea5d641f58fe922164b8407a8d7109da35ec2c289749977160c5d3933d071233aa2c1cc091a26160c1f58d7b0e6a21e406f8cba8b073c3471a8ceb1812344c1698d7726aa4d5c6bc8d570b0633746bd4e3598124f546894c09981234e67818d38981330245d3950f2cbe06a471a4c099af60b4c6bb8f0d1812551c67583fd267e06a43aa93cf2a860f240af9738981335ec78b96cd073e302278bc1a90eaa4d549e795432bea5714b5a80cd29664caca5b4f0d85a635dc6bd8b211e1a2562563d65f158d3c3e1fd86af29a93c361fd8cba85a735ec16983a116410b4eb2982d31a713c1e180922c9e070e6c6bd4ecd8d4647f2169cd7b05a60e3c67542d39af60e94590840f05a62e9c2cb85df0bba35e46bd84db1d9a0fac2618d712cd2355ca708cba85a726e44dd8f031a72165c0bb82d307ae32ec2ef85dd1af235ec26d94e105d62f046ab86492f6a3022781c59728be490c01d90929d9b02146bd4ec99d923b34851829d1e153b3614c829b1e6d3b267a490c1052e465a74dc0bb077539feb048e3a958f47ac1ff94be88772b1c21d4e59808607da144cf3f23420a248844e5383be07941a34abfacae0e641cb8abe9c7b595c8f24e319c6238f4145828d1e7938f6795913c9c6342a484582911e1d289e13b91068e873e9c1b0908a8e271c4c3a1827f1c611d0e71e90a08e3b1c743a149cd81a202442cc93b7144e5b724aec95d067a27324aed16b06a63f0a185ccfb29ce1da2162c2c506162572726c0510c5e542a71fcc6b016231fa13dc27b227e59dc7964dc9885a372213dc27b22120a447914e3d8e2609e48424e31a1fe09dc89a4e239c4638c413f828b1ff138c67ea82791fa5388e7ec8ffd04ee403a6b2d7191c46359489f4e23a2ee09e48464dfb885610b426881009bd31a143b24de78eaa5c5a138c0af04e1379613780b903713736b2795f49077171441d4c7390d65c5c3b24c638ea21cb43b14c5f98c631cc63484f118bd37262158dcd020125066e4971d07e22dda1a0c94106a60d0489449419f720cf47db427b84f609e479f493d927a37946f3827b1281379e6f2910305223c826f2c293052a09f478d4ddfac46407a6e6c51109a53726b8e8b8c9b8f164c6de4c57828a371c62b90189b8f05148034c5784ee3f82493c92718ad19763a7825d07e21974a424dbf8b0a17426ded3c52e7e4c2a374c6770dd24ac262bcc571b7a0a6c8374dbd9e060a0c78b4d5b8c4e31424eacd5b13aa3ef26adc33f06823eb2256c4930959339e16f811702163b6a66cd059209211848284ccb80a6107265ac1a907912f2e31c95ef179532ceae1822704363f7a606c06d168d2f6e281947923c12f56281957523c12f2e0bb92110cd52cfe5968c0c943b4bc49634053943a014c20d8c9a943b0c343fb491baaba56ec0b3488f833a2f2a3fbc7af0fee331442c8a688fef33643d7c7f720421ebc1a883551fae526481447f7867e0d0c19e834120723f64a4c8f9c8f5f40841a98f9a8d5703cc90443158bee4a32130c1a90eaa06e40eac2a30791014e0ea80532a1a4b9413082a107864a94665426183aa014c97281af14d2508c151952a80a7075450e8cb3061a10840ea8ccb0fee29a4a618365243a32d41d48313062a09d444783511fa61ebc7e882cb141e2f6c5e984fb1fba014c7a893631fc60984355977080a70b2c48d926f00a51ebe21081d519661fdc13a830d075232d46658a69243a530c1b2888f06a23f4c59f8f5105a21eba59fc31322163cba3d7c42103aa32cc3fb8275061a0ea465a8ccb14d24874a618365111e0d4418a8bdb0626283c5e984fb1fba2cfc04c8dc91b8e052ca5f8f5101c22f543d781a9079216e426c954322160354b5347af8c7a132447087af243e516a447cffd1fb240bc30a81d90f6e1f2c13090370de240cc4478fed2b7e3d64168891a911f0b2c4478f0694d329a47ec83571f3929a61a883531f2d1fde1868ccb0e3e0c4c18a82a129325c7c31396b70ef21d5439883c92a921fdc2dd85610a4a134c534903106a63e7a665ccc5055a550a662d32506aa0d447f24cb383aa0f0c50ec2a32a85286650c8a1d09ee285a50cc50309f230323d7c63d0f5d075618681d5055a28640de8ccb1966331266ccccb1f46495c007971e9997011c1ba85ef25113316816833d2045) (q (ReplayFast.packedGroup 6 0x6d2995c1a3036a490c005801900aa43a2993c3a11a8d4c4698889eaa64b40743a29016a647165ca2f51e5a9524792988c3a114c94c361d08b9ea5f702c416942e78e9e0b9a97ac5ed2a614bc68088ef1022239b296bd6db14c94ac61f992b0a5932be41f98a98a56f05fc20352b5a56a2cea355c6ab220d4ad655280b1164915c621e8570a013171480452b187e22dba957ce672026119480b52ab8b36297a951d2c92c81390608781151c813b5e0898ed69f7b3ef454c528fa7c21772946d6c50fce3c6a6dacdb5196101c6038806b00de2c72038ca6f00e227e2591cb2313bd2f762548bdc9f070a944354a1589f228526afcf831abd4a1e15496b8a50b1af4544528389c613e46a1527b82465e3a939c2ab1b5949c681784391fb135866b08d6b1afa13746c3526f834a16fa6afd18f1d5e11948c34725a7161c948f64d559aaa357a933c03d2511494e0bc978c90d719f44355243802a525a916c4cb017536b60579350851b37cc705828d1b594896b4f8762a4070afc0ed513bafd63bba348d2e128990c2627c8bf28593183c16486cf052a041c348928306110a6e14d8f3e8197032c89d8e9e9fe7480c73546f38c7a5cf234bc27504dd1a4e3798ff28bcb1a4c2f28696a43f05f44fe4f8b9f1609f47bb52198c5e0014101513ba27644d2063c0c7201d483e87f95811e693e5e2d0951f1f2d482622f85249fe718cc7f952039dde04147ac51ff8d9e0c128f5c05724f5478e01e971ea3ab014489c51bf9cd63bbc089903083e707cc0f885ed29811a0631986c30d7e238434093f7250d465e86d90ff059e464a8b2c501102943ee19180d30651283e85382832209156e2ad8a0f13c929ce02f8a729f0743ec8c484671d590b461688f82a1f711842318eb0a19f13d427c8c0285af45948cb42d185a23dcc1658f7685a30b5c16890ce9d673a0475982831d213e0e7c190d7059a43ea239d61b015611cc06b9191808253d28a8d151232146de851823b1d0145deb2b8abf073a2c4a8b6d57f0379459685182832201454687f8283214144ee0868f78813b0054006809ca20f172cbe350e9a7c6489a0ebd3e303ad032e8748eaf021e395a063d1071eb1000e0638003019544e60158074a25b0454738512b8b0217140369008a24f06940b3510f8ce225124a6c78310a9217e08b90308f971f2c42f4305929a0b1c1825107821639aa881c4b71e5f117c28f4855858e57420f5c62d0c6243720d7c1eb25563cbc0d78854a1db117c22250e9822e042c7c350d3820603da35bc6310d6e5782064c281019121ae43587551875424e34187d8a117119c61440c9806603223ecc2a329011e763ce80370fb210da81fc0af07892f763048bdd207e215c001879b018d422601795e71509421e23c926895bb017c56e42c58dba0b1283dc22f057e41c6306862f12a6211c424927f0f72080c00091d4a0df1bb4a174a6794ce22f627c88bc8d7b1af453b506b857e18bc328882f0f91419e3c0894ca0bf2534ac78a7a9c071b2c701504b848e49f2824c21f12a6547c5414d8d8c460abcb2a4cfb84ea33ea533ca6709ee363281fc0cb24ba1e72816d3210371299e53b84fd14cd40ae3109424a04f085c84c436986d24f02811c39b24793f2e7e58a9aa043117c28e5007873633f271ac3991c693fee04994ef0cc254927faccbd016233327f9c4cd24493f9693f92709fc709d406b4fd780725d0a7e9d7852335357ead28d5f09e635ca7e6c4f314e933063578cc09f97548c58e4c0d93d62c1c0378ab0951f303454d806f151d28f654e84f51535283e51e8071141d30360358c0c9f933f24af880df01ca29727e4ca03172e038c5b74fc5ab0e305a7e1cced016233f27e0c0b114e90bce1798d3c9f7b2c240588b12964727e405889ee954319f434392b904e5290654e8aa108622a6a412c68710a9202e5918aa301622ce2121c145048512fe24986ad09c220944058883148212fa342c27523fa1d9c3428c569f77051481a4fb7851a3f62790d0351e423f62193c275064d33063568cc09f67109c0f88047031d3eb61fd81c10d6a51ca237c46f252d35e61fc969897e31ab46bc4a1397e2284c0388a5897e301b40358bf09f571abc3568ca89f3b487c7ce42e787e23ce20fec2e703f915c628485712e193e9e35a84e301c65a027d1c0e31055372608080f11b920dfa5bec5292eea5a8c2bb49758d5a25d2472cb7d11ca2d1a7ced4af0791139e26f84e6908b1b2c4224a7b8c6229ea7cdcdfb2a712afe2078abe97bb18245ee4475806211d2211c12d08453e5e1149764950b00bc5424b3789562cda488c031122122fe28488be899f16b42674f81819e5f7a679c53119e53bce22f978a9657117c5954c5b8352316a614c2291de528862b78c28896b1724510418d831a12d242dc29510b533563ac8cd4966318b45984907a95656c408589069eeb1d042b84e5ba3e212322b8c5710e7e501a4a2c4bb05b225126bbc1071cb5169eb6c8b7901c62ec2291c6b50b4e148a35cc82b26de5f22262c6b50989099e35c82671aed3d262e4874128f53cb635a8f2c97df2fbc415c493105526e6215842d13713cf608085111bf532166429204905713744154f2d89be3cb4a824f398d6a169cad54c918d6a1b046484f2da88217522d1c57d09ba168a795c5bd2b9d308678d8ae88703) (ReplayFast.packedGroup 6 0x346216ac46f03fa07549b88a43151a295c35792ff110e2224432930905aa2a2c3708cf70ef252b416f830d00a6136c91f86e485ab075452b9371151a290c16a89f926ce28da237c1fd03aa4dc40df892f08de1a4439a88150fda224c65096bd15cd224e3f681fd26e211bc34887350162075406f88791a2d1fb60fe9371037e24bc2378691102a1cd40ea88930fda2b94b5e8c9e912707f49b881bf125e11bc34888150e6a07541fd83f510165af45c64815816207549b8840f2ca605dcb8e9421197a594c058910b155235644de8cc28d2311bc0589371147e29dc0df846f07f60fd49f0446f83fa07549b8869108de205444989e11941224e39a80df07f621e44ac8b02902b16142a7966110624bbcb628d6b15b111be39a81d526e24d9c237881519425794663481581be5b1443c883123d23482237d3670b0a07542a79661106220cc41a96c5241a1fec64e8815179a529464b846f1931205610b87f68d2307f40ea93710e6a1a4440a89592d7a5bba40ac5cd1d822792348c5cd03fa07549b881bf125e103c937936707d62dd42e087350b0a1a4451c96cf09ee28fa348c5c10e6a16142e6910b07f61abca4a94d3110a13f44208aad102a5294bcf88930d212ab62c2864928950756aa183fd03524cfc3aa81d493ff3334b298779295a2ba455b8b2b19712786b878ae68fdb4dc43bc94ad1efa2adc3f643f599ee1de426d8d571ef907f60df81fd0dc21de42108c9b081907f655683f513fe33f40fe93d51a4d07f61fc93711b2606fcaa180bf1afe333427d80df05da1abc96381fd110e014c7e287a10fae219408d82dd13c2524a556c3f513fe324c4ff83f525ce4f543cf88312bf234649b89543017e32fcb318d8087eb0fd43709653061a2ab21fac1bf07ea3f0c9b883f5170627fc28185850bae20c441992ef241a153c7878d6b1906347456b4d6b8e6a0e9cb6a83d7199534769e781532f124be464643f5a6e2103c1fa954728410fd64ff954701620fd465e49ff837e27fc2e696530ef235aa4ffd371081e2dd44ff8a8b149e5a6c4fc81bf14864b1c44493091f82103468e4fc1af1228de53c941307d527fe0df8fc1037e551c39a8a4b146e161435789ff0ee222249849551148d2f7e9ea8d2887eb2f7c1fa4d6b96460e449d08a4e96eb4f3454648bd917a35aa3bfd1f70b521dfa5b9c5971a264b825b8cb7316e22dd26b5d1651ad613d46be50ad81aa42b2a10cb2d1af91fb632487eca83f0fc47d3495582fa25543d5446b87ee3e9a1c8c3911ef91056236841508d5504e27b94749a3b0e1c6654d1592f625e4aa78d1c8f134ba468a8788a81f170c27b94d2a70b140c9c2540b9a2a4ba27bec053084935de7be8d770216044476e44e794f2139c5405407871633b2649ccf118ee324aa01c39f070e2e12412c82504e54cb604197089a2701fc6895131a26227f41fb89fe8f4f1e9c99653ffa81e027a9fec3a70722293a579c39315e54fe686282311d9d4fde4f489e513ee27e41f88d5683fb0fdc35781fca7835e7c5d0513187f227fa58dc2271fd52bf658d880a95f72becb418afc9d831ac44f789e9278227e21d7d131075e43c2599c5c30b820b4a58dc3891f8519365968baa80df2c945998b1b00de193476053f5816229da9f0cfc115154f365968a76a2c313dc8b04fc39f862e027e0cfc1141149be06a918382be06f28b0c5c32a3942768b0909d069a460a6cdc5ed03de49ba68ac1612946366a5c6cd271a2a2e321f4cb390d620fa4a6b949ca783170c19d53b7965a345a6cdcd9b24250cce98294f706654ed681886dd206545ce984974897d3085c5f4510da21a45ca30cc1cd0c312d1e5038b46a587134c26a845925854eb604481370282142cb0a53a780e239ea65dccbb2dbd3f167e28b4e98ef5b1463b49ff946e0fec4ff53a3965a2c929d0c9ff0162291a98ec58702d64c749714be98c9a2fa29cfd43918794e76a4d8ad4a15f42bc60e53978d6a534a8f1d49923c6063a9c8c33b16a91ca621987292bc54dfe17f937ea71b17e42ff86bf1bf54e1635794d283fb07f496346c781c61b1a9bfc2ed179d4dde2e784fd0c96552a9b8c7772e9548feb5d923ea6df28dc1c98a42a29f1b2c8a75365aebe04da5edce7b203e044477f406b80d60bfc5ed46c789da1ad4363526f8d4258ca1f4c3e915ed48e652b9381149d47fe2af9238a1171b44845430584460c128bbc22323fd41ee10b9176a0e3087c8384ffb863a3fea13bc27720f5408e2079022934f5ca44d351e5873652a26b0d72323c935566aa8d60a2cb040c8b24fd78a5e49ba701c6091c051d660c095ea84cf1d64133412382463f5a796c37b0636112a726c5c31e5937c61148e4c939b58ac4e64bcb979637c2595c18316551f0e11487c2967b0c4c0c341fd967a07f29b1cc2d26bb4bfc60d43ef87ce0fba291c7350a454d1e9a39380a633314c98c8b68a59f13b469b52b784ea53c2958c3dd25610fbe20c87e707de03fc977859f0b3a4b3a32ed227256e074a2b9c73507e219742cf8572a6a747a41f54f0d84ea3c329a8c4ff09f234aa9a6c23904423fc299cc14520c148e62ae83c52e2e48e2997c0b1165d40262f594ea9ca315f4804435b86b620ea6bbcd771ca1472e03691ca91531cd4454532b81ae4dac0558569244d015e02b805b245106d60d1932b0036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc78f4377a73a2a421a7cdff18550c5618a828b0532406218acfd505263f82189ca690f52331216eceeb1dde0a2c77242dba27a38c48549609144d0b561df8c0484b739fc62b409dafd655c489d405380a64d5416e831505b6014c18982d50582034ca8a9703221606e420e976d033616c40d283d7171a1d3c57e809d275a009c0bd81672eea1ccc58c876d23de220c12d87df076a0cf41db431580a61de4b1d42d5aca60b5216ed6bf00a50b6e2e6805306260b0406995152e065afc88581b9083a5db40cd85b1034a0f5c16a82db05ba0274bcc93ad23e2142c909816702f64a4403e8733026e03641d0831517622ef4b418bac862b05ac6dc8bc6813b0694069976d013a54a409b8141246a146c0f68abc85bb014c18996bf081e0b0420e85cd05aa0f5c069976d061a0b745828b2715d21d3c2e192ff12ce222459793092aa2173c31b8b1d121a17a216ec40f0b9a014c18982d52d7e1074a8a82db061a0f5c06981b9034a5c0c39a8585062a0b7454b916115390b76207805306260b54b5f830d01a606e40d2976d22165c0ca8a82c1069e027416e95292a5a48da1a7c73500a60c4c20e83d701a606e40d285b12eda442cb5f95152f324eb4285921302ce01f424d9365026e0ddc06c92a115f619141d9431582a614c439593ed02ce21b427b93ad16290c369d18b3a85bb2c5c6998afe85b75c0c20642d580a6034c189976d2216545416092e12ef24cdc09b8877028102769b2809d197609cc33e85ed24ce0af20fec8bd14ce29ac7e68a8883ab4e2ca9f41d38b863602038ca1d2cc101beaa38bde80d716746bc405383fa4dc416a806b00de074c0ea85c70dc24d0c67b8779295a0c34029855d0ac615941a7809f00e23b3c5a982332a560ab474541d583a62eec59c933d2b19074e885965324de27645dd89d721d24cf4a7a93bd125233f46bf815b07ae1cf47d3954f1b1101be03582d526e2074c0ea85c70dc24d0c67b96530ef20cdca56830d00a615742b18565069e027c53683a700dd0756207942083a701ac16a81fd03a607542e386e1268633dc3bc94ad061a014c2ae85630aca0d3c04f864927f23b3c156952b151d07560fe82d500d6074c885937103aa4cf4a9594f508de02fc06a873505b60c54665805307ae525444387a10fae0e8435782ed11a623443588abb21d22f0406c86450236520c16e4315874e2bca16dc94f01320e520ead71103a74dc4b29926f03aa4cf4a7a846f277a24a4a1d945302b64c1439a83d705da03640e980530d5e5254443880f0fae501caf682db09f634544e3831511c246e43988be283ab594c1c881d516ee25045548ba9174213eca528d57169d0e4688583911996594c1eb88f911fa2ddc8008aa927824b821c8d65307262e020e9c1d30726323a0e9d65f0726334c1f88d5709f633b2035d10b05aa4dc41c8952b29ea11bc06a806b07ea074c4b289db13ba3604694873d07ee43a42e184f90cda54746c5857b2a9e05746c841d3872254aca7a937105aa11bc03583f501aa4cf488581d307d10fd604c895487d30fd446c83e887eb47842c188312652335a1f4c5cd160a235c5938af70e9e43a42e1866d07d22cbc31b815d2a9d074e16a8503072254ac05f89292876514c17680d91666338a035c06b07162592035d33d07ea0264494889103a6332c3d580d900d622ea1fac7350b0a4cf41fa84a319960f5c9c294950b86222498491e107162bc2251c5030726355c1d383f115d50fd639a8585277a514c1eb8b3327090e5644887aa87230b540fe9371125e0e445bc8bbd072a20c497792c725fe2e140ea8b90872b140c48091e128ea2a9c3c48bb6872317349b8840f072a19340ea839107ea332c1eb84a316da247c54944a38e6a5254444930923c212921fac3f5074e2a4a1fac5031aae0e9c1f88a968723140c0ea87350b0a4d9c599839f19960f5c9c28390872b17349b8840f0c9a0fd439a84a319960f5c25291e110624bbca4a839516d5129639a858515262a742e1938489470e9c1c98a9487eb1cd42c2910b2806332c1eb9001081a054c0b081a90eaa2ccca5a938525c25e7c5b84391aa3a2db216ac3f503fa0b54251933d07ea22bc4598a4f15164bf43bc839113f1128e0fe83f505aa11bc99e937109461b8467b965300a6136c9fe93f689470e2c52543f58b9a442c9b8840f07ea4cf4a9594f516ea035423784a3115e22cc521923914ae29e487486af11121d3c27b930909ce51d407a967307d5128e1fa933d03fa128c90f936f1995128e39a858507ea11bc20793710b9a2dd499e86af09463b049fe8ccb07ae525444493092aa20e2452344a38e6a161420785cd16ea068c99e93bb28a60f5c59994d3071613dc523446f92462b1a1fac1fd26e2283450589fd0b0a1cd41fa8a0125fe2224984955114090fd60fe89fd26e2282c35781d5140a44c4a0742d5a6e228345048a0b13fa1de41fa83d7084107f69b881fd03aa11bc16a869113fe128c6c986e12ca61de4a56830d16762cac6b744a3a6e207f40ea846f05aa1a4425184a50dc233dc3bc94ad061a014c28f93ff274d12964478d2689471abc17683fb01be0754b2993671a4e363c0ce92ff0e9e35fc4418887111213ec2e29689241a1e8443292cb0dc6072425284a30aa2046ca4785368d231a446678c771b011a462a78ca318ee) (ReplayFast.packedGroup 6 0x5b3462043f782de0fdc0bb94a52422109c189816887ef0fdc1d083f7039205bc0b485312bee0b9456243f7839205bc0b485c10a62314c1728c4c87db2a441b7c3a116d107260b7933d07262d745b4836f106648340e483a1152107260b481770b32233c0c9416f839205a42bd85c1287205bc0e4838b16d105be237816e86df47a40b441c982d247a40e48a2302de20c41f68ac32cbe0dba1f6c91502de05a45638c3d16ae52244ac436f98365b145ab41c986de05bc61981690af6554427b883125de4f3ca19878882df147c0e4816f06df4d545c1416f82d215ec2e085270e7a0dbc9aa8c4b27020fb4444951d02de061c5b3436f872605a42bd85c107ee174441892ef2702312c620831f0a2e0dba1fbc39302d2170429384db26aa24cc49a8c65189631d49c0845311060fdc5b38b3d27510fde3a7873d0d210dbe0b48919122e310462293a916b25a6c56289cd06dd072628f839302d2173c39e81c918963104512947f16b20fdc6228509270611cc27c8c4288e705a42bd85c129a61aa4a95847324010fde39e81690af617042768c1d07ee4e5a0e4c6490b9d05be965816f033a072425c88268d2305bc0ce946d190d192670a81688b9f05a461691e910624bbc60d94850e6a30f228fc1690af6170428f8c2d0b9e288c28185d110624bbc9ae45cf8a3e173c0c38b568b9f05a42e087a88a3f147c1c58c4c8a3f1cf41c981690af617049c083ed11125474984850309ee13ac5158c6902d217042988c5d25c62b2c9f38d708727192428f81690b820e4c2e7883125de4d8c96393811839192628f81690b820e4c2e7883710ca20cc906883125de13f42bd93cf02a614e439391fd0d16192434892c70d5e1b7c61e4649835206e439391fd0eaa584a28fc64902d217041c985cf10623c3c28f464982d217041c985cf267a192441b886509fa1b2422f89fb16aa592ca4946498c9205a42e083930b9e20c497781870da22da43c4933f18a631323c4cc3d258e30aa368c1690b820b7c18c837b26ee1abc615464982d217041c985cf106e21940c386d1083a0b7c9c786af0c911b460b485c10726173c39a883125de0f5ca4a869087271b449aa87d707420e4c3eb878902d217042988a912a8e0ddc1728ac287271f5c3c486d1081e05a42bd85c103464bdc3ef89e3158613fc2e8883125de4e041c98ac51e5a0ffc20e47df87421f5e3eb878902d2170451a8ad500da1f7c5b48c53263a5b2c62647df83464bdc1c48c3c8faf4d5436847a9a8ee05a23c4c6d126aa1e240b485c10f524c0c41896c50a3d1ea651a81692dee28aa3c4c7890f52068c97b818714460e2c51a47a9a6aa27ea3c4c78916d21e24bfd878902d2170427f840f0f524cfc796839f16d11ea60b48b5927222da23c4c10322c51b56239952a8da305a4368815327d231b2368c1690af617049e78c4b0da22d9c9a389648da34f3c6258c5302d305a463f86d50da2061c51846d18f121ea456886d118921f5c99e8b652d7a1cd463f47d7987220e43d4c1031c7e458c5b246d18da230e41c58c7e8da31b4456887890206550c1fe81a90eaa4f3c1e4815f2dd51e26b488c7e8da3060c3688c7f12622b1c36acb65016231aa368cad10d8f0e6422546b1875210322cdd6970ab347d42ac44c589da161cba3937c86e313b41f286c70b3a166c644855514bd03b607685e881e303c40b48c7881e303c43588b6325ca30dc1b8838508950dc607886b12a262d8a078c6b116c603c4623411f9666174a078c0f1030e0faa078c0f1159e1ac45b1811f08964cf41c48c36823f047c1ec8c24823f03c4567811f0fd24c248ee82d2823f0f34ad48c2481e31ac45b1943b277a05cc06c83d7098a112c07883eb023e31841b88c7109da1b4436a84192f6a555a36ac4c5079a112a368c7e70fd2202498495c686e316643588b6302e650ec496892b283a03cc1b8411f898a112c07883eb0d622d8ca1d80d9125a24acad184ff107a1e8c3688c71283a03cc61292e1288e047a368c0f107d6131422595a310624bbc40486b116c650ec06c8f17184903c63588b6328760364496892b2dfa03c463082d316662fbc63844c58d622d8c0b9933d186e4e04443880f098a3184bda86d0898b24ac49686b116c6061c1f589292876131493b8c708d6331f435883eb2a8e30dca468959159e1b5422583a306f6529463095a310625b1461246d58d620faca46963d18e217244ac8acf2a8e30dc3728c47279e550c1fe875502be375c9b546b1a91a021459982d30e6a16149aa8c7b0d6213dca8e8c468d6302143588c370daa550a372cb3318a51ac64ac8acf0e6a16142e693570d622ccc62f86e48dab1b545b18b3305a65a6c1fc873d159e1ac463884df0dca161463e46e5a9a64d544d446d585a60334068892d12564cf48748c25186e03c43368c708d631ac463e46d1870e0dea358c92d12560e7c1bd944902be056c07597c3019a2af45d343b585be0ed41db469182fa19265aa851f85fa30aa273c95b04f20a4c89244a5ae4e129486582872101129613f82992249128e0f194ae87eb380471982351b3d0fa61f4914b22a61b348aa43e987d21b5c368915887d3453c8a643b7a37a1b5436d91cc876b1b4c36e91c2876705840dd416382ee058a1d3c5f51e92127a1cac39505320a5c77c43959dca0a747f043919e02)) (q (ReplayFast.packedGroup 6 0x7d412e850d1169097604c81c3125d07d60fa89230386097448188ed11ea23a4b0888fc84bb02640e182bb0386097422542bb89b622d212ecb3303ea248c629896d12ee0bf497588310d520ffc90241f58132248c0e18013004a008400d80532c1e035e02980130bfe00842f880d703ea0fb435341f580a6004c2f882b906f60c6c0fa40998582248c0e18101002602646b8825d2b76112c59982bb010a314c4c142bb9666070c48188ed11d223c4477953d0e9e0f74b73425d84ba23fc3be425d924617fc0108f3d04e61bac37c830301e2004c2f882ba8133248c0e181010bfe00841bf8f3d2d5e026413985cf04ba1bac37c8f29060603c212ec4092ca2402c82180f104ba061a1bfc5ff0be223fc3be837f0d4e5b44a8a437f9246004c012802100363734078960f2671070e6e481c311660dfc1cd889e86ff068c009802100a6537a0e1c5b500a658b43a48923020217fc2fc952b017e10b427396af06fe0b7c156842b0942026435f938d09b614ac4ee897f11aa27044d683d90e6a070c8e5452b885214ac4e889c3104626d2295d4e1074a2322250c9230c06165c4088a2c885726944ca898f133a46a44c5437f8b6a014c21681012d5e22ac80f842d02025abc2da938d09b60dfc06c8053115654ac05f962d0e921724295842b0bb2252c9de817307ae15dc399907f03861282216d52b017e16d449185ff00420264139854b00a619241748923020210b421593150d221df4410897b114625ca2a5c5b500a617542a5877c8d230ba4491900d0c06009419c4649ac5a1d2449189a512da26644c7873507e2161459996fe8bab54ac2da82b12c921da22e7c9a512da26645998b208b6b004c01080d72a55152e38786f91bf5147e98f84a489cf04045e185072719112e49d89d887db0404216842b07d910eeb728b8287ff03644dc43f988c23aea1fbc29921190fb645a889709b21bb437d805301e2004c2f8926b124d0c6e18d892e86f717fc010826f03150ae649e82b901e10dde7ed827f1ffd0d3e273895b21e20a1c8ae42fd9666175215dd26b18ad070e43f879e83170aec4c880f0830f061c5b683e71929061e1fd83e5170d05be21785370a6a054c39381b7037a58649c44169aefe06f2078c2fd02d2061c1a7816f01e2070c0b082fd15aa0ddc225818702d25a6c61e818b02ca06a4aa1875507fa4cfcb9c83c886ef05bc07881c302c20fdc17ed69106ee05a40c3858502de03c40e1816502c2062c1d0835113c60dec3bb8ad32cc220c4b6282fc86f70c2c7f34377838640ec3bb8377038605bc07890390a8640bca748fd90e6a05840b483a12b322b4c938843b0b8621d21bbc7270e8a3314b619032838705bc07881c329e64f142a58d5b0379070e9e7816f01e206dc0de81a524ae45a49c44187830e05bc078851f152215240b08dc7279e1cb49b3973a8317061c0c588dd02de03c40e18a9106df54b4bdc41c3830e0dbc0c5c1c302d2062c1a7cc4d2c1a31ba0c5c1690316070c0c3970f215e25620c5c1c3030e05a40c583770b862b2a0c5c18b036e05bc07885490386062c0d28dc72e55070e9e7818b82de03c40b0818b07da05a40e18ac32a8e2b520e1c16f01e20ffc0b0818b117217a400a83ed069e05740b28ad52b3202141bd831900f6081c55e8ac1084a04fcae68fa883170fb41fc83ff069e05bc078815302d2161c0b58db92d3a1e940c5888900d21dbc35489b90bd205a44ac816b2d36161c0b780f107320e74225837b063204fc26d85d7106203fc0e1859f0b6a36f42b08759273d16d6bb58c3c87db05bc0788161030e0fb228fc18706dd0fe60c383f90a3e2efc225451f830e05bc078816107f22a442da851f1c0916d60c397b307f30f9c1f983f907f6112c60e816f01e205845608c1b0a3f5b349d5447383523dea1ffc18703ca078c46e83ff07e60f5c28f434f830e0d3c1eb847303ca078c46e83f30a3f0f0c48b447381b205bc078815d02ca05840c381690a3e11cc0c3816907ce5a6c1f983fb089642bc60d81a926664cfa28fc18729162a421a7c0d902de03c40ae816502c205a41ff834f11722b040758acd1c9a2b2a1a7c34f02de03c40b2815d01b2061c0b4847391be2d540758b611c9a2d7a1a7c1690b0e05bc078816502ba0364b4589591b725a7407f888910621dbc2eb86a909b637ec075834e87ff05bc0788161030e05a445b88dd12b224da0c3c1870a3e112c1ff847307362b5228fc3ff02de03c40b49453267a22e44f18ac3158e1cf45628ac1290a222498495f915950ffe0d186c7267a147c9e783ff158e508c01092230b69147e363933d0a3e0e24616451f8d8e4cf42e7851f02d2161c3a783891446306c1f886491862568c41892ef26be30f2324c16f01e214a42c894a30c9220c497795ab0eda1dbc61a87330d52114c355464982d25b8461945cf8712245228fc389122512e62c2965c88e705bca2980f0884f052ca5b416f884e12e428f816f030e28d20b7c51f02de112c239816923d220f43f58c2b079a3c6a28fc47302de112cb088168897305bc225847302d2170498c4473989a05bcb48442782d24f3c3aa96b506250fde1cc8ad487272abc8e291fc83931704b7d8c0882df0fdc0e4839302d215ec2e0816f1452174c41896c5183d05be1fb839318ce0fdc0e4816f072605a41cf95f706f6) (q (ReplayFast.packedGroup 6 0x56cbe5943725c25efc335856104de019c136837d06ea495ca7181e921923a048508f6b00e6427a136c2110bd617dc3988a2c839b085c029826d2ad610ac13681330032273413681cd07224d5402980f107a20f1c137c42b094a014c24f89491b2a106c62d426d839a0e449aa805301e209b413783d12a860f1e5f48d110c9634a2137c4a5031e590c90e8cc484db085c029916c839b10ac9aa821700a603c492284e703624afc14d41b1a6aa085c3359357083e07342158053248a1294078841b031e475c276899104da09bc0d88de7078d13b62158053248a1d8466244e7a6aa085c335842b003204cc4e64391894a10ac1c884a500a603c4273827f053208c4765884f1d2d139e02982171f663f7a1c8c21700a603c47d98d951d920e44142829720f237e47c144a588564d5410b805309ce36342768a7f094913b627380910856085cbc343919e6e3c2c6d88db304fe3e0c1c844e780a603c4215812f069a10ac0299564894b57bc65944a1842e55a45e5849fa7f208cc9b4442b842e014c7d9842a88d70a1c873442b883a4d5410b805301e211ac15b8e3b015e09bc2f685f50cca201c10883fd085511ae9aa84250ec2107402994b70f5a538c543444b976602c46c7442d8e86420a0facdaf03e910ae029825b01e10e1e1c3839f19c90ffe029888101e10fce22f866687b3595c55f8bfc867f380419f8e1a872b004c9f191e686f7014c1c180f08503106c02980f105020e5214dc29b21563c4414e90ca85370dec14d91a086f70a641bd439588360b7c02980f11e46420414b97c0870740ec7f3827f20150dee14b8f4c869b0e54790434b88ca1f0a18dc64d17790b2e18d82cb0696138c2768d7c86974a1418dca7d063613ac2778a74863729f453885031ae50b2e6c386bd09f235d207bc6a301e1006607b82cb13420b2c07b83ff059603dc00c834b063615243958992869718140ef85f303ca0fca18dc1df03ca15244c9831b17910a067f382811dfd0c6e1a5902885a3536c07840f781ee0f340ef81e5137d03de195839b1301008e0bf838280330b2c1ec831b069a0dec011832b0031007e383818a803323ac2048019010a268200cc94311d6078c0ef801f03c2079400c889d01ee037c1688f6d068a3dfa011c02329ea004448d837f05961dd44d0842b2876261cb3497b088570b2c1ffc3a111850f6618d834d06f60f6416f83ff12020cac1f688e687ff0e641ff4429879a0e021ffc3ff11ae02c446543ff8c0a077c2f981e5296e0fcea7981610e610fb61e692a287b3077c0f283d9196e52da1ecc023002253d448d81a30b8e077c0f283d9114a1d6ca5b43d9a48e514c300801f093e132c913817f2e450dfea95812502664a3a1bdc1e303ca0f5c1e182cb06f625ac1f8894286f7078c0f283d707860f941ee893e869b0b2c1bd899686370c6c0f181df06fe0adc165899703c6079419b81b3296625e41e683ed0ec20d341ec80f105c2253a1ecc1e303be0f621f6c1e303be359489f80f107b3536cafa89d30602229a1d8c9470bb90c6e0ef81e3056e0cdc1bf81b306360ec21a6c1df03ca44a4841834d22790ec60ef81e5296d0dfe0ef81e3056e0dfc3b08e5286ff077c0f28fb486f70e6c4eb433783c6077cbb694ed01e10c6e0118011036e1d8448d42b7856e315c07842cb8596077c0f2833708360c6c1a8833d21350cde02980f103c6077c62b8d6503be0794bb3432b8eaa596218dc1df03ca5e82165c1e303ca0f0c165832b06360cdc4bc432b8eee014c07881e303ca0cac1e889f28657078c0f283c306f61ddc02980f103c6077c884832b09490dee0f181e507864d5444c805301e2077c008801f06f60dfca5d89711e0a03041a28f0086ff1ddc02980f103c6077c252437b83c607941e1805301e2077c0f0828704fe0cac858937320d90cae9aa889900a603c40ef8011003e52ec4b894f109f21c1cac242cb83c607941e1805301e20c6c165832b050e09fc19e837a866f18140ef8023002217cc0f28779066e246c479437b80a6077c0f2847d21290cae4be860103c6077c2fd81e50d7e24fc357907d068a43da165c1e303ca0f0c4be86010bf61afc49f82cb0d5e4412165c1e303ca0f0c4be860103c217ec35f893f0d5e460416590de8637014c07881e303be07941e8831b0656423c14190f52ece27ca195c31b00a603c41e881e303ca0f0c0ef83b106b10c6e02980f107a2078c0ef81e521e60cfc8394303a21603c217ec0132686159467b80532a564f947f440d381a603c2160c73d08d50aeea8a80f084bb004c0f1949083eb557c0f880430571070e42c927506e90406009859901225efa06bc1a7266902662cb85dd037a04c40c74025802606e40de815f2425008612b96c3049d006e3bb96368027004c01280210036248c0fa809900a6583c080935501ad04062f880130132014c935801b004a248c010960f01e217fc3538880813307d40e1809908525624491810112da231cb8788ec83eb04040e18099085256240fa83a1118d07d6029952b1b925e0a0e1c39b0203026421481c313b2040419589a483870264214958911b2070c1cc89a483870264214958911b2161c49189830e9e07d44b4933d12060fccb1f969d106222242eb81c30edd07d604c84292b120e2446c41c389b61aa46fd4101866e02660e181010132) (ReplayFast.packedGroup 6 0x239e13a8de4835f09d40d748e584ea3fea46fc27520dd099e13380f091bb3cac07845f98bf203c246ccecd01e1235669c80f091a709d45e248d19e0603c2467c9cb01e10c2e13a830a919309d463948c784ea29fa45ec2751ab522e613a8c3a916f09d46de48b584ea4942459c2752c110bbe13a82ee915709d490d48a784ea5ae2451c2751f41227e13a92bc913309d4a17489784ea3fa2449d37901e1224613a9244911f09d4628487f84ea309a43bc2752e2d21d6bb980f090db5b7c078483984ea3162414c27518b5209e13a9780904709d4b5a4821a38e03c240dc2752ac1205613a94e288fb09d423e481184ea5baa2b0c56101e1201e13a96aa900757d407847ed84ea2d6a3f4c2751c191f7e13a960e8faf09d49fd47cb84ea49323d5c2752abd1ea613a94e88f4b09d4a08478984ea4efa3bcc27523b11b8613a92548d7b09d492746a584ea492a350c275244507c60f880f08d3b1a7407842b3856603c2157c2af01e107b60f680f08d3709d493542a7854e03c2156c2ad01e10ac615880f085570aac07840d581aa03c2154c2a901e10a8615080f0854b0a9407842a3854603c2134c26901e1033e06780f0864309d4190432384ea0c8a192c275064909ae13a826a8abb1a6c0784317862e03c2188c31101e10af615e80f08a471a9407841ef83de03c2250c6a101e10ad615a80f0878b09d41e2430f861e03c2248d35919dd03b60768b9c83ab0754078437f892216e49bd84b285b71cd40c240eb81d63e6a04cc099151a14f49fa8a0b01da27dc1d08a8c81db0c6c9ba40998a7a0bf4039d23100e6354c4ed8d6f1b0202640dc9543037a066c69481530e9e0e6459d97a702d2143c6c88d8b0a4e171441440999aa602fc6c092311ade276c04c8d9102d20e6459d40998b8a10c41cc8b3b2f4e026426d850f02a6362c94b93ef241501ce042807306361284b76952b2e0603c41bf81a329ea313c06b92310b8e006480280ed0c9a0f4c1e2814b2966148c395855d05b6532c8cf455da9d21af2291cd6705a6331c2918d828943021418d8aa5074a2e720c2c4dd086217142938e5124161ffc401934f1036061494b4073810a48c4aae8073094229b45d194f9175501ce96f85e10aca01cca9544a1aaba2ed44e785e1094254aa17ec53d024e014c07885c72ca61de49a194ad0aba504417e8a8d167635bc0368b2b1cf6490c37086a3048e0e0a17ec53d024e1de49a185650b8e014c2ae94110eda0bf45c7876f8162345a17ec53d024e4d0c2b2876d2ca60bf495a476d80a63fa217ec53d0e6a5af4b29801905fa1d1655283a1177914f629e8d7d081e2cb46c9453d9a9e0e6c6c9453ba986213ca5945398a7a52c429d431b86364ef41eb943b0dbe1b546a9899b28a61d146a597a30afe1cac6848caf0efa09b43a794f52f4e1cd49af8a6302a6057c0ad84db110618149068d45255614e23a2c6df06361b54b798d528dab50ec02980210da90c6e36f8b9d06361de45dc431b8dbe173418d464b80320e420b4c5492b12058432581688e875beca3246df8dbe0e6c5de43c983524f3c3aa954307924d2442794c323f91c961c28b828dbf103ca1d80190efa53d4a9585970da3057c0ad860524f650fa136c01904d91b1e2718fa70aaa32220d6c1ad004d1afebf38dca8d7b1d8415b951704e107d613a81f48d57014c6f246a79dd60a4c77c46a3a43637a2333c6a30cce454a351c27905264472348c0532502557cab5866ba71206e2333c28721d5199693f87ca862b0c5481a8fd9051e403a009c01316e5193600997d081db004c076464b8026502a324c0132159181e0098ab283ab004c0ea44a38026128a302c0132a9d15c600985708c07004c39245ff8026441a2fdc01321d1075e00981d68bf3004c7ce45f580263dd22f8c013270d17a600997be81d7004c07545d780264f8a2eac013299103a600980e88b9f004c51045538026154a2dac0132cf5126e009849a8ac3004c58c454b80261eaa295c013286d13b6009967282f7004c0bd44e78026566a059c0130165129600985e8891f004c24744a180264f92215c0132899107600993b2878f004c9c5439180264b82106c01304190df600992608627004c909426f802648820f8c01323d907a60098606804f004c0134127a6b6171c02980f126861de42ae94112cf206f40dc85bd2642593ca749251013901ce0939226804300840098073063210749aa808f12be5ddca24805302be4bcc06b840d2f7e1d540d4855f2b8a46aa010c0730632023ca24805300425ddc10381018026035c970407380a64f9c0f8965300320dbc0808073182a0c4c60b41018032035c9f381012ca607a400c836f26aa01cc02980f104de304c6088c0117ce2f5c27e91ac84df594c0399355081e2cfcb29807300320dbca9e81e904de300c5e885c10d5e0fec39a94d309ee2ffa137d65300e607a40df8fc50e56170450341e9871600641b7935500e607a41368b4d16a22d3c5a085c10e564d5c5a3426d80265d620f4c013071600641b7935500e648c497e88e5169a2d448d48b48839b1ebc66294c314d106c60d890c104fe44720d8c299050e41e2039c073039a12949aa821700a603c47d984a1036207a48db40738026073400c84a508564d5410b818300a603c409281332ad640ec20d907f031e010406697b9139a)))) (q (q (ReplayFast.packedGroup 6 0x4a5a0e8c77507324d1408d95bb0b9a2c8a0dace3b057906866408184833f5b1465c41858eea046e0d0811b29ea54ac020955d25be52e4add8565244e03644778185033e06d41d282d31652139441589ab15fd06d6aae819f030a2f0cadd81a102360e9458b419f833e068408d94f52a56010496f8565244e23bc0c295bb178606d41d28b14836b068c96f856503a20f5c2bc94f502a603dc41087690e921c9c8a0419fa5be1594a7a952b0082489c4778bc32b7606d4aae8443033e53e40d192df0aca07441eb922701b2178426d95bb2972562c58f844d10421d249f58ade833f0614add81a10236067c1d289ee833f4b7c2b2922701b253d40a99297102e2024977882b030a53d4a95804125be159491388ef2972068408d84e52c82294a0c2d4f52a56010496f8565244e23bc06c8bc32b7606d42f084db0af252e4aae80bf02a610cc0cf843514f227e454088ad116210c40c28469095a33fca35871b107d067e5e194b92a5602fcaae95bb25be159491380d90866149ca7a804111de178426d857902a61b246ae8a6f135e26cc6b185c5092603dc27288210ed2067c6884435886a562c5934435a52e205c404882b165e01b4779443387d62cd46b482d30d7236120d0c0530ef6225444b411baa5602fc5e182db023634d469f877526ea5abcaae8b131a8e44ac6a6411b83421cd416d94f52a56010405f8bc303461dd42ef93752d5e55742b2857912062c341698d411a5e489c0e8806d089a124c06c88ef07ae130407b8821101a204c40787490ff61e8c443846d02361dcc3228f18834315fc29382db29ea54ac02080bf02a62f0c364865f1a5626244c285c50eea177cb5785e10aca34b426d92270926036447780f709ca20843b48d01033f1d24393847f28d6469440b843508662024a2b8d0f2a06067c0d084510d66002442b868e8cbf1dd4add873505b653d4a95804102a62f0c0d192df0bc252e42b284db244e074447783d7115234dc48692970cbe4b6407b8821102e2fd4322874925de0c44a5048a983464b7c2b281d107ae54ac2f084db29ea02fc0a9891309ca340c4548ca692271cd42e29297086212ba16dd52b017e2f0c52d8a6514b216243ba93752d5e55744f58a5d05b60faa486cd2d00da2c2a3b8cdcb0ee209e41438e128ee3382c13e8e208ab30fec35a85590ee1240e6bd8d2e90370ae440d94ec915748548ba8a928f8f11842338e9304fe3a123b7ca1318191b5636a8def1bfa0a4c6f946d58daa0a2c14c8e128dab38841478e0a820f041c36a8ed5022a3d5a36ac10f2b05112e56490151ebe042c73842fd85fa39c436a844b1ca910ee06a81ed05790bf617e843a85bb1dbc16e82911f6d1dbe16e900f052e3f5222cc4590cae505a10cce631cce0864730472591560aa2390c24d02520ca236fc0ab00be009a36ac6d519ce39c236acce71c8113262648a4c87b341ec1ec455fa62215361cd89f88a7740c477a82971fb914b607f88310f62203cb63854d03f514963e38dd889cf08ac752444b821e042472342fd821a0bf221dcedb022e3b5a212ca5107e228ea0c3d2b1030d10860af8391246617a2207c72106e9103633287b687fb157c2b78190820f405477a81071ebd0fa61f48a6109f614f21f4c4f909ee298a1dbc53d260e34f21daca7304a90e061c2839b17090cfe22582d2864b161c9c9431b82a2009a186c6090c5e08a432842fd99ce3b6c0828f2685e7175c0e7428187d20ed436c83b684eb182c2328df082034b44af1408b82022cec57a933d154a022c58882fd0b9a0c32045cb3b081e022c04289f6811706fc04592b483a753d4a95817f244e05740b280ab24520184013410196220e6c59d408b95ce31dc592407380e601bc04589f7010a2cea045c0730732298c0428d5280e701cc207806f0b9a0c340b5808b18a64f0c0e9408ba76e34a2039c06f081e173403996cd061a0e841ce8c1880e717345ba406f80e6014c17e806f2f12597c3aa93cf2a86208c0458b8307fa32d40578053198a545c34b408b81160e2c5de408baa8e51fc6c8406f80e60bf4045831b020201bc5c1410180e64d9cb29802105fa014c3fb94a50a4a299c81883d10201064e0e1881506e9022e03980210032014c0c99367084210944648325050209d40458a8710b24cc2045c18f011601fc215428180a60c2c98f918284eb014c7da90cd067e0ffc13a82808327064c03942758c3e1d7c398852d04e9064e21086d5081903b60b9889680e7139c03985cd05e603b2039c43b0dbe139c2e6859701320064392817700e614ec1e681930fee004c1c082f5060514ee2e6876f1a5101ce00c84e700e6171c3aa93cf2a86057c29d8303072e0e6c0098c188a770f4c6e9886889cf1df421d4101adf6348203cc079020110eeadd95e90a7a24041cd8903263658c429d832b035236045de85c32df636442738a8d26ce13e421d490387360f3469449019a7a2cb46a9453ba5ca06a4a7a853b2a5509d613a94268d4709d4351427184ea09c247fc275207d23f613a8de6831309d40c4426184ea4caa078c26101e1096e13a825a91f3343407846498c9203c216ac27505a9181e30380f08947128c07848f59b3603c2478d23501e1014e02980f091df09d49a548ed84ea47fa379c2750de507ce13a81f28c07180c078486b84ea21aa474c2751b59) (ReplayFast.packedGroup 6 0x5d8221ac42502be069c9c48013251510962cb85c7037a06dcb509451031e1a3c45f43e983be078c15b40e98c9e3c9a00ec01d07d622740b49310803b007453091e9106648342bd85c10f2229440d48a6525da4be200ec5cd01d2007216dc00b02ca1dda0e7c3fb086903a616d8a60803b4c448bd889d14b600742e684252f4e4b5c52e850701d100765328a630e6a29841f4801d0b861614aa88a0310665b3c90681ce803b5e8c00e41cf94a206a49e792e902a6073a212c5cd084a298c16dc2db25ad10962e68a5b25ae05fc9729227084a5b0453247918752298462993471406007452241cf87d64be4532401d803a29440d18a61113a05fc2128a3b039e1d3c3c8860514ba259c52d401d803a005c0d1889d036e0e449884791a32254aa3bbc1bd036e54bc1894773a19e1a8c2788a1a8edf1dd43b4476d83a21dba398c04311dd1a969b387308d47300c50a8bfe8d233acc40e829904fe3a622b9cf6902123bfa2b3c0452e711536850870f215515065078772898f58c4351438ba3fa1ea45574387870e0e5c1cd838517c90e1e1c38bfd07162f82237c4f902421e8441b95f887ff4d44703430986122fe21e7c00f10fd03062328849109a1fbc3c88c230182475214bc28520150a36352828d05220a5c6f74193901e131a0bec09f01fa3f243b78e56803715344f5890302fa1ddc40a801b0d222324ab9819307fd05f61e789f90b0a1cd4045817d13be27941fd949511124c24aa889ee879f05f459142e18efa37ac6f687a482fb27940be89e9079e11cc23789eb122a172c48183e505c223d441488390116159c7158e0f0df21c3c2688e290d6a27c21e7c17d13d211bc4f58403122505f60be89f5122a27ac9a185650ed905f61e789eb05ca240c1e789eb111a154ca9583a9116605f4a7a83ff0d221ea400d87690116003c2a089ee879f27e448183cf0ae62792481c0530abd23d648189e7265223d248ac9f503a20264481891393ce0e3c4fc49038d924b9470889e907da27e247ac831078227ba46ec055004d22fe8f5831289bb05dc26e93da902b0b94b1841f992c20ab40fc8961008614a4297895f02ce205245ac249064522b645e82ac8d571aac71b481b819e009a40ac5b7036d1aae1498e168d4b1a9414642e5902a19f417286aa902b014c40a82e510360b940de4815801e0b9402981bd102a1ea4816481585ca22b2352cda905163692327d135052e4212213c4270f59107e3af88a488371224b0c886f08ae129218fce8704fe3a5a18cd4cb1c450b9642780210327213ca65837a824f08ec3274021801e5d84029400f8326049c18c8021063e003c20d80530d4a04bc0998125102a20e447e909311661f6442792c3083e47f41e493cf03660b9490e8947114a4e546ca8d55181e38ba40ac41b08e6003c0c9831f116a0ffc0298815145922d600780530ec22202165c2cb1129064e0c986a5116a014c00781b311021d843d6419388361a9445a847300a61ddc00781932ece22020c9c193036d22d63b88052915b027402946a580a6003c352809c891f5434302848e8d4b22c4029468588ca308c0188ede86f33b2c75882871d2d003e007824390ea33ec029400f8d2208f4456841b00a61a1400793cf0d4a090a007c691063222b40298379003a003c7f18ee886f3014c348823d08360de434288ad279e0ce42f7888f1dd11a16348823d048e106c02987a9008e1a141bc92630296517c3c6930b02cd1a16456841b00a622d434283c2916b106c45680530d2208f49828242915b014c45688b18372550c0d3826a915b1f64454c5ed111d225e50c853d181613ec50d4895a00640c413f8fdc90eb011c02181bc90af42ec14c91ba907f3f7482882992061207e8a8881f050e0a6483b481fa23209fc85e481d9cfa0a1c74448059e8e0a1488c47fd837a06e401d83128ef70b2c6ee4773a242467413f90c68ee322cc0d4852c8e7f0c4c0dc42d790720eec36f41b183620b5a00fc01f0be11c6e1438f4c8dbf20e443b92b904d51aee2de86b9813a22d41a641f5aa86069c0fa46b38cfa17e2347c0390082063a342c7790bde475a32fc8d3001a207a2cec8fd0ec907d60fa92b6898b1ad4262449187f65b1441895590b3e1674248435b8ec60d6c3b445b5a076418414c8fe68b6702bc34b4571817654dc15b45578d7e532c3b8452d836e06e40208810838f124c26f83e301ca14b40e3946f0aae5aca26ec8bf0a521644b868f490e7e15c42da92a88783170c52a43a78b660e9a16ac3c105a90b1618888f4844b08941624369ab2e0ada13ac03104e9089e1138368895b137425643ed87ba0fb2301c1e10dbd099e2ae82668bf31a5c02945f1a9da0ad22cdc1e50e3e07a22bfc3130b7d06be05a81ae8ab30894835450d8d0a21d2260c5230c0511b602988dc88b352fc2fc4451903a1ff440e8805102e202421885c525320414415443581ca1ad42cd44338d7611621adc7510be107461ad87750bb656ec9a2811b03a20e6454d41d18eea55741ad87752b7607449a2811b0bb60e6451e8a9d160229048d9850d153e10cc3aa8a9705ce2a4a219c8210eca0bd4383914886b70e643ba85db268a046cadd843329720d6a219c5cd1f950d6e3ba955d0eea176cadd85cd16020d6c97d8b3486b71dd4add81d129f22c9c58f873501c2156456f42bd86b6)) (q (ReplayFast.packedGroup 6 0x67e0cf839b0d522e92170c19f001e00643be8deb1bda06a4b18931b2a860b8466a92e90c3e4024155859a8f5300640794743874a022a354c6a9073635ba354c00f07ce21ec3be931b2c62187c35493611aba0f044188f0f19711aa600c839b070a408c5378ce9060207242fb83ef1ad20f4c30345458b8213561f2857b05d21d0a079d43b283a53d40798390871b1ea418a419f873621ec4d881a9071a2e94446819f14de0dbc6b491e925d620c4354920501b2135443b86b519711356288887309aa116c2a281b6833f21fc0cf8830911b003c91e438d911a2c741c692e519d12236bd1838519d121feafc8d5c90f7003c698839b1ad9206e06a881a864f003c1934877801e34b41cd8d628d7b1bf437f86bc909b3ab42558e48907306a4ab3459b8b3609ba216ce3106be0d8421682911dc11af68c68eb708c646520fbc87503ed075e0d181d686370c4c18d449d801e127427c92ce8647003c19144058956101235dc00f1c791aae1e983ee870f003c1c3467baa12380a252c59109490e0e3828382880b014433d43f7834654ac0db959f061701042fd4289801e1012029c90b06c24fa2023c9bb0511003e00780470d76014a172c8b12ae50a261728289061642aa144c2892ea50b9689f828922b9090e46d97dc808f090c35e8047001e014c17283f705ae1aac71243f79c32389c1498e3885cb090c023800f07ed011e02382e5001e22b498d47dd816a21ea3cdcf4d1f2a041476846bd85ca011c029847306f702bc454869685cb011c02982e507150c2e1479034808f014c00788c9001e0dec029800f0616010c02392250d7a25722f2c79b0bca3a9a3cdc28705263a3a392c5b10e351a963b387a903750fde1a7805285130a4c1fb4285850a0a2234ed18f222e09fc85d46438c86444c13f90b88c870a64143907486630cc400e45f78bd617dc352445d88ba15dc03186428d0b1be4361435786ae0d4c850467b84521a12112c10f0449180683490df21b618047894679a14e464c8cc8f971d6918063388f98897734fc1d08b088777004c04540e7834a009a000d2b30fa21e6c05284bb0212030c00080e6839702d40e583bb1049146e1d492568837117cad643b18fd20a9a183c3990115031693487850e4a4a42002c2c7018a0c1c002894d0fb903a6ab780e905160a447844319803207a2165c69d03fa0b9434c83270cfa5d8434e41fd8cfa1a740758133063103ae33d867901d60b2ca6581fc859706cc1d841fd83fa03ac2fe85ed248e23ca0fec6790cf603ac2fe9249076103ae33d869d0cee19f434c85ed01d6517444782cb0d3a17b444781fd036617f492494f283fb1a6434e867b01d617b44478601139a40140688679019a20e4172867d128e06dc93c9607025e106c243921d0ec6544487d40eba996180434c86770cf219ec2f6869d0cfa146c7eb889501d603440fe40eb9aaa03ac0fe451b8b8e172428d8d55111e37da41cc56b1fae47c23b9d0bf232a09fc88d46a38ee61a8c50b84ff181520a67c58f78903b044c5ee4807815e010c403869b917a47f22d9c0430d3617b42d99760894b12940ae8015262d205640a888123fa22ca1a3d7db068d20560c591fd10ee1d9a38dc5b703521b7a106c2b7015e0832142c285224a0a747914285850a1c6a1fec52928aa4b6c1fe85930a5615da408c5932a5e173a402c4fb09f214f23f7c465223d1ebe22f92d48f4b00e405588dc829f04bc19040b98172053a3d0c8b5055d1e46a1888868e4b158ca31451f8a3e004a390c30309da1dda359c1bd224e06e228fc6b300a6147c447800f0d770b942da46b3801e56ec802851f00a6171c0de81b92a861de435d451f85ca17b4029800f2aba593cb1881b904e2147a353c7070e0a502230cd20f100a0a741438f1c8bf342d473843f987f23ae423391a687f3118c1fc42dd8e5a1cbc0f4402185ba00822f2c2791d3100868cf802122b50b768cf829304f2448a010c28721dd003e16e8021015e003c02986b3062a010c2f285f885bb003c02997b700a6003c14a861905b9193e6d08dcf0522374a30cc1b92a86069c3924295852a40d480c82911df10a5614a829d0d4d0a5680782951ddd17962f6869a8b3f0a446e84597807a33ea2afc21f145d155e2ab8e5f022a390a2abc11702223b8a262c6730ab112769418d3a886b038c26244259ec23d943658f6286930d242f2440f8dea1c82035d6e50b3e01aa1f8c6050bf50d2692e800286735b2400e43318732157a0a7c14f04e50ad601a860f0956497a106cdf50daa0f120e6cadb07e22be20c6c1a7093a229203cc2b5154206d203bd09d00ee42cc1a4909080ef0d7c1a29170804b00bc03b95b680270064012842502b6057c01380130b2e177c03c8327060500962cb80190026109403c95bb2f4e344c91740138b2e177cadd85c702d210940af8079031a1d843ad802506720c0c0098619039900962cb8025036a344c8f141cdab7606343ad876102d21094a8b859700f2056c0af85df00de171c2e783390606004cb8f88cf0fee07341ef87af07720cc4470820c867320442ab886886670d541a19128831b10942cb85df086a1a3c0c6864f2a850636212815b0b2e171c199840f067226dc991818d0bde10847c081b88d1f47f40e1464fa996331221ac425296e10d40dc94cb23fa1fdc0098303015e) (q (ReplayFast.packedGroup 6 0x3ff406a863511b63f649e3902f03b21edcabe9601206e19947f6401d878a22e48078dd30036027c37e801d1eb2043cb109030803b1bf401c801d2e85027e11783c504ee004c04f86bd0a3e07fa117c3c504ee40bc46d8fd92066183445c900f045e117c4c280cf087207643e0882f2bb640dc26487610a6513263758dd51ba60f1444b84c90eba516a44bd0312832225a4c2c8b911d2090a13bd0330072236c7ec88b9201e006c815895724e6117c23d8ffd20624ed413b810f1fda3d640f081692e850f161e280d3048626144278314930b034c0688e828487090c71147f18c1e129c3f8891092ab43f423a8f768c6b236c31a8e9f0462420a31ac23704563a021e2c0cd01a626146ea8dd30e0a0f147dd41ad802a02ac0d6425181a607f4282401da25e1664aeb80392bfe09443ae801d0c6922e619082b081d7188406980eb0a0908be7ec822f20651af6818902f08c240ca354c6bd0d511c9639281b68cbb3ad48c584652331193674690d908ca4372235d13308d6451a1cac4891abe004a16bc0cd01a2034c2e5865d0bf60e5432681250a5e0b5cbb0465d8346078c0ef81e501a652cc32e8e22915f145c009465d824a19720d6d25303591cde92387848b9f173c19086e11dee04cc097848900261cdc4578463208d22be2e783211dee04cc82747378b9e0c8477b812f1ce5173e1568ef68b2b3d6c0828ef08ae30adc2b8875d0b7d137e20583c889bb147c4c844bd8eaa22e2256c46500250a3614685f087df1d544119442851b36ac146886a87d747a4419880127d2054c19c4393a63623643be433989e2242c2188727072500760ba83130b9e06e200dc01b07360072198d669002507ee041801283ab00e40de41c788a6004a076c595002501ae90696690959006e035851f03f6006a035c33900d62a2c0fd801b26ce5bec1f5406b81da07545068a8b14f201ac546895503f603dc00d88af07de0b7c19c8397143e290c21d81c7190a2a0441884dd26a5075654588af12aa07ec00d80f3150229e46488a4281db2554786833103aa2a2c4aa83ef01d90b8620393bc81db03b450641d587a62552035c6c90efa2a2c54688af12aa07ec00d84bd150203cc50684df07d6318c2a4872f05c207542fb8a7900d6293a26fca8b12aa07ec00d88af151a12f454080f3141a4bac3578a42897b12f4506943b28a6036439b83ea897b1ab44aa83e729aa20c41e08a7883f70e644aa40e59012137c07293f103f650f425e4963807a5c844b149a1856e04bc0c545a99786004a207c51f0b51003e007840e933f003c6e0414f801e053a1ffc00f07fd12ee00784ba8663003c19847a1801e1e8219cc00f067114960078524933b003c9bf4187801e061a0bec00f02f9073600781cc8613003c184401d801e00724cdc00f17f52436007890c87b3003c1ec43b7801e0eda480c00f12010bbe00782ee8313003c0c44999801e485a32ec00f0cb9265e00792c8932b003c9864993801e47924c8c00f1ac1263e0079326931b003c7d5498b801e36d24c4c00f2561261e0078fbc930b003c87d4983801e41ea4c0c00f1f9125fe00797f492fb003c68f497b801e266a4bcc00f17f125de00789a292e7003c4cf4943801e250a475c00f11d52426007890892e3003c4d0496d801e265a190c00f06410ca60078328918b003c46248c1801e2302461c00f118525ae0078bf292d3003c69b4967801e2e524b2c00f1a7d25860078cda92bf003c69e495d801e34ea4adc00f131925560078a64929f003c6a3494d801e35024a5c00f1a8925260078ca8928f003c5854941801e2e5a49fc00f1a8524f60078d049277003c5864937801e337a49ac00f1a9124ce0078d4c9263003c4c9492f801e2d12496c00f17ed24ae0078bfc9253003c5844927801e2c4a491c00f161d247e0078aec9237003c5584919801e342a48bc00f1a0524560078af89227003c6834903801e25aa3bec00f0ef91026007840891eb003c65348f3801e2f3a46ec00f1955233e0078cac917f003c65748b5801e2b6a459c00f173d22c60078b9a915b003c5cc48a9801e2dba44ec00f1531102e007840a912b003c672488d801e354a43dc00f1aa121de0078d4a90e7003c6844297852e3bfa3d8c5290f091db63b6878d19891db63c6921d0d9706dca7981a50352495a2d9c3150b660a522d4c00f0ed902460488012895b4a5c0094469895a33fc36584688b4b003c19082a0839f122400941c1a0ba415c230904c812b02540094193839e16a407281cf03823eb42d287b10aaa064a355d45d00251aa67e987031abd0bde0078cb084db4ec40c241d7837602fc06780d517aa021606c81d680271aa4007808510f6004c446419f879a40c2042c085073202141cd8b1d010a0e6c0cf826d1a2226c4af281691ad109b6136808507362e92136c085073606fca9594f528760064020815b0c0a21dc136837119710b8617b86aa833f021444a819f010a2254170887325ca02141c28aee912b003c04280132045101e007840680d713dc03543bb801e07441dd487f83720ac480f487387320212354c39b010b003c3548d2f1a6a0214a2983a1160d1aa60078d350d5221ec8f48833241a4be4a008085801e021452c8b930d5221ec6958c77194902160078b93001e021469a46a9801e004c58383a11a6909b65d2826d14dd) (ReplayFast.packedGroup 6 0xb7c0f380c10d16010c14f87d510c639ac1478f1300a21db47998031020604b476c82771e6e089c232822900ea1e2c93f95d90dc5010e0028e6b051e030402187a10eda00141ca8623064e040c0968f851f123dcc8b388df06963ddc1678f8c808739ac0608623051e1db40d082c3072a010c46f8fed05aa0b64166910485ab04143e1892480871db402142c3818209de3d0800483430304311916700090306735828f0eda09dc0029035072a030481d804303423ccc86c9189064e08a4028802b0026040c285867b0d0a462a0d0c013064e040c096850b03422cdc3fa879305863e247b9822923a90b0e59b87f50f265da410b8322834300c476c8f371e26013c114867b0d0a3cea060c76d04ee0e5400286fb0e1e40d41478e6b034210e48c6919b1e7e43848d180c11c0509de00281f504ee0012147c00524ca3eec002823d0eda0c8c3f68707072909de12483228237085c11e811a840b04340898ed883d73abc7c3810d020a3cd205dc32700090076b7481bc800b02ec2d980050c4209d481596190b2214a400c94cb13761bf400e87030eba1d84437932d0ad6476c2ea40358916004a002c5b30176001401a82510c46027e4278e22806b00142d980bb0d52004c28b940d03d653bc1ca95ff008d0016002801b1cd6217c8074005803616cc05d820504ee001404f80bb0b66420c16585050c3e44f401a8fe300820d8c7dc40358b6602ec705800d006a44fa13bc6170dfe09d61658504840b16cca6580ba813f1c0c04f41eb872a53bc3f441afa5ea1a5a05dc2952f6e229c09b40aba01e0444777400585f20b8c17a88bf072a00146cb8d991d6e1c0c81a827d11fe3a42002c2f102060e54085903b000a1c0c81a828f01561cc415b86d51bea48b40d740ab905233847b5409f803644fc75b804702161cc47c74035ac2e1d74434402f86022672002c0ab000a00bc3878517078a02ec129402f81561c0c37b870f006a0c547ec8fed1cd60dac819802f013d00d605580350a2602ee0099269008739ac8198465205d00d6055870f0036031c00280430e0640d437b86c919c223bc01a845f01763fb41b5903303b640da065c27d019502ee74f8e8d1d623a44304827d098900d600992690a3a193432e84b70ce207ac01a8e9f1d220b1c53d87e504fa1f2201ac6b720be0b3c872400581561c0c81a86f70e1e1b240da8205000a006c05d8e6b006a403a0edc6710c121e040ed403582223cdc79d86090ce2419a002c6c90206145c93480130c9a197413a8e9f1c923ab44268035000909d60288277226e09d48994277858e3f9442a42279e6609d479b420581561c0c387829481773a3486881111e2502ae05d80ab02820e541e2825324d2239406940cb8c121562055c0bb072a006c0658205008a02ac11381df24d21e14aa285912ef6396a113c0bb00360814129801d0e2a094c00d8205003a0adc06595cb206a0e5402288ef099e089c6cb8d99289d089e11381172b923874a274227a26e434489a8f97210508161028227226a044c7924227822e044479a42059d3e3abc08a8e4881771be438282c3040a0c8481a80bb08be0c341028321003640d413b8fed0226089c79d82ad0cf1089e08982270b9e428c79b802f10ce0a8c3db86652201089e7cb822684ef0c8436490db2326463c3048e031852212487f87b90b4a16842a641a1a3363adc11490e081770d9c1028395088602eca0482d481770e541b38443040a5f2c19086f901760a8c92386a31d5e465c2ad40bb8df20e54934820504ee40d41b3844306421b240c586010cf20bbcb5781a1081e02ec3ee817c85df0c8436486a305de3aba1b3c395008a46fc00d42778e0a09dc16ac6a323290a6e3c28e1f0892189440a4205872a1db4188411b83ea0a6c102839502360c843c68254823707d408d829b040a40ec38290350df21b2418882d52062117c35142d585aa0c367468eb11d6a3abc7018b31108e12a43328e4905463a4216ac2d521be436c86e8e03103a212478987b9055a168483442d5a066006c1868847109249fc3dc81db0b42089c8cb85a52141089e8df8609055a0a8c33c908b20e5081614d81f50d92136c38787070df6466c75b90e1206a468c028862f0c120b5418884391c0630a4423910924fe08141138367230a1e248b544398eda3f4a16ad0351d6e1b2419082d505df0cb42a642d585420ab488483bd1e7d0a6e0fa8317063a0b5438781330e0e145c14d80130dc23f4a16ac31d062e040c0fa86c9072a1b84161919b1d6e43848ca90ab08ce18340178df085870c7418b83950dc20f14117c705069907fe6d3871b0371046e0fa811b0a320c5c18e9345072a1b841e287050a3e17740c588ed05aa07fa08dc11b0b5105f67468eb51d5e443c72b411b823607d4387839508be49a412a851f07b1046eb5781f50a3e046c2ed8013045e49a412a81d102f909de353941a845f3f4c0fac70b2075041e09e8107003501e60de81b90b7a01e443a949925161d9a03cc1b903ea16f42d885b72a8601e209bc137043f241c00d41ffaec61aea04fc0510c5e087ca8c401d878a22e446d801b201e3f6400e80c70c6a39ac42f802f0e060bbc1558ffd013e40cc30693d10f6e1f0493f882d105e480c7f69313206e1b4c16195db220647ca04fc3c51172403c00d801d1cd6217c38182ef0556))))) (q (q (q (ReplayFast.packedGroup 6 0xc4074804901fa11120c4c07d0312532c0d0870304f506863c6809d00fa4f5c018c0050036122401882f505220ffc16a41898dfe1bf40ef86990d3e001404e801b00fa532c3d587790cae07a41ad871f06820d4c2ab40318912004c0c481a100623a8a0d0c46108ce3a820c4c4890026452c75284632289031603e8294815f164445b409d80fa0314bee8725013a031405786a10ece01f41c6417dac0e1afc8ed875d1ac903ae7ee828b2029035e239811b06da475a062c0bb00fa068471140bba996027603e8295011201f404e97b70c9e21aa04ec07d0b2e00142cf8da280fb01f405d809d00fa59d441181bc8183165473640bb91fa01f405d81ff03f20e2c35285b10dbd02ee05d807d81ae04cc06080af0d4203143b388bd00fa20fa06bc0c1015e031426380d7000a01f47f18ce1008a03ac122870b064d03ae0be80c081af04bc47440c5818202bc46940c180fa035c0d680d1025e0304165889f04a203ac31181ae818306b409780d700fa207c0608189018906be002869d0912004c74a827f0bf106b619080d700fa06b440f80c1018a091c0c4c261002649a40c441ad8642035c03e81ad0ee61c1419341ad8596227c03e824704c2188c738801324d209d438291c108ca46ca0c4c2290009035e06b87070311035e0c4870f051e1da2062d11723760a1c8c740c18c32238c40f407d80fa004c062801b09ea13fc06b83ff197a06b494680c1175106b6062801b00fa0a1406bc07d0026031400d84f50a02147c070895f0e863602062c0c50342035c062807d002606b430b8621035e04bc04e41af800a06bc0d88463216e09fc88841b1863e00120d7c7c7000906b606b80d1018a094404e40d7818a0344463807d14923634934801300860fbc0c3840907f1031603e8013018a06b4934889101ae04bc77441ad8026062c4d080050d22118c23381b10d1a190a06bc00503ce0de40fa8463050e4442062c0c501ae1a843b388bd028b0e2c13540c580fa004c1a6812f024a02bc84980050d421d9cbbf822701a206ba03ec4db018a006c068807d025e05140fe81ac828b136c03e80c5003604bc1308005024a033491880d1028a48043e5888084c3238c130407d818a006c26d807d01122244130c78d0911022604481b8835b141444f8f06828b05141e983b709d613844ae414587a60edc4b484f7127d02262db85b10b7a06a435c407d81a2022403e80d70372550c0d283130fbe077c23e818a818b040c06080c481fb2f0c26d80050912012414d954507a61272060c1a30b9654ac0db88270082152c7f18261035a1d5406040c582060c9c26d80fd0b9203140a28383110103f60818327178612741cd80fc828b1c6c29640fd820603f419385a71ed23d643828f63053a05143b88ed4818b114c2e4832105ae091c12480c50aca4b7216bc321048e092424442d59e86393c7a282cf891212b2166d3b905710b0e2838012830b162c3d3853681c307441618bc30bbe163c3ba8b010af24f5c26d8013030a006c28f96af059a0384486894d08623bcc921879713023d72070c01b059e038449d42cfa47620343fd844d07424c0449942cd8026006c44e88ad128201b44c085a28587147c0e884ba81c3006c070843101fa3d7214fc2d3126a24dc4a6866d11b9042e7ea8e6102163d4214cce791ece4072147c8bd0b690a161e983fe84f7532c32f827a8507213c12142798b32004a13bc8b323f2249a117c7db1cf507ce80f90570dba4172093c1271916139c743414f88ca11ac13c82932225046e0d483ca81a30c5c08d870501a23ba418b831d03e60c5c068822f0235034608d870f0e161be43828317063a04941e2814f04ee078c94e87d90bda034213bc11b0e0a0c5c18e86f90e161c3c09283c5029e1b84440414f829e02fc244801304ee089c94d81e70b9d09de0a78489002602fc122929b0b9e08a674a828704510916244801310ae08a414c85f8845324e48d84227844e119c2308e8505323b0a113c1f5053242dc8618e8708ea3dba0facecb08c646d20f3c46708c23b0c1438e9281a303440d49425089212940db411b8236079c23980430816046cb18869f0d324c6c19581a9063a079c2cd85f707b1079e08d9631062e068606b88d28237010c0c383171192046c204831d11460dda08dc005025e0a146c69572818305fc203404385ae54aa018d14308ca452a002c76d000a00c402188e3072a04cc1938005008600c43b688e3072a04cc08d83208087001401880432126030437a8fbb0c2e2262060c0050062010c3b6839502661bec1934043800a00c43b680c1072a04cc021817d909e0f3c2ce40c1800a03040fa83268183001401881250266010c0d08217048a213c81a80c102fa3ad43668eae8183010c0028031026606843ec866f109e40d41228217024a1db481b80c1230e3e1486c86cd128906861e2903a818340d40928133206211d47ac40438182010c00281a1064e1db41ca86170086094401841a18182010c0188189000903067ec8031000a40d42a082832212030409983ce818340d414180050eda00c43489109072a43fc3858955024a0c9a03ac3a906e900c603a8031017719f447340319dde00c4bf5407580620d32021c76d00860012018c76d000a030401880438e0e1c041ca40318eda001405d803111220e52018c4db000a) (ReplayFast.packedGroup 6 0xc5c04893e9122d0c86393826a863f00640b4431d8362071c0fc431b862201ba18bc9130736349a187c22907210c3603c8307800a034a17ec1c709ad075e06285dc81fb068c00281d680df03f4037408ba83a192a039c0132d2607d2037c9010116257c039897b0aa60f5c45f82fd09ea01bc439874f2a5653d40208005060617ec05f81531e72252c302815d10ee171494b8431095e1cd444642fd80de21cc3a7808b01da177416186c712950be63a786c680df01cc972806e8117010c039406f97060e24037808a85e3023c3fb42ef838e134a081c1032fc9026e081809a85c7040c79742db8206408216bc1032411025e081809685ab040c7f142d18206148207cc10301f103ee08180fa8597040c4a842bb82060ca20a0c1030641006e0a0801a827304e400d413d827a006a09fc13f003506860d0801a853722bc00d40938126006a048c0910035034e069801a852f144400d428f8a1e006a096c12d00350496092801a851b146400d412b8256006a09ac135003504be097801a826304c400d4087810e006a145c30f003501ee03d801a81df03bc00d40cd819a006a094c1290035010e021801a81a3034400d428782c20ff2075c0eb20610a162be845084ff08fc4b1427b800a0e4a065c6d9019509d614b903a84e30ebc89f424384865eda078c00501e109ae002846c81730efc05c4261933e1492008c01105b504ce099856684b7001446c4251800a0b420f8c00503e1091607b876e845300141814227800a139210fc00511f103de00280f6841b0014291409b88be026a103c45f088107fe22f844683fb117c2214013891a004a0fcc485002507d6243801283cf10fc00941b18a12004a0d7c479002506b623d80128343142c009419988e2004a0c9c6610025024e0498012831b19540094189887a004a0bec65b002505ee241801282df11dc009414f8902004a040c081002502360468012829b1644009414788ae004a0a2c0190a9654aa09dc53102dd03a600c85e881330dbc00d407381d204ec037809900e6022a09dc06f01d203f4045813b106205142e6899a8277022c0b580ff0275051629e96d312bd04eea1488be80e75a6c0398b8281fb01bc18340e980de1d12070c0050d2903160098515003502ee2898012811f023c00d40af800a2082056c4e32e25022635a819281073d0475f8f9080bb020c80d404b8096421c31492690f0a077c002927d0cc2196430387370ef9012e314878503be00140258607015e0224018927d04ae08244c8404b83be1e14934859100ba487493e804b265a1dda025c031015e017493e82570eb61d843c2921d03be012c934859101121ec40028471017602b44c8820905ba03142bb939b0b5a25fc3448517054e2b7410f40c58ade06340bd40ad8ec218f437b82dd12fe1a0c33f9291057202b40a68063004d02ee12b863f05ba15b42ba875b031a1c741038373063501760ef8629009602bc044803100ba02ec3b383c70c7e095c94440bb83be00142b0899080bb00c4025878524d218a40578d250f6202ec3ae800501ee25fc02e8005056616440ef929f091a130422b814b004e069c45280b705fa01f609d801a80bb001407b8785009634940ef926908e24a440a380c500ba01f401340c5800a0acc0578031026d02ee69281df0b2200143b385af078e115494f9291028e02ec062877d0dee117440d40c59a4a077c00283030936137205dc455252204dc02e809e815f001415682af015e02ce90e866a815f001415681bc811300c4044818e813f0ae412e813680fb02cc05b807c811305843c240839cee044477d407d8ec625fc4524031806200fc00297cb010201f40ad80190606009a03ec031007e5f2c04080190855011e1ab8faf06a23f1a018c031007e01f42248625008e47f42f78a2c80fb011c01f808900fa48749ec853f01064ebc00b94f3279e495a041c0050032020c390407d811200c4023876723fa027c92d807d2829027e018868f008e52da04ed21d03790226018800510060aec90e938880fb005c1a34031afda11ec4ab89910032164400280f70ac200c404983d88063006429480890061011e01f80050f0a49a402382af05660aa4436808300f902262e385ad0b5e16c42e4877a80fb16440ef80050e41011e934804724fa020c90e87850b22077c3bb4047a09649a431495af0f0a1ec40ef9595000a1da43b385af078e1cdc023863b0e2a1df2023c59103be00c68f58720800b01f42d980050b2e01f4146884f013a001401c8fe300fa02ec0be40058062001403e809f008e001403e86d5056e37d40cc800500fa0adc6fa86d5097a011e002807d04b600c4002807d2576388a018c005011100867338ab902263baa002c031004201f400295912f6d00c6010807d057200c405a80468063008404e801b00fa241a010c37b00fa5d82002c07d0062031400287650ea61d54138834e800b0314018807d041a00c406280e10d3601f400285e50eea03a430e86290cce053c31380210c5218740028013091202bc26d83d107a60d84489891927da24f2074c88f018903860628031100d031601880c4808f01f40da8145057100c6018809d01c100c600283d30312027403e80470dfa1c0c01880e9109e1c4a074c01b07fe127424495452c3100c603e809d0312001402387030dfa1d8434f801b085a)) (q (ReplayFast.packedGroup 6 0x3e7c812885929860ea41b286628173046409f9015019640c412b860306a60cf49ef8f9e8153405400280cb03da01640ef809d200640c411f824b1fde413c15f862f06aa0d4c19e90551f3e40940a5885929860ea41b2825f014602a401380551ebd027604e81071fba08748188345204a02e40dc4107843a001415082a9202a046482880cb0496043a04ec21d1dea01bc0958f5f020e03440828e71013a0a841238140813b087409581070a760a9482b905100de3bd47ee90310e161be482790530ce20d7c82a809d046656ca04ec09d0cd104ae037821d1dea40c40f990152b6a0344828829d05420c447ee822520a6415c385904f02562a0c3e0878710e104ae8278fdd016a48ac11a805f2be639c486992e50255089637c905683e7087416f81e303e5088647a82ed01a508768188005054e0d447ee41f38232041c0cfc0550ff9046655c801a821f1b6c66e40eb83e61c5c03740cd832601ba065c0050196016403c80bf01a6033427f80eb05d2242408740eb97a624146798bd702d20b2c99d8aaa819b033417489ed17a6491c6798bd6819b25e44b5924719e624b2065c0cb00b2086418680eb056e03341748119033e2f4c27c8bd8833f067c01c411985d22f4c5ec84f920623f74209903d07720d1481240cd819603ac1f4805900f2033406a80cf061a086405f897912d60c24afc8fdd20a220f430887a3043a0ea447982210232036406f85fb125d088602c8219061240c4adb87bd0fc60f5210ec059043225e4065830d00f203344b595f9107a1e8c41880ff0612087407582b707d2035406780bf007208847af81192b960a048299099060a3fba110c0d90bf624bc62a88f2843b00bc18640eb80b201e406680cb061a086405f868b055603ac037830105da25e44b583090782170c7ee90031066200444984b1092a125c95381d881d701e406682ab01960942066c0cb061a016410c80eb05ea0c22065c05900f2236c065903520a2105c06682190612034c94d8242819b236c82880cd01a613d44b540cd91b61fa43708cd88197077c02c80790196033406987e90dc20a4c35e40cd817e03348188417021f25ac679892d02d2246c165933a819b1b6c27a84ff09d201bc60596af180d032e02c807901960334069810f043207dc82784170611086607685dc821f07dc81940cd8fd20a4c81940cb80f2236c32282810196043c06980cd0f96090a087c05900f2236c3228281021e090c37982930fae0bd48188fed044a3d62087c2a71ffa400c20b8117021e0c2473282211ea9032e02c807911b61914140827d0196034c10c821d1fde105c08b810f0612398c7a982218a3e048a10ed5bf0c7a09fa10cd0311fda043cadf8f58819719cc065405980b2085c115824311a2086410e8217046d086602c822b04420adc48782188443085c11688db044108b602c82190456243c2f84219842e08c410c82371cce08b403782ff047508b610b823100b208b411c82191cb2088a11cc2170456090c02c82390dfa234211dc22b0572085c12180d2847308c46ef890f00b108b610b822b0486016437f88d084473914733912d00350086010801a8433086410ec22d043a088c7ea422d846208b47f5422b8472088611882211fd608ac7e842218442086c7ea423980b2085c1d880788463016411c821700b208c411d8e59026d08e631c82172bdd08c602c8639042e08e47ea82312bde399a13fd5ef027d08ee8138058827f112c09f4239842e01e411c8283062908e610b807900b2426431c80d32bde08ac085412ba58209ca04dc29700dd01660958059202e08ec04d8e6680b35c9410b8059046f236c03c412ba69a2c6c80b409b84fe5c9202cc21704720bec1789725082e08dc1108e731fe20164109803d0c7a0a0482d809b025604c47b08ef72b5e0b24823409b8c7a0a0402c8de11bc6025c04d814f0c8205dc6dd42f184724162140c28105e10bee11c903285e31c540374287938a07e61e18038810b010c05f80d5019e021467141218a5205340d881c70aee04ec0be85f48073048448c83a10071075e14685e0827707e4018801282430e6401c40e581da075a01cc3230072147c18b403986460a1c01c832880a750eca9580f324f500e600c8229027617348f4883d0f4601a402980e5037a06dc05f80390626020403f84ff02420bec5f5832112150a1e19182870b82014c072839b09aa328a143c05304520064178859300220a1a194c01900a605a4178c39b1a45014e4818169127a245c02980050652054c0de80d5019e14ac0c882f112310ca607289172bf220cc906890302d224f497c891880a7240c0b4893d0452014c09dc39100fe1fda029c57b0b8247a4419920d0276240c0de81b700720c4c48b80810862014c817432784520e44a7a4323960a0e6c48a42f1adee09e20e2c29b00dd039628f83170086006404c80e51716071400280d3172206f40a993ed09b6006c145839f1685071607280430a3e006404c8b8b062e02445c496f7172103961788307037a057c00c81b90626006404c851f062e2ccc1838323070a0c9c66882d31a4616142e98831106606e407f819b193a0f8c07283a3038a346c5f680d908b61d62193c1b90a3e0c5c0de815306422f22191c1bd02be054c00c80990a3e0c5c49e8323122e08a49f4827901d10c8e04c893d0a3e) (q (ReplayFast.packedGroup 6 0x43b401f90a51aed02ae00887070e1e050408980ab0c4a106c29f811721da06ec4d3800b001a068c08c41138096044c08a818a815705040088707009602ac0c58133142243b2099c5ed060609ca055c011028200e4387813d009604cc08b80ab0bde0dd43d641418096550c08b813f8c4a331209ec0110e1e04f40dc9241022d04f60d481a3081104e61fa8b4b1b89004600882d6825736dc6ce81051b8504460dc841b27110046088862121da081c2c7801082473d2c7c981051d9d0446088841b0c4a045c0de4119a1a6008208bc04521d9044628f8111022600ca08ac1fd040e0034aef4113808a07f2019c033037901de0c3840900ed04462c7930f009243b42f7804b23fa28b2087c62521d9043602a80fa8213133416840eb85122dec06040e180f6006a068c1b100dd032e068806e81931c3c03740c3a89e00e205cc0bb00dd02d612482ba815727cc0fc80ab221902a60f281e3297e00e44f980a901570eb41d590f8815307940f194bf007244344f940a7ab7a04da045c08d01150296b57806e812f00ec081408b8102009a041c6c9057501762ee809d0a0203b2028c77503ad00de72481091cad00ce02486b28043061c2048082801f05d40b8881a800f022c010805900f2001c01b800f00660174028809720320a540f681ef17b61c2480b884521da54ca04bc2950d92044477c8ee722ee0b1cac9870903b63bda045c051012e0082028c079000e2f6c055803300ba003c01b800500a21d84154808b02220d5477e4051806e016403c806f006601740078007014a3fac775901900a218c4338804b202612ac30780e10d5e587442840a582221b3c77c408baf6e016404540978e062f6a045cff91fd60ef47754033804204dc4b78bda801f008409b8bdb001e133437b93130599003e03c80370482001c02e802117b600cc381806f0116405c09b92872f6e07b48078623001e025c809860b1ff219d477580a70c5a02a4052900d020d02a697883ad020d029680b8059066a0ea413287cf0ec2212c9928652812f017c19b8e1f02de1c82045c1110da63bda019c13700be01e401b8241000e008419b82b9052a0f7c05a81ef03da01bc01380fb21a606c4a868179035643b495792950066054201bc0371faa06d45ed900f06be1d8480e403780f206d400381111dde3b945ed835f0ec23bf2003c08b006e025c7228e671cd60a4401b82a91cca029c0ee81ed004201641208e63057e029402e86310cea098c3e7878304060804003836523f64f1c73780a90e321c7c42186131cf102a673591d706a63972052c6ff026e133433b926c806f39ec73a82b91cce008409b80370d261c2402e86cf00dd00de73a82b91cce39ac722829103da07bc01080591ce61b6403786f7006e017473180a50a6239ac148884510b643b473740a58ce20b1c7358291108a21c40ff88511cde49fc90c82b4812f39cc73380211cf604dc381806f0da625bc02e408b836a39845ed8e6b06be1d8473c4037826e02d4735833700be03ec869833d091e4a547344033804204dc0da81111dde3be420b803304ae017c12e814b067a3bb2019c2410d263b9c8bb8efa804302741118021022e006a007d0ed255d000604e85e12076000480f80050196003c08a8eff006603ac15983511fcd00ce80f81171cf6016412595951fce564c82681d90c2a00dc3df87f3005610dc0c98804805713d427f895c801f000400280d300070cdc00d819f0279000600780d1000239ec00180251dfe04e401595b5201609d4053828b055e030c7f387990f2a42243c7905d0c2e21747fb95690cca014489c90630c660fca012c0050561000e00780d100de000c08780d28007027400780d100de418436b905d000239ec81d8eff037a0a74254828b00061e6492c8911209a012490e861b20ca4a241af8fe68003003c068806f2076027409781291dfe000410a90610dae0a7482e828b0d0100060978eff02523da40528d8d1fce0b9401982a50186402c3ca800120c638247fb821b0bcd003e04e8005001e01bc012868b0e021bbc15782b10942235482e90631fce06f40898e7b007602a41199520804b0014007806f062240ec04e80251dfe06f42b981131cf600ec02a809702b609741aa818b2e3e4192012d061000a003c81d809d055a0a8c7f3900b0ce6009473d87f106be4134832921d0171009600282ad1fce033c007806f062240ec0128f690b56048c93d808b01730d747d24025a0c20014151900b0ce60ab47f38611001e01bc04e802520c61c4495995950fa641343c3889b0171009637a8e0920ba157c7fb400f800a178404e86c90a02140c27d80c9042a418436b905d001e0ab47f38611004a093415d4025801e0ab47f3895d1cf604347b4885d1fee55a40288d7f074a0092007ceff0ae6044c0078e7a8193027428084fb0a0617842778d73038e001434582af054a0ac446a8fe720164f4c2b98113006603242688e7b0f32382400787bb19664f4482e410f842a424c99c40938126006a05cc611094e1e72054d0ed038102769ee8005015202e4123809d20060abc8288673055a3bd405382b524fa411205cc10f009602e2087c0a9049207da083d543007102e68278e71059e4112054d015000a02a408c82b320a239c406581ed00b202748019031017209047f782bf00a20d541a9833d20aa) (ReplayFast.packedGroup 6 0x1dc798917909560d2201bc1eb040a00da090c147006902d636480b480df048403741d98d920b5a0ebc6c905c50146028806e81af1b24168403981ae00e20bec17d00dd074618e806e839b0a3403741c38b5201ba08dc11b0071070619c80388363137c01c41af87d600e20d6c27b007106ae1d482e08353166c01c41a5875220920cfc24500dd06661d4826083270ea40e6418d83a201ba0c5c43300dd0626136806e830f0f2401c418180de099c01c40f781ee01ba0bcc039044e01ba057c0af00dd05d61d481c282e30cac01c416f875228b20b3c4a30071054603783a9058905061d48996827f116401c413d8bea01ba09cce9b007104ce1d48358825b0ea45bd412b875225f2093d3990071048ebd18038823347f401c4117ac6200e2089d40500dd04463ab803882172abc01c4109a79e00e2082c7b30071040e1d4885881e309bc01c40ef8eaa00e2075c77500dd031e386806e818b1c0c03740bd8dda01ba05dc3a904e502ce37f806e815706a401c40a7865e00e203ec6c90ef901de1d4840880cf0ea42034065880600e2026c1ed0099018e88a87ef1d39017e8a48ea908ca455a01fd615007601f2014c45b01de134a013d1eb0205008608b81b8803b06340374011803a009c00880bb00de0b0c0258303007e0084361898d200a00a402f94f5279e061c820405fa43a05142868063208100a600e80110586171c0d78199035a05bc025805f04b200a420584092e6606a474d94b280bf004400e80bb05861b0c03780c5035e0aec1ef4021802205bc00e92df06060b0c2e3804b2a6e019cba7805f002205bc00e85c701760b0c181953700ce03140cc81ad05760ac4a9581bd2bba0084b74403f802205bc00e92df0606031416185c7035a012c01f953700ce00e403282b12a5657741e68ff280cf550cb0c8529289d0196ba7805f8be2044c294857103661d84987403f8022007405d806f058606bc01f86c307bd00fe008801d0176031415d802700de0b0c0d781ad009600a4361803f00be22aa031c3d701e2061a02fc3a50b4d00feaee8424805353d4a958145243a47f420383b52eb9009e28f801c803f4b9401c401d8096331400f804b0a861b2a007c011003e009c0d6804b035e096418882d10b92481c12a801d03ce0624294819902de003c0d281b30626180cbf980630eb2082c38e8576801f004400f8027035a012c0d7825906220b442e4920704aa007406781e70a5206640b7800f0996017c30185bf09da434c0bc93cb08020dcc4e4400f8022007c0d6804b035e481c0b78199001e1c843ac8990803b0074055400fa8a615240b08819001e0ecc55781a505122dec95289d4801f006400797c4803f00a40258105003e01143d6842702cd00a600f97350be617bc0678045020a00440d6816f0a560644a2f91d700ed007e033801d004e00440cc804b031600fc01484490222002c00690d309b21a0c00f4029807e00a41688026807f012c00e81b500ce029c0138011035e06b40b785eb01d61b240d8803f0df60c4438780c72bba04e4059879b025602f410992ad0422018c1b9806481d7012c00e85ed031603acaa190a481d7550c008802705a2012c00e80ea803f012c00e818b29b21124006801e820b0414025801d0c4a5cd40c58029004e019c00881990d0609a416884492efa002c8694105809600743129735031604143128273001a1122082d21d155d01de033801d009647f403b40eb8332062c34384d90d8a00344708448807f019c0138011035a012c0d880292bba189401f87c5021500fe01f870f2199031e36486fb0e1e43148e78ecf065a474205ec0bd1e2a3d3c76e82d920e102f6824952121c500a600881b10d9200740538027035e06b40259735089206d4005800d00521bec188870f01f6048c05993d10f8220bc4a980bd0c1a194431691d2817b18243288e030c56084c87140b39ee23a2c0828f1080cf012c09f81a3016500760088119003a06c43be403f818e0d7c14c402180321c843ac80ea803b0084b0c801c8043004408c8621033206b40b7852903ce00fc15282b10212008405e812718c6068c0dd8019063213b42eb85ff0c7e019a093c6772ef90086084803f0562009c00881ad037206a40104109807e004408c81b1004e0aec0d681af02de012c12a805f03c21c8201fc01103ce04640d8806f0b92029c01381af035a05bc025803f055655342658109024e180c0d2815d114a1d7c987412784a600bc87891571d52423486a915f081a2a1201fc011004e06b40258d77007e23c208cc02701ee0b4208ac2dd0ecd044e15b96190be1042608484230dda0ada088c5bb01675364b9a81ba814f009c00881af035a012c053804b002206b40d78126814f085c15d870f093d009e00881a1053606b40b7804b0086034c0de8049004e02cc14580a70be102ce06980b328be0f62059c1bd041e084400a801700c618fc0748167037216c45be40ab816606f2013c0d3037a4874b3a8767009600440d681af01a602ac096828b037a01240cc96e902c205741818019004e019c0c086ba8157094c03c403fa8562aba008c01101a606f402481110c4243b200fcaaf04e5004600880ab003e00fc08b862504b500fe02581b5155e18843d7401f81560044025801f022e17b42508368803f02ac008804b036a007c310855d0e06)))) (q (q (ReplayFast.packedGroup 6 0x1c052c3a11265028e0ae83f0813f0e8443d408f80a200fc43d805f8742001a00ec17d003a07a2011c023000e060c1ec4023800e060c4c880f7000a1d9c3a981190ea2054418c805f0e92014401f800f0e8208240c58023011e233c4ae86c7127d023e07b8119001e001c028803f093a477c41892ef26be01d2011c3d70046262203ac051000e003c17b8435129d017e07b93890ece1d4408c8075036d01461cc800780a2003c02f808f04f213fc003803f013a1ea416d408f813e249c0478051001e027c49388d701ee00140778ae906e215145978b3507b226440c0818b0229027e028805f0af2003c1cd892909f2554c41892ef013e064c9af409f80a2017c2bc800f073624a427c95531062202446180f7000a158c00388b5015a251c1ec8991024e0c6c21d8105014e181202fc019000e068c02f943b29ea1b440dc405f800a014400381a3001e017c04f8929124e170c27c85850ba220c440480a30e5e1cb41ec8991116a02b419d894700ca062c09f40a380a2027c49485c3124e003c27c803f035a0cec45a409f8736017c29480f7000a001c0d185cb132205fc04781190222030c03281050e5e02dc1d3813e811f01440078b272bf220f43f583cd1841017e028800f00be0e6c59a854515d1017e0478835108220cc906883125de202401f863701ee001400c8051000e003c49488c5118224ec49384f90e521cac39a92f913265bdcaf1874713060d4c0ac815502fe10bc81a805f108a251c3b5974726da036c3a6874b01ba113a047c03f0c6e047c02840898bfa1c8c8bf4051807e014402ccb390736248a028c00700a253d41cd943b02be00640ad8605277a0f5c01f800f1afe3624666805919fa0be40914059807e35fc160800e80a300fc43d805104f250fc04a899880a3514c01f893512da2574a1d800f086253d40a9815f02b64a5c3028285127d001e00380590112003c028831f07362edc2a28b78811300640b4800f00a20f9cb1e8b3301121c9c04f839b070a0e1c6788cf5011e33e204fcb3301121c9c0078c530736027c1698c771991027e00791e9179215144198153197e200496681c104f1023e485810104f2033421781d0811300fc62981ac80b3001c028803f00b21c9c2a48089035a0f341a187e0811300fc5d9872b17750166003805100b200fc1c2900680b30164047803f063e0cfc007805102ee00641f380892d8a4a3440b839b06a614e46bf8d89085e20ec13c805e811f00fc7fa405980a200fc1cd8bba80a300fc0ee805905ee0164007805118ee259202cc00f00a20164043c49111e9016602880591666023c62988dd0b0a2ccc2e98833241a00fc043408f80a231dc0074087835a1c9ca688153021101662c2800f02d24ba44a1895b27e602aa028c03f001e23ac4b388a900b2170c27c8831106620d4404920d108222cc056833b0e6a16144a080ab035a03bc39387470c8a0144456958902c2164c0dc881100620652028d16f1216014202fc5c903a203440e3817d003a044c09e805e80b3003cafc8966800f00fc0078007124622744948c771169001e01f880b001e001c27c809a800f003c04e800701a2077c04d80872bf20ba44188a932d1e2b82003c00f013e023c04d800707362a9a003c03f001e027416d800500b2028c1748007203d028e01f88bb155624840c581ad03020b740d78ae2813f003c16f809b09f2027404380d1000a0324063800f06360044165822e81372a7456f8491164d023e007808f07c2102c82180c9013a13e4593838f15e1023e0d886b10821021e00795dd11563d5c0648f68800f0f8c00780df013a22840648853252601a405f8006807f147c0c485cd007e0eec4c3403f8742003c01f8087031a25940bc8ceb0385018e04482f6807f018c0c4818d1166163401f80eb0bc500fe043818901da163c01f408783120294043818d1281021e0528087031a253a043c087014a173405883a512d1021e28f8189014a173454f932f163d018e0c6851f0976029403185cd03120782031c0b90312003c031923b1f4622a2031c0b90a3e062403189951139018e4098063101e221c28f9697116a1e8c3da800f00da30bc0b68c3f02a602fc08540638e9202ba02fd7a903d10146217827903a100fe4b3800f115a171421882850a6a1c9c0cf400f8196010c007800501ee034c0da810700960f344c481da802b021c03d873e801f003c01f8990801f001406980cb0292003c00a80992cea03dc15c801b0176545c3b3401b81a6041a007c0cb01a601e428f808f0036003c0e28137037a056c0af821702920e4404f825d0146031405980bd00c63b4c3e6805e807f032c0a4804300a222a400280d300f206f40a980e7116a026c0e680a50372038401f8312813723d406588cf0b865b4c98e883100d2202400d81370136071406c882b1291039e47a80990a3e023ca2f88dd119e4fa413c4051800a039c069805112ba010c4b383fb019605244b289591252026416995f7020d039e07380cb038a0c1c049c09300f1039e028804301ce0c1c0ee85c309e20cec08341dd83ba22c20a4c00501a60cda073c05110f6170c073809b038a253c4c586c10291039e4b880cb000a03dc11480d300f203840dc81b503da039a0f1c2e703c32504058894e83bf0f9c1f28a9283bb2574058887a83b7034c02180f7206a) (q (ReplayFast.packedGroup 6 0xbc05f837f1bda37ac06180cd0052068c0db814507ae12e417b4029800602bc014402f800602bc0c1801d0c6e554c419920d0b8654ac0dc8107037a09ac62981530e4e11fc456401d800600642948229000a015406a801d0346154c17981b707ae0364051817900465ef4443880f0302263a011c1a3036e001406a822900320bcc2a985cb01de007c09c80890235007602a801d0046001401f80ab01de042402b806f18c6045c15582b1056621fc01c824f005d015e1148019021213b4077821f015614a400285c70b1e491c061801102de1cb40d88649074e0b740b3813f01e2126408e9732807f000c01180ad007e001492380112cb6008c0b7810300aa06cc2e38529045201dc0d2828680ab0074011952b020e0154aee80771312030202ac00300460074a95810700ae55740029247002205bc3b082c300da01dc4c48eb91c9612ac75e403f8052077200ec023003208a401f801d020e06f4276805500af07740a8899480ab015c39996bd1329007600c8031004614a40028183003a171c2c792472aba59bcb2d872123d61d843ad81b300aa016c03281c510fa04543a0899080cb060c0fd83d8803b000c05f8019007e00c403480ad000a01bc0ee85c323ba11bc419809d1bda0b7c40081c9003a05ec0b7837f0366107c05b403f845200140d1952b036e03540ae87a505e5008e00182290032001406981bd09da4f4c083804300ee262401184db00520774072828f03c60e8417b4029800626240c185c3064a12e413b88a88047491c014806f02f203148d740038006008c0218967007e2574032817512510196001803f12ba008c0218967000a034c4ad8099020e0b4cafb8964807f000c01180e512ca001400d8043032a259a011c003000a256c04381a3004654ac2a9822901aa25941eb82f311ea070c0ac80ed0432136c00882c3019203ec93d86450241008e001803f125225742c3802312c201c447a402380062574043803f1252256c47a807502aa019401140878006259401f892912ce1cd40c988f4807f000c4ad803f02d20b4a01fc0030a3e25740539475106220f407f87a3007e23d4001895d12ce029c028cc5500a100fe001851f12ba256c079943b12d203640c54003807e000a00ac27900e5000e02181ab010e02840d4851f164e147c00288cb0e6a00fc1d180d300362ad443c828b01b2000c00a8136814305ac09880a127861d3c3da888b018e32fa043c399007e06b4169818d153a00fc00280d3020e248421484db010e0b7c04941ad8a6204c437281ab87362eb20c6c019013104d6002801a8263001401f801a81a319140684015826204d400a4175831a23d2024c04903f9009e8f58027012e07520b7d30b2cde07240a6413383421aaa00ec1c90022007205bd061203e02dc82e40458022011416a411d838a051a00ac01500f1022600c814b23ae18140444007823a01dc4c483cd02660e640258007048e08f415682af22f245f475590d71e62101481a411d879a54ac1588019055a147c802830329ea171c0ba811d07ee425c1cc839b01762ba208ec75102de1d6cbd0409b838e035a020c1a3001e54ac11481b7017e010404d811c816b019c0a2409b81b20bca01fc3850732026c05a80bd001e06ac0d68a9d2eba54ac01f80d915be02fc3c8816c835b06b43a7819d02262b7a0d6c00f15be5b143cf805180a203f20d5c51f03530e6c6bf40b599da147c578409b8732026c578800f016a02ac2e68005017a01bc43f8116816b24840d58b7e81370e6404d8019016a4d9c169810b81561734002806f035a045c39390092a2e08345e481a902a60aac085409b839a007c04d41cd801e5d4459340b5a6ce0b4c1ee81ae800f02d400341c983b2001a0e2c1d7000d035e06b800683870884003405d80ba001a041c083000d07062348006805f00bc00341b58782001a0d7c1c9000d067e25f8006832b34cc003407180e2001a0c9c77f000d0636b568006831725d400341899982001a0c0cbf1000d05f6787800682f32634003416d9f9e001a0accaa9000d055e604800682ab160c00341518a9e001a09ec4c3000d04ee5198006824f5384003411fa8e2001a089d3a5000d0446bd58006820b1fe40034101a352001a07ed757000d03deb42800681d75a0c00340e7919a001a070d687000d037e962800681bb50b400340d1a926001a066d2ff000d032ea53800681932f0400340c7a682001a062d5c1000d02f6180800681771abc00340b98d5a001a05bc6d9000d02ce2798006815f13dc00340ad89f6001a053c503000d023e3238006810f13f4003407d85d6001a03ac2ed000d01be03e800680bf1b9c0034051817e041a01fc007001e54ac00f975d017e036465f811d2f264bfa011c023000d00ae007809c8047051407e400f800e136c0008501043201f2003c023000e003c047805112ce021c4b24023811e001c028800f00be22cc63b82f6803b05342a34007811e001c011872702ae008c028803f001e0064053806f09b600ac24e814d038e044c396801d027501be047800723be20c4977805f00de023c03a800703060f644c88051000a029c00c802303160bdc16e9485030101be028897712e6008c053800f000e023c8ef88350ff600642e585870aaa1cf439c873b073a2254495817f00ea01bc0c5806d05ba19bc20a40a780a2) (ReplayFast.packedGroup 6 0xe603a8b4e805300e40bb851f0006006404285c9000200a40e4814f1f623d240f8806f1776030408b40398a3e000c0368b80804b02242be809101a2026407083610a69000e0438025019620f43d18085000605c40208039000606c201cc00326ce05c4085802b176d000e012808500f6147c114809d0332072413c80030ad215d40bb8173025604b48088083012a0064210818e8007009428f807b013a072413c8085007206f40c880bf00d2000a01cc0250a3e01ec04e81c904f208a40ad815f0032022c0744025808606340128833241a031c015803901be2eda012c08700f636fca3a8bb6803b00740438063106203fc012803f00a204d404080ab012603642a8806b00920b7c05a405182a201440b89367021600ac664405182e201b40b48187191a0f5c0614049800a034c0dc85b10b6e4f4cb3a81bd029201e40248136807f00940158ae8804b0074031883d0f4620c407f807b00a204d400e8063107a1fac01f805d00d6009200ec01d00fa06fc0528055018a062403b8135001e035c82940778312031403b806b230101560538ccd000a000426d80a3026a00a40e496c5023e09e4430806900a9028e0028001002256240df80bd019a034c0d08883037a48340a980a3067d01f600e81bf1015007628f85cd003a039419880ae803b01f42e680a70a3e2ba400e96c50f3e03f405f8107017b06743a78112803b001428f801b017a007459740af814e02bc597401d851e0002003c0070039039e0ef801c800711bc00140e1850a000a06fc2bd00050376363800281a3070400140c787020072061c1af003903061f6801c817b0b9c00140bb9f4e000a05cc181000502de0b6801c816b519400e40b39c6a0072058c157003902be09e801c815b049c00e40abacfa0072053c0b1000502961f3801c81474a5c00140a181ee000a04fc0eb0005026e0738002813350d40014097ac820072049d2d30039024621880028113171400140878b86000a042c0bd003902061ed801c80fb02cc001407b815e000a03ac397003901c61cc801c80db0e1400e405d87c6007201fc07d003900ce1ee801c80570e6c00e402588320072010c003015a05842a495890e5e1cb4025810f00423efc0b1883880270074572811100ba1f9a000c03f00260004015806d0dd200949e98132800300fc036802b000204cc17e85bb024a06e2000c02b0002004c0368071024a59d40194071802600ac000806d05de16e4019c0050ece0a2c3784013807e071c0388013039e09e40a6802b000a034c019407180da00ac097812927a60bba01fc03f000501b6036802b060d01b6001802b007e024a035c3cd00390196297881b0371018e0da800280b7000c05785c30109012603d803b0afd011641e87a3008100d60768034807f02cc04e403982ee09e404881968053072404d401d800600e400e8049015a00a4022893b007e248ca3a883125de033445a403f8052007445a8003007e53d40a283d702a600a400e80451276012401c874f019a1b1c441806b128d00fe014801d007d011600e802900c6248c01f8003003a00a4031892300b601140ae81651186012401c81d32eba22d43998605283e251a031c05b008a05740b2801d0052230c024803902a2015c44e894702fe24741f8405b803a00a448f805b007202d4022405b805200e400e93d5113901160148049007200740db81bd034e068c44e81511246491c022965a80530c7c0018039009202b402d806328ea20c497780cd02a2147c03788a90092006428f802880c7012428f896d00de0774014c0f30051016e28f8039126a24c40a88057115a03cc4a64049800600e4021805b0a3e06344c48049126a170c05784b91265012600280d300b606f40c6851f02a6010c0ee8003007202bca3a80491062017697780cc80b7000c0218039003a050401f89230b8602bc25c892680af000c2e1849301bd00fe2e689868073000c01c800502e200fc0b481070212034c0a980ad009202ec02b81dd0047000c002810701a602b40b880f3018a035c716802280af000c01c8171007e05a4084822907220014083815301a602b40248c7700ae22b40798123053d015e00180ad28ea4fa441b82790102051c432805581a200d2024c8cf11ba4fb417b403f800600e400e88b51246170c05781b5020a20c448f817d003e227201cc003000a00742e6801b0a3e22d40848987124e051439a83d71f4e05641988946806b004c0088034805f000c06e80ec8053000c05680d702f203148e440278392027200ec003003a00a4013952b0372041c0de80a503361d3c0a985270b8a067c1d088b3129e0cc494b963f102d009e0178029004e0cc41d088b300c6253a013c003003a00a401780a50b8a001406980d50b8e060c03681fd086200e4459816b00ba413477981851bb6176401381530e665af408440398202000a017c003000a034c014801d030653d40a9814507ae00bc198806d0072056407088dc8073000ca7a83310092068c00280d3015a0354114897112660bcc07a82f7017610c404b8e711d8e25bc762402f800653d40a283d702a6068c00280d3015a035405f801d04520e844b88933129e0bcc2e28581092602e409d80d92a061ffc40b880f096611fc443868b0e4e5ef408c4029813e000c0c1801d0c6e01bc2e180af2aa620c441992ef1002))) (q (ReplayFast.packedGroup 4 0x2ba4597874f01b90036001874f00162ba406e8b2e801702140078003019202845704007800a0024a9580d504525c2cbae801f29ea010c042800f0b96000419884cb00160fc4297814b1fae072c0068005000e020a006c06b04e21d6c199913c8017000c45d80ad11ad0026004800500de010c04281a30006051405481bb00b60162004c3d7003e010c001806b0026021c0584003803a147c001800900860032004c0030a3e003c00c80290012002c00b80150042051c008827900e607d42a481610096146c7df4021801e147c01340158006147c00a81c9000200840c480228043147c0e480010012002c0018baf00422ecc0fe8024802b002400b800b0052003c13c8147005600540fa854902c24d9c02592a51f7d00ae00c80030a3e004606b80f3001b00ac5dd400980620424018851f00060064193802900d600240e480108013001400688fb11ee021400780011ce244d47e38baf01f200b401b8f8710360a8c158804f01b6038c0a190ff206a00243e895fa8023001413c851f0052000c00c83270062004401d80d5009a00e201dc019083a0036002800d019e0df2018c019061d00a600c8053001e147c0188029007600f404681c9008d00c6001851f00fe00e2014c0050006147c018958917660064189806500522ebc06b8025012a) (q (ReplayFast.packedGroup 3 0x1c0018aa700122a7c02b80a101362a8c005c8ab01c9002600084db003a001c0018aa70e6a025c4428887108221940048aa3010e12e2004c00109b600740038003154e0cc4147808f0b1202143a393c900bd001e00494f5028a0f5c114952b000e010c001806702e20c2c06c800d021a03ec030800b0c8a003c0e2808f0bba2bdc0178b2e801f001401a400b8006002ca6b809f165d0036002822929ea54ac0b8830b01de03540a2800107e214bc25a4009800e002400180b28013010c00c8085010e01140654007800a010c004952b003e5d74b85822901b20f5c003927b01f601840068645001e023c01a400f8006) (ReplayFast.packedGroup 2 0x71000a002400d801d000e000c553873500022a7c54980e70175000600084db003a001c0018aa7152602b405b8331111245cc5514009803a001c0018aa7001201bc00580010662136c0568a92801700740038003154e025c443880f001201bc54f80b90136002a004c033003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34359 : (runProg 6 (evenMask 217) (s34359,get4 s34359 0) p34359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R (R Z7325 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z958,Z4773,Z958,Z958⟩,⟨Z1604,Z5384,Z1604,Z1604⟩,⟨(R u113 Z2517 113),(R Z6348 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3881,(R Z7422 u64 64),Z176⟩,⟨Z1101,(R Z4886 u124 124),Z1101,Z1101⟩,⟨Z1881,(R Z5503 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2719 113),(R Z6784 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4242 u124 124),(R Z7600 u94 94),(R Z352 u87 87)⟩,⟨Z1221,Z5007,Z1221,Z1221⟩,⟨Z2068,Z5708,Z2068,Z2068⟩,⟨Z2879,Z6933,Z2879,Z2879⟩⟩,⟨⟨(R u107 Z558 107),(R Z4542 u124 124),(R Z7773 u94 94),(R u107 Z558 107)⟩,⟨(R Z1411 u92 92),Z5253,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2246 43),(R (R Z5832 u102 102) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3318,Z7125,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R (R (R Z7344 u16 16) u80 80) u94 94),(R u65 Z30 65)⟩,⟨(R u28 Z994 28),(R Z4799 u87 87),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R Z5423 u87 87) u102 102),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2554 113),(R Z6586 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z193,(R Z4020 u102 102),(R Z7455 u94 94),Z193⟩,⟨Z1122,Z4931,Z1122,Z1122⟩,⟨Z1944,(R Z5538 u87 87),Z1944,Z1944⟩,⟨Z2773,Z6822,Z2773,Z2773⟩⟩,⟨⟨(R Z379 u16 16),Z4336,Z7627,(R Z379 u16 16)⟩,⟨(R Z1248 u87 87),(R Z5030 u102 102),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2099 u102 102),Z5739,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u113 Z2934 113),Z6967,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4578 u124 124),(R (R Z7793 u64 64) u94 94),(R u45 Z638 45)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5280,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u45 Z2306 45),(R (R Z6038 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,(R (R Z7184 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R (R Z7374 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1019,(R Z4820 u87 87),Z1019,Z1019⟩,⟨(R Z1778 u102 102),Z5455,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2617 113),Z6713,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,Z4081,Z7479,Z263⟩,⟨Z1151,(R Z4952 u87 87),Z1151,Z1151⟩,⟨(R Z2018 u47 47),(R Z5567 u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2836 u87 87),Z6864,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4380 u87 87),Z7665,(R Z405 u80 80)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5196,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2197,Z5768,Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R Z7015 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4636 u102 102),(R Z7836 u64 64),(R (R Z746 u16 16) u47 47)⟩,⟨Z1510,Z5316,Z1510,Z1510⟩,⟨(R u45 Z2330 45),Z6160,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3496,Z7246,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z1064,Z4863,Z1064,Z1064⟩,⟨Z1849,Z5475,Z1849,Z1849⟩,⟨Z2673,(R (R Z6764 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z309,(R Z4200 u87 87),(R (R Z7538 u64 64) u94 94),Z309⟩,⟨Z1203,(R Z4972 u87 87),Z1203,Z1203⟩,⟨Z2052,Z5667,Z2052,Z2052⟩,⟨(R Z2862 u64 64),Z6902,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),Z4494,(R Z7697 u94 94),(R u78 Z498 78)⟩,⟨(R u26 Z1326 26),Z5215,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2228 107),Z5798,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3195 126),(R (R Z7063 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4735,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 Z1579 63),Z5353,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z6274 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3595,(R (R Z7303 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R (R Z7330 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z971,Z4779,Z971,Z971⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5391 u102 102),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2523 49),Z6440,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z180,Z3885,Z7430,Z180⟩,⟨Z1105,Z4894,Z1105,Z1105⟩,⟨Z1886,(R (R Z5524 u87 87) u102 102),Z1886,Z1886⟩,⟨Z2731,Z6789,Z2731,Z2731⟩⟩,⟨⟨Z357,Z4274,(R (R Z7604 u64 64) u94 94),Z357⟩,⟨Z1225,(R Z5013 u102 102),Z1225,Z1225⟩,⟨Z2081,Z5713,Z2081,Z2081⟩,⟨Z2883,Z6940,Z2883,Z2883⟩⟩,⟨⟨(R u28 Z579 28),Z4555,(R Z7777 u94 94),(R u28 Z579 28)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5260 u102 102),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u43 Z2250 43),(R Z5844 u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3337,(R Z7140 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7351 u16 16) u80 80),Z35⟩,⟨Z999,Z4804,Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5427 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),Z6618,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4032,(R Z7459 u94 94),(R u1 Z206 1)⟩,⟨Z1128,Z4937,Z1128,Z1128⟩,⟨Z1959,(R Z5544 u87 87),Z1959,Z1959⟩,⟨Z2787,(R Z6828 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z385,Z4344,(R Z7634 u94 94),Z385⟩,⟨(R Z1252 u87 87),Z5036,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5747 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2960,Z6978,Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4596,Z7803,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,(R Z5287 u102 102),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z6054,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3434,Z7191,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R (R Z7379 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1028,Z4843,Z1028,Z1028⟩,⟨(R Z1782 u102 102),Z5459,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2646,(R Z6722 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R Z272 u14 14),Z4088,Z7484,(R Z272 u14 14)⟩,⟨Z1158,Z4957,Z1158,Z1158⟩,⟨Z2025,(R (R Z5574 u87 87) u124 124),Z2025,Z2025⟩,⟨Z2840,Z6870,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4392 u87 87) u102 102),(R Z7672 u64 64),(R u65 Z437 65)⟩,⟨(R u26 Z1314 26),(R Z5200 u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2204 u110 110),Z5774,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3105,Z7027,Z3105,Z3105⟩⟩,⟨⟨(R Z750 u47 47),(R Z4664 u124 124),(R Z7841 u64 64),(R Z750 u47 47)⟩,⟨(R Z1516 u94 94),(R Z5324 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3506,(R Z7260 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R Z7402 u94 94),Z141⟩,⟨Z1078,Z4869,Z1078,Z1078⟩,⟨Z1858,(R Z5481 u102 102),Z1858,Z1858⟩,⟨(R Z2678 u124 124),(R (R Z6768 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z328,Z4212,Z7572,Z328⟩,⟨Z1209,(R (R Z4976 u87 87) u124 124),Z1209,Z1209⟩,⟨Z2056,(R Z5677 u124 124),Z2056,Z2056⟩,⟨Z2867,(R (R Z6919 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z512,(R Z4504 u124 124),(R Z7703 u94 94),Z512⟩,⟨(R u28 Z1365 28),(R Z5219 u124 124),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2234 107),(R Z5804 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u26 Z894 26),Z4740,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1583,Z5364,Z1583,Z1583⟩,⟨(R u49 Z2505 49),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3618,(R (R Z7307 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R (R Z7335 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z984 u87 87),Z4788,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u28 Z1626 28),Z5403,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u49 Z2529 49),Z6466,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z185,Z3984,Z7436,Z185⟩,⟨Z1109,Z4922,Z1109,Z1109⟩,⟨Z1890,(R Z5528 u87 87),Z1890,Z1890⟩,⟨Z2757,(R Z6809 u94 94),Z2757,Z2757⟩⟩,⟨⟨Z365,(R Z4316 u87 87),Z7613,Z365⟩,⟨Z1240,Z5017,Z1240,Z1240⟩,⟨Z2085,(R Z5722 u124 124),Z2085,Z2085⟩,⟨Z2887,(R Z6945 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R Z613 u80 80),Z4564,(R Z7783 u94 94),(R Z613 u80 80)⟩,⟨(R u28 Z1421 28),(R Z5265 u124 124),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2270 107),(R Z5857 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3357,(R Z7151 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R (R (R Z7364 u16 16) u80 80) u94 94),(R u1 Z39 1)⟩,⟨(R u28 Z1003 28),Z4808,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1742,Z5445,Z1742,Z1742⟩,⟨(R u49 Z2588 49),Z6674,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4039 u124 124),Z7464,(R u65 Z227 65)⟩,⟨Z1137,Z4942,Z1137,Z1137⟩,⟨Z1966,(R (R Z5548 u87 87) u124 124),Z1966,Z1966⟩,⟨Z2797,(R Z6851 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z392,Z4352,(R Z7642 u64 64),Z392⟩,⟨Z1293,Z5042,Z1293,Z1293⟩,⟨Z2155,Z5756,Z2155,Z2155⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7001 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4610 u124 124),Z7819,(R u109 Z664 109)⟩,⟨Z1477,(R Z5295 u124 124),Z1477,Z1477⟩,⟨(R u109 Z2321 109),Z6082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,Z7197,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R (R Z7384 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z1037 u92 92),Z4849,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u43 Z1802 43),(R Z5465 u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2651,(R Z6730 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z284 78),Z4102,(R Z7503 u94 94),(R u78 Z284 78)⟩,⟨Z1162,Z4961,Z1162,Z1162⟩,⟨Z2043,Z5657,Z2043,Z2043⟩,⟨Z2846,(R Z6880 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z455,(R Z4404 u87 87),Z7676,Z455⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5204,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u43 Z2214 43),(R Z5780 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7053 u16 16) u80 80),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4684 u124 124),(R Z7847 u64 64),(R Z773 u80 80)⟩,⟨(R u26 Z1524 26),(R Z5331 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6248 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3524,(R (R Z7293 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z161,Z3860,Z7412,Z161⟩,⟨Z1093,(R Z4876 u102 102),Z1093,Z1093⟩,⟨Z1864,Z5488,Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R (R Z6773 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z335,(R Z4224 u102 102),(R Z7577 u64 64),Z335⟩,⟨Z1213,(R Z4994 u102 102),Z1213,Z1213⟩,⟨Z2060,(R (R Z5684 u102 102) u124 124),Z2060,Z2060⟩,⟨Z2871,(R (R Z6924 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z542 107),(R Z4522 u102 102),Z7710,(R u107 Z542 107)⟩,⟨Z1399,(R Z5226 u87 87),Z1399,Z1399⟩,⟨(R u107 Z2238 107),(R Z5817 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7081 u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z930 u90 90),Z4744,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u63 Z1587 63),Z5373,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2509 113),Z6304,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R (R Z7315 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R (R Z7339 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z990,Z4792,Z990,Z990⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5412 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6492 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z4006,Z7442,Z189⟩,⟨Z1113,Z4927,Z1113,Z1113⟩,⟨(R u109 Z1930 109),(R (R Z5534 u87 87) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2762 126),Z6814,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z375 u16 16),Z4328,Z7619,(R Z375 u16 16)⟩,⟨Z1244,Z5024,Z1244,Z1244⟩,⟨Z2095,(R (R Z5729 u102 102) u124 124),Z2095,Z2095⟩,⟨Z2893,Z6960,Z2893,Z2893⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4572,(R Z7788 u94 94),(R (R Z617 u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5271,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2277 107),(R Z5996 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3375,(R (R Z7175 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R (R (R Z7368 u16 16) u80 80) u94 94),(R u65 Z62 65)⟩,⟨(R u28 Z1007 28),(R Z4815 u87 87),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1755,Z5449,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z6700 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4064,Z7470,(R u65 Z237 65)⟩,⟨(R Z1145 u94 94),Z4946,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2003,(R (R Z5556 u87 87) u124 124),Z2003,Z2003⟩,⟨Z2816,Z6856,Z2816,Z2816⟩⟩,⟨⟨(R Z401 u80 80),(R Z4360 u124 124),(R Z7656 u94 94),(R Z401 u80 80)⟩,⟨(R Z1305 u90 90),(R Z5048 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2178,(R Z5762 u102 102),Z2178,Z2178⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7005 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R Z4626 u102 102),(R Z7831 u64 64),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1503,Z5303,Z1503,Z1503⟩,⟨(R u109 Z2325 109),(R (R Z6108 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R Z7229 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R (R Z7388 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z1041 u92 92),Z4859,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z1827 107),Z5469,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2664,Z6743,Z2664,Z2664⟩⟩,⟨⟨Z300,(R Z4112 u124 124),(R Z7532 u94 94),Z300⟩,⟨Z1167,(R Z4968 u87 87),Z1167,Z1167⟩,⟨Z2048,Z5663,Z2048,Z2048⟩,⟨Z2853,(R Z6892 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u26 Z479 26),Z4474,Z7682,(R u26 Z479 26)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5211,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u43 Z2224 43),(R Z5791 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3151 109),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4700 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1574,(R Z5335 u87 87),Z1574,Z1574⟩,⟨Z2478,(R (R Z6264 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3545,(R (R (R Z7298 u16 16) u80 80) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z172,Z3866,Z7418,Z172⟩,⟨Z1097,(R (R Z4880 u102 102) u124 124),Z1097,Z1097⟩,⟨Z1875,Z5494,Z1875,Z1875⟩,⟨(R u113 Z2712 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,Z4234,(R Z7587 u64 64),Z348⟩,⟨Z1217,Z5002,Z1217,Z1217⟩,⟨Z2064,(R Z5695 u124 124),Z2064,Z2064⟩,⟨Z2875,(R (R Z6928 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z551 107),Z4534,(R Z7769 u94 94),(R u107 Z551 107)⟩,⟨(R Z1407 u92 92),(R (R Z5232 u87 87) u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2242,(R Z5824 u102 102),Z2242,Z2242⟩,⟨(R u126 Z3306 126),(R Z7109 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4748 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u63 Z1591 63),Z5377,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2513 113),Z6330,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3653,(R (R Z7320 u16 16) u80 80),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,(R (R Z7326 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z959,Z4774,Z959,Z959⟩,⟨Z1610,Z5385,Z1610,Z1610⟩,⟨(R u113 Z2518 113),Z6352,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3882,(R Z7425 u94 94),Z177⟩,⟨Z1102,Z4889,Z1102,Z1102⟩,⟨Z1882,(R Z5521 u87 87),Z1882,Z1882⟩,⟨(R u113 Z2720 113),Z6785,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,(R Z4244 u124 124),(R Z7601 u94 94),Z353⟩,⟨Z1222,Z5008,Z1222,Z1222⟩,⟨Z2069,(R Z5709 u102 102),Z2069,Z2069⟩,⟨Z2880,Z6934,Z2880,Z2880⟩⟩,⟨⟨Z565,(R Z4544 u124 124),(R Z7774 u94 94),Z565⟩,⟨Z1412,Z5254,Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z5839,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3322,(R Z7137 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R (R Z7345 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z995,Z4801,Z995,Z995⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5424 u87 87),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2555 113),(R Z6588 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z4026,(R Z7456 u94 94),Z194⟩,⟨Z1124,Z4932,Z1124,Z1124⟩,⟨Z1949,(R (R Z5539 u87 87) u124 124),Z1949,Z1949⟩,⟨(R u126 Z2775 126),Z6823,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z380,(R Z4338 u102 102),Z7628,Z380⟩,⟨(R Z1249 u87 87),(R Z5031 u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2100,(R Z5740 u124 124),Z2100,Z2100⟩,⟨(R u113 Z2937 113),(R Z6970 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4579 u124 124),(R (R Z7795 u64 64) u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u28 Z1431 28),Z5281,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 Z2307 45),(R (R Z6040 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3399,(R (R Z7186 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z1021,(R (R Z4823 u87 87) u124 124),Z1021,Z1021⟩,⟨(R Z1779 u102 102),(R Z5456 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2626,Z6714,Z2626,Z2626⟩⟩,⟨⟨(R Z268 u14 14),Z4082,Z7480,(R Z268 u14 14)⟩,⟨Z1152,Z4954,Z1152,Z1152⟩,⟨(R Z2020 u47 47),(R (R Z5569 u87 87) u124 124),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2837 u87 87) u127 127),Z6865,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z406,(R Z4382 u87 87),Z7667,Z406⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5197,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2201,Z5769,Z2201,Z2201⟩,⟨(R (R Z3047 u124 124) u127 127),Z7016,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4640 u102 102) u124 124),Z7837,(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1513 u94 94),Z5317,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2331 45),(R Z6166 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,(R Z7247 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z1065,Z4864,Z1065,Z1065⟩,⟨Z1850,Z5476,Z1850,Z1850⟩,⟨(R Z2675 u124 124),(R (R Z6765 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z310,Z4206,(R Z7565 u64 64),Z310⟩,⟨Z1204,(R Z4973 u87 87),Z1204,Z1204⟩,⟨Z2053,Z5668,Z2053,Z2053⟩,⟨(R Z2864 u64 64),Z6911,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z500,Z4496,(R Z7699 u94 94),Z500⟩,⟨(R u26 Z1327 26),Z5216,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2229 107),(R Z5799 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z7064 u16 16) u80 80),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4736,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1580,Z5358,Z1580,Z1580⟩,⟨(R Z2486 u80 80),(R (R Z6276 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3602,(R (R Z7304 u16 16) u80 80),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z972,Z4780,Z972,Z972⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5392 u102 102),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2525 49),(R Z6458 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z181,Z3886,Z7432,Z181⟩,⟨Z1106,(R Z4895 u124 124),Z1106,Z1106⟩,⟨Z1887,(R Z5525 u87 87),Z1887,Z1887⟩,⟨Z2734,(R Z6792 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z359,Z4276,Z7608,Z359⟩,⟨Z1226,Z5014,Z1226,Z1226⟩,⟨Z2082,(R Z5714 u124 124),Z2082,Z2082⟩,⟨Z2884,Z6941,Z2884,Z2884⟩⟩,⟨⟨(R Z587 u16 16),Z4556,(R Z7779 u94 94),(R Z587 u16 16)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5262,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u43 Z2251 43),(R Z5847 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3351,(R Z7141 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R u28 Z1000 28),(R Z4805 u102 102),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5428 u87 87) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,(R Z6626 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z4036,(R (R Z7460 u64 64) u94 94),(R u65 Z221 65)⟩,⟨Z1131,(R Z4938 u87 87),Z1131,Z1131⟩,⟨Z1962,(R Z5545 u87 87),Z1962,Z1962⟩,⟨(R u63 Z2792 63),(R Z6848 u94 94),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z386,Z4346,Z7637,Z386⟩,⟨Z1253,Z5037,Z1253,Z1253⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5753 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u26 Z2962 26),Z6980,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u109 Z657 109),Z4604,Z7808,(R u109 Z657 109)⟩,⟨Z1467,(R Z5288 u102 102),Z1467,Z1467⟩,⟨(R (R u45 Z2312 45) u47 47),Z6056,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3460,(R Z7193 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R (R Z7380 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1031,Z4844,Z1031,Z1031⟩,⟨Z1784,Z5460,Z1784,Z1784⟩,⟨Z2647,Z6723,Z2647,Z2647⟩⟩,⟨⟨(R Z273 u14 14),(R Z4090 u102 102),(R Z7485 u64 64),(R Z273 u14 14)⟩,⟨Z1159,(R Z4958 u102 102),Z1159,Z1159⟩,⟨Z2026,(R Z5577 u87 87),Z2026,Z2026⟩,⟨Z2841,Z6874,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R Z4398 u87 87),Z7673,(R u65 Z440 65)⟩,⟨(R u26 Z1315 26),Z5201,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2206 u110 110),Z5775,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7030 u64 64),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z764,Z4674,(R Z7842 u64 64),Z764⟩,⟨(R Z1517 u94 94),(R Z5328 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6242 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3517,(R Z7263 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z7406,Z158⟩,⟨(R Z1089 u87 87),Z4871,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1859,(R Z5483 u102 102),Z1859,Z1859⟩,⟨(R Z2679 u124 124),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z330,Z4214,Z7573,Z330⟩,⟨Z1210,Z4991,Z1210,Z1210⟩,⟨Z2057,(R Z5681 u102 102),Z2057,Z2057⟩,⟨Z2868,(R (R Z6920 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u43 Z519 43),Z4514,(R (R Z7704 u64 64) u94 94),(R u43 Z519 43)⟩,⟨Z1371,(R Z5223 u87 87),Z1371,Z1371⟩,⟨(R u107 Z2235 107),Z5807,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7073 u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z906,Z4741,Z906,Z906⟩,⟨Z1584,(R Z5365 u102 102),Z1584,Z1584⟩,⟨(R u113 Z2506 113),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,(R (R Z7308 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R (R Z7336 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z985 u87 87),Z4789,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1627,Z5404,Z1627,Z1627⟩,⟨(R u49 Z2530 49),Z6478,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z186,Z3986,Z7438,Z186⟩,⟨Z1110,(R Z4923 u87 87),Z1110,Z1110⟩,⟨(R u45 Z1892 45),(R (R Z5529 u87 87) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2758 u62 62),Z6811,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z366,Z4322,Z7614,Z366⟩,⟨Z1241,(R Z5018 u124 124),Z1241,Z1241⟩,⟨Z2092,(R Z5726 u102 102),Z2092,Z2092⟩,⟨Z2888,(R Z6950 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4566,(R Z7784 u94 94),(R (R Z614 u80 80) u92 92)⟩,⟨(R u28 Z1422 28),Z5268,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u107 Z2272 107),(R Z5863 u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3359,(R Z7166 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R (R (R Z7365 u16 16) u80 80) u94 94),(R u1 Z41 1)⟩,⟨(R u28 Z1004 28),Z4809,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1748,(R Z5446 u102 102),Z1748,Z1748⟩,⟨(R u113 Z2602 113),(R Z6688 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4040 u124 124),Z7466,(R u65 Z231 65)⟩,⟨Z1140,Z4943,Z1140,Z1140⟩,⟨Z1967,(R Z5553 u87 87),Z1967,Z1967⟩,⟨(R u63 Z2801 63),(R Z6852 u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z395,Z4354,(R Z7653 u94 94),Z395⟩,⟨(R Z1301 u90 90),Z5043,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2175,Z5757,Z2175,Z2175⟩,⟨Z2999,(R Z7002 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z702 78),(R Z4611 u124 124),(R Z7822 u64 64),(R u78 Z702 78)⟩,⟨Z1489,Z5298,Z1489,Z1489⟩,⟨(R u109 Z2322 109),Z6084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,Z7200,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R (R Z7385 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1038,Z4852,Z1038,Z1038⟩,⟨(R u107 Z1815 107),Z5466,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R (R Z6732 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z287 78),Z4104,Z7507,(R u78 Z287 78)⟩,⟨Z1163,Z4962,Z1163,Z1163⟩,⟨Z2044,Z5658,Z2044,Z2044⟩,⟨Z2847,(R Z6882 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z459,(R Z4408 u87 87),Z7678,Z459⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z5205 u124 124),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u43 Z2216 43),(R Z5783 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7054 u16 16) u80 80),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4694,(R Z7850 u64 64),(R Z774 u80 80)⟩,⟨(R u26 Z1530 26),(R (R Z5332 u87 87) u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z6258 u16 16) u80 80) u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3525,(R (R Z7294 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z163,Z3861,(R Z7414 u94 94),Z163⟩,⟨(R Z1094 u87 87),(R Z4877 u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1866,Z5489,Z1866,Z1866⟩,⟨(R u49 Z2688 49),(R (R Z6774 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,Z4228,(R Z7579 u94 94),Z341⟩,⟨Z1214,Z4997,Z1214,Z1214⟩,⟨Z2061,Z5689,Z2061,Z2061⟩,⟨Z2872,(R (R Z6925 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z545 107),(R Z4524 u102 102),(R Z7711 u64 64),(R u107 Z545 107)⟩,⟨Z1401,(R (R Z5227 u87 87) u102 102),Z1401,Z1401⟩,⟨(R u107 Z2239 107),(R Z5818 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7086 u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R Z931 u90 90),Z4745,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u63 Z1588 63),(R Z5374 u102 102),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2510 113),(R Z6314 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,(R (R Z7316 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R (R Z7340 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u28 Z991 28),Z4794,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1660,(R Z5419 u87 87),Z1660,Z1660⟩,⟨(R u113 Z2551 113),(R Z6532 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z4008,(R Z7443 u64 64),Z190⟩,⟨Z1114,Z4928,Z1114,Z1114⟩,⟨(R u109 Z1931 109),(R Z5535 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2764,Z6815,Z2764,Z2764⟩⟩,⟨⟨Z376,Z4330,(R Z7622 u64 64),Z376⟩,⟨Z1245,Z5025,Z1245,Z1245⟩,⟨(R Z2096 u102 102),Z5732,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u49 Z2895 49),(R Z6962 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z618,Z4574,(R (R Z7790 u64 64) u94 94),Z618⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5272,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u45 Z2299 45),Z6012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3378,(R (R Z7177 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u65 Z63 65)⟩,⟨(R u28 Z1009 28),(R Z4816 u87 87),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1756,Z5450,Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z6702,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4066 u87 87),Z7474,(R u65 Z239 65)⟩,⟨(R Z1146 u94 94),Z4947,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2006,(R (R Z5560 u87 87) u102 102),Z2006,Z2006⟩,⟨Z2819,Z6858,Z2819,Z2819⟩⟩,⟨⟨Z402,(R Z4374 u87 87),(R Z7657 u94 94),Z402⟩,⟨Z1306,(R Z5051 u124 124),Z1306,Z1306⟩,⟨Z2179,(R Z5763 u102 102),Z2179,Z2179⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7006 u94 94),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4628 u102 102),Z7833,(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1506,(R Z5304 u124 124),Z1506,Z1506⟩,⟨(R u109 Z2326 109),Z6120,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3491,(R Z7239 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R (R Z7389 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1042,(R Z4860 u102 102),Z1042,Z1042⟩,⟨(R u107 Z1828 107),(R Z5470 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,(R Z6747 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z304,Z4192,(R Z7533 u94 94),Z304⟩,⟨Z1172,(R Z4969 u87 87),Z1172,Z1172⟩,⟨Z2049,(R Z5664 u102 102),Z2049,Z2049⟩,⟨Z2856,Z6895,Z2856,Z2856⟩⟩,⟨⟨(R u78 Z486 78),Z4476,Z7683,(R u78 Z486 78)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5212,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5792 u102 102),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u126 Z3185 126),(R (R Z7060 u16 16) u80 80),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4710 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,(R Z5336 u87 87),Z1575,Z1575⟩,⟨(R Z2482 u110 110),(R (R Z6266 u16 16) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3546,(R (R Z7299 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z173,Z3868,Z7419,Z173⟩,⟨Z1098,Z4883,Z1098,Z1098⟩,⟨Z1876,Z5495,Z1876,Z1876⟩,⟨(R u113 Z2713 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4235,(R Z7597 u94 94),(R Z349 u87 87)⟩,⟨Z1218,(R Z5004 u102 102),Z1218,Z1218⟩,⟨Z2065,Z5698,Z2065,Z2065⟩,⟨Z2876,(R (R Z6929 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z554 107),Z4536,(R Z7770 u94 94),(R u107 Z554 107)⟩,⟨(R Z1408 u92 92),Z5247,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2243 43),(R (R Z5825 u102 102) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3310,Z7112,Z3310,Z3310⟩⟩,⟨⟨Z936,Z4769,Z936,Z936⟩,⟨(R u63 Z1592 63),Z5378,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2514 113),Z6332,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3654,(R (R Z7321 u16 16) u80 80),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R (R Z7327 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z960,(R Z4776 u102 102),Z960,Z960⟩,⟨(R Z1619 u87 87),Z5386,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2519 113),Z6404,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3883,Z7428,Z178⟩,⟨Z1103,Z4890,Z1103,Z1103⟩,⟨Z1884,(R Z5522 u87 87),Z1884,Z1884⟩,⟨(R u113 Z2725 113),Z6786,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z354,(R Z4258 u87 87),(R Z7602 u94 94),Z354⟩,⟨Z1223,(R Z5009 u124 124),Z1223,Z1223⟩,⟨Z2072,Z5711,Z2072,Z2072⟩,⟨Z2881,Z6935,Z2881,Z2881⟩⟩,⟨⟨Z567,Z4553,(R (R Z7775 u64 64) u94 94),Z567⟩,⟨(R u28 (R u26 Z1414 26) 28),(R Z5255 u124 124),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u43 Z2248 43),(R Z5840 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3325,(R Z7138 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R (R Z7347 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z996,Z4802,Z996,Z996⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5425 u87 87),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2556 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4028,(R Z7457 u94 94),(R u1 Z195 1)⟩,⟨Z1125,Z4933,Z1125,Z1125⟩,⟨Z1953,(R Z5542 u87 87),Z1953,Z1953⟩,⟨(R u126 Z2778 126),Z6824,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z382,(R Z4340 u102 102),(R Z7629 u64 64),Z382⟩,⟨(R Z1250 u87 87),(R Z5032 u102 102),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R Z2101 u102 102),Z5743,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2942,(R Z6973 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4580 u124 124),(R (R Z7796 u64 64) u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u28 Z1432 28),(R Z5282 u124 124),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u45 Z2309 45),Z6042,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3432,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R (R Z7377 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1022,Z4839,Z1022,Z1022⟩,⟨(R Z1780 u102 102),Z5457,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2628,(R (R Z6715 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z270,Z4083,(R Z7482 u64 64),Z270⟩,⟨Z1154,Z4955,Z1154,Z1154⟩,⟨(R Z2021 u47 47),(R Z5572 u87 87),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z2838 u87 87) u127 127),Z6866,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4384 u87 87),Z7668,(R u1 Z414 1)⟩,⟨(R u26 Z1312 26),Z5198,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2202 u110 110),Z5770,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u28 Z3067 28),Z7022,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4652,Z7838,(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1514 u94 94),Z5321,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2334 45),(R Z6168 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3500,(R Z7257 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1067,(R Z4865 u124 124),Z1067,Z1067⟩,⟨Z1853,Z5477,Z1853,Z1853⟩,⟨(R Z2676 u124 124),(R (R Z6766 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z320,Z4208,(R Z7569 u94 94),Z320⟩,⟨Z1205,(R Z4974 u87 87),Z1205,Z1205⟩,⟨Z2054,(R Z5669 u124 124),Z2054,Z2054⟩,⟨(R Z2865 u64 64),(R (R Z6917 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4498,(R Z7701 u94 94),(R u78 Z503 78)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z5802,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z7065 u16 16) u80 80),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4737 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 Z1581 63),(R Z5360 u124 124),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u49 Z2491 49),(R (R Z6280 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3613,(R (R Z7305 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R (R Z7332 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z982,(R Z4781 u124 124),Z982,Z982⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5393 u102 102),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2526 49),(R Z6460 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z182,Z3974,(R Z7433 u64 64),Z182⟩,⟨Z1107,(R Z4898 u124 124),Z1107,Z1107⟩,⟨Z1888,(R Z5526 u87 87),Z1888,Z1888⟩,⟨Z2750,(R Z6797 u94 94),Z2750,Z2750⟩⟩,⟨⟨Z360,Z4296,(R Z7611 u64 64),Z360⟩,⟨Z1238,Z5015,Z1238,Z1238⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨Z2885,Z6942,Z2885,Z2885⟩⟩,⟨⟨Z606,(R Z4558 u102 102),(R (R Z7781 u64 64) u94 94),Z606⟩,⟨(R u28 Z1419 28),Z5263,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2252 43),Z5853,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3352,(R Z7142 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R (R (R Z7362 u16 16) u80 80) u94 94),(R u1 Z37 1)⟩,⟨Z1001,Z4806,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5443,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),Z6662,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4037 u124 124),Z7462,(R u65 Z225 65)⟩,⟨Z1133,Z4940,Z1133,Z1133⟩,⟨Z1964,(R Z5546 u87 87),Z1964,Z1964⟩,⟨(R u63 Z2795 63),(R Z6849 u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z389,Z4348,Z7640,Z389⟩,⟨(R u26 Z1255 26),Z5038,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5754,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2978 126),(R Z6981 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4608,Z7810,(R u109 Z659 109)⟩,⟨Z1468,(R (R Z5289 u102 102) u124 124),Z1468,Z1468⟩,⟨(R u109 Z2319 109),(R Z6066 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,Z7194,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z87,Z3799,(R (R (R Z7382 u16 16) u64 64) u80 80),Z87⟩,⟨Z1034,Z4845,Z1034,Z1034⟩,⟨(R u43 Z1789 43),(R Z5461 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,Z6724,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z275 78),(R Z4092 u102 102),(R Z7488 u64 64),(R u78 Z275 78)⟩,⟨Z1160,Z4959,Z1160,Z1160⟩,⟨Z2032,(R (R Z5578 u87 87) u124 124),Z2032,Z2032⟩,⟨Z2843,Z6875,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z443 65),(R Z4400 u87 87),Z7674,(R u65 Z443 65)⟩,⟨(R u26 Z1316 26),Z5202,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2212 43),(R Z5776 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7033 u64 64),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨Z767,Z4676,Z7843,Z767⟩,⟨(R u26 Z1520 26),(R Z5329 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨Z2435,(R (R Z6244 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3519,(R (R Z7264 u64 64) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3858,Z7407,Z159⟩,⟨(R Z1090 u87 87),Z4872,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1862,(R Z5484 u102 102),Z1862,Z1862⟩,⟨(R Z2680 u124 124),(R (R Z6771 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z331,Z4216,Z7574,Z331⟩,⟨Z1211,Z4992,Z1211,Z1211⟩,⟨Z2058,(R Z5682 u102 102),Z2058,Z2058⟩,⟨Z2869,(R (R Z6921 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z522 43),Z4516,Z7706,(R u43 Z522 43)⟩,⟨Z1397,(R Z5224 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2236 107),(R Z5808 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7074,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z921,Z4742,Z921,Z921⟩,⟨(R u63 Z1585 63),Z5367,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2507 113),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R (R (R Z7311 u16 16) u80 80) u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R (R Z7337 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z988 u87 87),Z4790,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u28 Z1630 28),(R Z5405 u124 124),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u49 Z2532 49),Z6484,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3990,Z7440,Z187⟩,⟨Z1111,Z4925,Z1111,Z1111⟩,⟨(R u45 Z1898 45),(R Z5532 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2759 u62 62),Z6812,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z369,Z4324,(R Z7617 u64 64),Z369⟩,⟨Z1242,(R Z5021 u102 102),Z1242,Z1242⟩,⟨Z2093,(R Z5727 u102 102),Z2093,Z2093⟩,⟨Z2889,(R Z6958 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z615 u92 92),Z4568,(R (R Z7786 u64 64) u94 94),(R Z615 u92 92)⟩,⟨(R u28 Z1423 28),(R Z5269 u102 102),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2273 107),Z5972,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3372,(R Z7169 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u1 Z42 1)⟩,⟨Z1005,(R Z4810 u124 124),Z1005,Z1005⟩,⟨Z1749,Z5447,Z1749,Z1749⟩,⟨(R u113 Z2603 113),Z6690,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4056,Z7468,(R u65 Z232 65)⟩,⟨(R Z1142 u94 94),(R Z4944 u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1969,(R Z5554 u87 87),Z1969,Z1969⟩,⟨(R u63 Z2807 63),(R Z6853 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z398,Z4356,(R Z7654 u94 94),Z398⟩,⟨(R Z1302 u90 90),(R Z5044 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2176,(R Z5758 u124 124),Z2176,Z2176⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7003 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z4612 u124 124),Z7823,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1490,Z5299,Z1490,Z1490⟩,⟨(R u109 Z2323 109),Z6088,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R Z7201 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R (R Z7386 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z1039 u92 92),Z4853,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1818 107),Z5467,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2660,Z6736,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z290 78),Z4108,(R Z7511 u64 64),(R u78 Z290 78)⟩,⟨Z1164,(R Z4963 u124 124),Z1164,Z1164⟩,⟨Z2046,Z5659,Z2046,Z2046⟩,⟨Z2850,(R (R Z6885 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4410 u87 87) u124 124),Z7679,(R u26 Z469 26)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5208 u87 87),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u43 Z2222 43),(R Z5789 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7055 u16 16) u80 80),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4696,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5333 u87 87),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z6260 u16 16) u80 80) u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3528,(R (R Z7295 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z164,Z3863,Z7416,Z164⟩,⟨Z1095,(R Z4878 u102 102),Z1095,Z1095⟩,⟨Z1869,Z5490,Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R (R Z6775 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z344,Z4232,Z7584,Z344⟩,⟨Z1215,Z4998,Z1215,Z1215⟩,⟨Z2062,(R Z5690 u124 124),Z2062,Z2062⟩,⟨Z2873,(R (R Z6926 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z547 107),Z4528,(R Z7722 u64 64),(R u107 Z547 107)⟩,⟨Z1403,(R Z5229 u87 87),Z1403,Z1403⟩,⟨(R u107 Z2240 107),(R Z5819 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3304 126),Z7092,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z932,Z4746,Z932,Z932⟩,⟨Z1589,Z5375,Z1589,Z1589⟩,⟨(R u113 Z2511 113),(R Z6316 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,(R (R Z7317 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R (R Z7341 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z992,Z4795,Z992,Z992⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z5420 u87 87),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2552 113),(R Z6578 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,Z4010,(R Z7453 u94 94),Z191⟩,⟨Z1115,(R Z4929 u102 102),Z1115,Z1115⟩,⟨(R u109 Z1936 109),(R Z5536 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 Z2769 126),(R Z6817 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4332,Z7623,(R Z377 u16 16)⟩,⟨Z1246,(R Z5026 u124 124),Z1246,Z1246⟩,⟨(R Z2097 u102 102),Z5733,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u113 Z2921 113),Z6965,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4576,(R Z7791 u94 94),(R u45 Z634 45)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5273,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u45 Z2300 45),(R Z6026 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3388,(R (R (R Z7179 u16 16) u80 80) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R (R Z7371 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1016,(R Z4817 u87 87),Z1016,Z1016⟩,⟨Z1771,(R Z5451 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R Z6705 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,(R Z4068 u87 87),Z7475,Z244⟩,⟨(R Z1147 u94 94),Z4948,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2008,(R (R Z5561 u87 87) u102 102),Z2008,Z2008⟩,⟨(R Z2834 u127 127),Z6859,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4376 u87 87),(R Z7658 u94 94),(R Z403 u80 80)⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5193,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2180,(R Z5764 u102 102),Z2180,Z2180⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7007 u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R Z4630 u102 102),Z7834,(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨Z1507,(R Z5307 u124 124),Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z6124,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3493,Z7240,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1044,Z4861,Z1044,Z1044⟩,⟨(R u107 Z1830 107),(R Z5473 u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2667,(R (R Z6748 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z307,Z4194,(R Z7534 u94 94),Z307⟩,⟨Z1173,(R Z4970 u87 87),Z1173,Z1173⟩,⟨Z2050,Z5665,Z2050,Z2050⟩,⟨Z2859,(R Z6900 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z492 78),(R Z4484 u102 102),(R Z7684 u64 64),(R u78 Z492 78)⟩,⟨(R u26 Z1324 26),Z5213,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2226 107),(R (R Z5793 u102 102) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3186 126),(R (R Z7061 u16 16) u80 80),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1576 63),(R (R Z5337 u87 87) u124 124),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z6270 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3547,(R (R Z7301 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z174,Z3875,Z7420,Z174⟩,⟨Z1099,Z4884,Z1099,Z1099⟩,⟨Z1879,(R Z5496 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2714 113),Z6780,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4236,(R Z7598 u94 94),(R Z350 u87 87)⟩,⟨Z1219,Z5005,Z1219,Z1219⟩,⟨Z2066,(R Z5699 u124 124),Z2066,Z2066⟩,⟨Z2877,(R (R Z6930 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z556 107),Z4538,(R Z7771 u94 94),(R u107 Z556 107)⟩,⟨(R Z1409 u92 92),Z5249,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2244 43),(R Z5828 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7117 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z941,(R Z4770 u87 87),Z941,Z941⟩,⟨Z1599,(R Z5379 u124 124),Z1599,Z1599⟩,⟨(R u113 Z2515 113),Z6334,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3656,(R (R (R Z7323 u16 16) u80 80) u94 94),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3677,(R (R Z7328 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z970,Z4778,Z970,Z970⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5390 u102 102),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),Z6428,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,Z3884,Z7429,Z179⟩,⟨Z1104,(R Z4891 u124 124),Z1104,Z1104⟩,⟨Z1885,(R Z5523 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2726 113),Z6788,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z356,(R Z4260 u87 87),(R Z7603 u94 94),Z356⟩,⟨Z1224,Z5012,Z1224,Z1224⟩,⟨Z2080,Z5712,Z2080,Z2080⟩,⟨Z2882,(R Z6937 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u28 Z568 28),Z4554,(R Z7776 u94 94),(R u28 Z568 28)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5258,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u43 Z2249 43),Z5843,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3328,(R Z7139 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R Z7349 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u28 Z998 28),Z4803,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5426 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4030,(R Z7458 u94 94),(R u1 Z200 1)⟩,⟨Z1127,(R Z4934 u124 124),Z1127,Z1127⟩,⟨Z1955,(R (R Z5543 u87 87) u102 102),Z1955,Z1955⟩,⟨(R Z2783 u102 102),Z6825,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z383,Z4342,(R Z7631 u64 64),Z383⟩,⟨(R Z1251 u87 87),(R (R Z5033 u102 102) u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5744 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,Z6976,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4592 u102 102),Z7798,(R u109 (R u78 Z653 78) 109)⟩,⟨(R u28 Z1433 28),(R Z5286 u102 102),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u45 Z2310 45),Z6044,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3433,Z7190,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R (R Z7378 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1027,(R Z4841 u102 102),Z1027,Z1027⟩,⟨Z1781,Z5458,Z1781,Z1781⟩,⟨Z2645,Z6719,Z2645,Z2645⟩⟩,⟨⟨(R Z271 u14 14),Z4084,Z7483,(R Z271 u14 14)⟩,⟨Z1155,Z4956,Z1155,Z1155⟩,⟨(R Z2022 u47 47),(R Z5573 u87 87),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6868 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4388 u87 87),Z7669,(R u65 Z434 65)⟩,⟨(R u26 Z1313 26),Z5199,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2203 u110 110),(R Z5771 u124 124),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3073 u64 64),Z7023,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4656,Z7840,(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1515 u94 94),Z5322,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3501,(R Z7259 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7399,Z139⟩,⟨Z1077,(R Z4868 u102 102),Z1077,Z1077⟩,⟨Z1856,(R Z5478 u124 124),Z1856,Z1856⟩,⟨Z2677,(R (R Z6767 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z323,Z4210,Z7571,Z323⟩,⟨Z1208,(R Z4975 u87 87),Z1208,Z1208⟩,⟨Z2055,Z5676,Z2055,Z2055⟩,⟨(R Z2866 u64 64),(R (R Z6918 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4500,(R Z7702 u94 94),(R Z509 u90 90)⟩,⟨(R u28 Z1362 28),Z5218,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2232 107),Z5803,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7066 u16 16) u80 80),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z883,Z4739,Z883,Z883⟩,⟨(R u63 Z1582 63),Z5363,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2495 49),(R (R Z6284 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3614,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R (R Z7334 u16 16) u80 80) u94 94),(R u65 Z21 65)⟩,⟨(R Z983 u87 87),(R Z4785 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1625,Z5399,Z1625,Z1625⟩,⟨(R u49 Z2528 49),Z6462,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z184,Z3976,(R Z7435 u94 94),Z184⟩,⟨Z1108,Z4921,Z1108,Z1108⟩,⟨Z1889,(R Z5527 u87 87),Z1889,Z1889⟩,⟨(R Z2756 u62 62),Z6806,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z363,(R Z4314 u87 87),Z7612,Z363⟩,⟨Z1239,Z5016,Z1239,Z1239⟩,⟨Z2084,Z5721,Z2084,Z2084⟩,⟨Z2886,Z6944,Z2886,Z2886⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4560 u102 102),(R Z7782 u94 94),(R (R Z612 u80 80) u92 92)⟩,⟨(R u28 Z1420 28),Z5264,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2269 107),(R Z5854 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3353,(R (R Z7144 u64 64) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R (R (R Z7363 u16 16) u80 80) u94 94),(R u1 Z38 1)⟩,⟨Z1002,Z4807,Z1002,Z1002⟩,⟨Z1731,Z5444,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4038 u124 124),Z7463,(R u65 Z226 65)⟩,⟨Z1134,Z4941,Z1134,Z1134⟩,⟨Z1965,(R Z5547 u87 87),Z1965,Z1965⟩,⟨(R u63 Z2796 63),(R Z6850 u94 94),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z391,Z4350,Z7641,Z391⟩,⟨Z1292,(R Z5039 u124 124),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5755,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2989 126),(R Z6983 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4609 u124 124),(R Z7816 u64 64),(R u109 Z660 109)⟩,⟨Z1471,Z5293,Z1471,Z1471⟩,⟨(R u109 Z2320 109),(R Z6068 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,Z7196,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R (R Z7383 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z1036 u92 92),(R Z4846 u124 124),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u43 Z1801 43),Z5464,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2650,Z6725,Z2650,Z2650⟩⟩,⟨⟨(R u78 Z281 78),Z4096,(R Z7492 u94 94),(R u78 Z281 78)⟩,⟨Z1161,Z4960,Z1161,Z1161⟩,⟨Z2038,(R (R Z5581 u87 87) u124 124),Z2038,Z2038⟩,⟨Z2844,(R Z6877 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z449 65),(R Z4402 u87 87),Z7675,(R u65 Z449 65)⟩,⟨(R u26 Z1317 26),Z5203,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2213 43),Z5779,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7035 u64 64),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z772 u80 80),Z4678,(R Z7845 u64 64),(R Z772 u80 80)⟩,⟨Z1521,(R Z5330 u87 87),Z1521,Z1521⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6246 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3521,(R Z7282 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z7411,Z160⟩,⟨(R Z1091 u87 87),(R Z4873 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1863,(R (R Z5485 u102 102) u124 124),Z1863,Z1863⟩,⟨Z2681,(R (R Z6772 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z333,Z4220,Z7576,Z333⟩,⟨Z1212,Z4993,Z1212,Z1212⟩,⟨Z2059,(R Z5683 u102 102),Z2059,Z2059⟩,⟨Z2870,(R (R (R Z6923 u16 16) u80 80) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z531 43),Z4520,Z7708,(R u43 Z531 43)⟩,⟨Z1398,(R Z5225 u87 87),Z1398,Z1398⟩,⟨(R u107 Z2237 107),(R Z5811 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7077,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z922,(R Z4743 u102 102),Z922,Z922⟩,⟨Z1586,Z5368,Z1586,Z1586⟩,⟨(R u113 Z2508 113),Z6302,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R (R Z7314 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R (R Z7338 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z989,(R Z4791 u102 102),Z989,Z989⟩,⟨(R u28 Z1636 28),(R Z5409 u124 124),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2549 113),(R Z6490 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z188,(R Z3996 u87 87),Z7441,Z188⟩,⟨Z1112,Z4926,Z1112,Z1112⟩,⟨(R u45 Z1899 45),(R Z5533 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2760 u62 62),Z6813,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z372,Z4326,Z7618,Z372⟩,⟨Z1243,Z5023,Z1243,Z1243⟩,⟨Z2094,(R Z5728 u102 102),Z2094,Z2094⟩,⟨Z2892,Z6959,Z2892,Z2892⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4570,(R Z7787 u94 94),(R (R Z616 u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5270,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2275 107),(R Z5994 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,(R (R Z7173 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R (R (R Z7367 u16 16) u80 80) u94 94),(R u1 Z45 1)⟩,⟨(R u28 Z1006 28),(R Z4814 u87 87),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R Z6698 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4062,Z7469,(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),Z4945,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1996,(R Z5555 u87 87),Z1996,Z1996⟩,⟨Z2810,(R (R Z6855 u64 64) u94 94),Z2810,Z2810⟩⟩,⟨⟨(R Z400 u80 80),(R Z4358 u124 124),(R Z7655 u94 94),(R Z400 u80 80)⟩,⟨(R Z1304 u90 90),Z5047,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2177,(R Z5761 u102 102),Z2177,Z2177⟩,⟨(R u43 Z3009 43),(R Z7004 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4624 u102 102),(R Z7826 u64 64),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1492,(R Z5300 u124 124),Z1492,Z1492⟩,⟨(R u109 Z2324 109),(R Z6098 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,Z7227,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨(R Z1040 u92 92),(R Z4856 u124 124),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1819 107),Z5468,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2661,(R Z6739 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R Z296 u102 102),(R Z4110 u124 124),(R Z7531 u94 94),(R Z296 u102 102)⟩,⟨Z1165,(R Z4967 u87 87),Z1165,Z1165⟩,⟨Z2047,(R Z5660 u124 124),Z2047,Z2047⟩,⟨Z2852,Z6889,Z2852,Z2852⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4412 u87 87) u124 124),(R Z7681 u64 64),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5210,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u43 Z2223 43),(R Z5790 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3150 109),(R (R Z7056 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z776,(R Z4698 u124 124),Z776,Z776⟩,⟨Z1572,(R Z5334 u87 87),Z1572,Z1572⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6262 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3540,(R (R Z7296 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z165,Z3864,Z7417,Z165⟩,⟨Z1096,(R Z4879 u102 102),Z1096,Z1096⟩,⟨Z1874,(R Z5491 u124 124),Z1874,Z1874⟩,⟨(R u113 Z2708 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4233,Z7585,(R Z347 u87 87)⟩,⟨Z1216,(R Z4999 u124 124),Z1216,Z1216⟩,⟨Z2063,Z5694,Z2063,Z2063⟩,⟨Z2874,(R (R Z6927 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z548 107),Z4532,(R Z7732 u64 64),(R u107 Z548 107)⟩,⟨Z1404,(R Z5230 u87 87),Z1404,Z1404⟩,⟨(R u107 Z2241 107),(R Z5823 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3305 126),(R Z7098 u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4747,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u63 Z1590 63),Z5376,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2512 113),Z6328,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3652,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z993,(R Z4796 u124 124),Z993,Z993⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z5422 u87 87),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2553 113),(R Z6580 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z192,Z4012,(R Z7454 u94 94),Z192⟩,⟨Z1121,Z4930,Z1121,Z1121⟩,⟨(R Z1939 u102 102),(R Z5537 u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2771 126),(R Z6820 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4334,(R Z7626 u64 64),(R Z378 u16 16)⟩,⟨Z1247,(R Z5029 u102 102),Z1247,Z1247⟩,⟨(R Z2098 u102 102),Z5738,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u113 Z2928 113),Z6966,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4577 u124 124),(R Z7792 u94 94),(R u45 Z637 45)⟩,⟨(R u28 (R u26 Z1428 26) 28),(R Z5274 u124 124),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u45 Z2301 45),(R Z6028 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3392,(R (R Z7182 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R (R Z7373 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1018,(R (R Z4818 u87 87) u102 102),Z1018,Z1018⟩,⟨Z1772,Z5454,Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R Z6708 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z4080,(R Z7478 u64 64),Z247⟩,⟨Z1149,(R Z4949 u124 124),Z1149,Z1149⟩,⟨(R Z2017 u47 47),(R (R (R Z5563 u87 87) u102 102) u124 124),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6862 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4378 u87 87),(R (R Z7659 u64 64) u94 94),(R Z404 u80 80)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5194 u87 87),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2195,(R (R Z5765 u102 102) u124 124),Z2195,Z2195⟩,⟨(R u107 Z3041 107),(R (R Z7008 u64 64) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,(R Z4632 u102 102),Z7835,Z724⟩,⟨Z1509,Z5315,Z1509,Z1509⟩,⟨(R (R u109 Z2328 109) u110 110),Z6148,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3495,Z7242,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R (R Z7392 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1063,Z4862,Z1063,Z1063⟩,⟨Z1837,Z5474,Z1837,Z1837⟩,⟨Z2670,Z6758,Z2670,Z2670⟩⟩,⟨⟨Z308,Z4196,(R Z7536 u94 94),Z308⟩,⟨Z1201,(R (R Z4971 u87 87) u102 102),Z1201,Z1201⟩,⟨Z2051,Z5666,Z2051,Z2051⟩,⟨(R Z2861 u64 64),(R (R Z6901 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4488,(R Z7686 u64 64),(R u78 Z496 78)⟩,⟨(R u26 Z1325 26),(R Z5214 u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2227 107),Z5797,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3189 126),(R (R Z7062 u16 16) u80 80),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4734,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1577,Z5352,Z1577,Z1577⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z6272 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3591,(R (R Z7302 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z175,Z3880,Z7421,Z175⟩,⟨Z1100,Z4885,Z1100,Z1100⟩,⟨Z1880,(R Z5500 u124 124),Z1880,Z1880⟩,⟨(R u113 Z2718 113),Z6781,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4240,(R Z7599 u94 94),(R Z351 u87 87)⟩,⟨Z1220,Z5006,Z1220,Z1220⟩,⟨Z2067,(R Z5702 u124 124),Z2067,Z2067⟩,⟨Z2878,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z557 107),Z4540,(R Z7772 u94 94),(R u107 Z557 107)⟩,⟨(R Z1410 u92 92),(R Z5250 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2245 43),(R (R Z5829 u102 102) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3317,Z7120,Z3317,Z3317⟩⟩,⟨⟨Z957,Z4772,Z957,Z957⟩,⟨Z1601,(R Z5382 u102 102),Z1601,Z1601⟩,⟨(R u113 Z2516 113),Z6336,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3671,(R (R Z7324 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34359 ok34359)
