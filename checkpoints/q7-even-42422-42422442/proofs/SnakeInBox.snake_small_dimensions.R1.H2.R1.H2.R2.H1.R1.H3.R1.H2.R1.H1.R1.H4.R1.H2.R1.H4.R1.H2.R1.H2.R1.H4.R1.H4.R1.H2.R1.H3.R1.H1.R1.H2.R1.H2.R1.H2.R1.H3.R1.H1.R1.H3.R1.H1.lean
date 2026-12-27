import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s39007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 846768000416923684) (lf 57349)) (node (lf 1053944578863022218) (lf 102266124582956) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 125908377247941) (lf 1008908579434659898) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 8707628889501600137224) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885787659) (lf 3490133) (lf 846777896155938854) (lf 2885787659)) (node (lf 62126769446953) (lf 131955086458956) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695823) (lf 950340894362599432) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 1062930883167813644) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1532059) (lf 12215148598) (lf 7231952435987167510576) (lf 1532059)) (node (lf 7010591510958326464662) (lf 918821193724297246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777863) (lf 1044957720103157796) (lf 1777863) (lf 1777863)) (node (lf 16175145137) (lf 130854501072908) (lf 16175145137) (lf 16175145137))) (node (node (lf 8486322021408760414342) (lf 107214598537270) (lf 1098979471933440056) (lf 8486322021408760414342)) (node (lf 34638576148527) (lf 1144014369366392878) (lf 34638576148527) (lf 34638576148527)) (node (lf 1040479) (lf 134154580099188) (lf 1040479) (lf 1040479)) (node (lf 9187586568371679461560) (lf 8781695092272004923406) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597579) (lf 3227943) (lf 846773497975144484) (lf 1597579)) (node (lf 130303739125925) (lf 13825065006) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 8265069192104676802624) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 7010591485112017682440) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43433863667727) (lf 3178857) (lf 6789194546121779052586) (lf 43433863667727)) (node (lf 3691405331) (lf 136354475212896) (lf 3691405331) (lf 3691405331)) (node (lf 44535523156041) (lf 116009482878988) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 828753594659684364) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399830) (lf 16107462768) (lf 882802289357127728) (lf 10551960982613777399830)) (node (lf 106115288719529) (lf 864783491727212584) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901717) (lf 950367284923760682) (lf 8120901717) (lf 8120901717)) (node (lf 7852679253) (lf 1099008059235991564) (lf 7852679253) (lf 7852679253))) (node (node (lf 31338833158153) (lf 109964250021960) (lf 134153036005456) (lf 31338833158153)) (node (lf 140200551866527) (lf 1144024264971190318) (lf 140200551866527) (lf 140200551866527)) (node (lf 876645) (lf 801715503818178568) (lf 876645) (lf 876645)) (node (lf 1711436586065690716) (lf 6789149498030877360148) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 8781478931584518651940) (lf 11074084997)) (node (lf 34637904994343) (lf 12214829110) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262138234951729288) (lf 1144019866925105216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 8707718961494147710984) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435924489) (lf 3482023) (lf 828755795293700138) (lf 5435924489)) (node (lf 3422855189) (lf 837756396002197534) (lf 3422855189) (lf 3422855189)) (node (lf 62128917192777) (lf 129756532932620) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 1071950177184858124) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 319523) (lf 954870333990141982) (lf 9002839868166017318962) (lf 319523)) (node (lf 103916399648923) (lf 8855301938875533361192) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007643) (lf 122607358312496) (lf 1007643) (lf 1007643)) (node (lf 8523817079) (lf 7010528438015769264142) (lf 8523817079) (lf 8523817079))) (node (node (lf 128104447402121) (lf 139648916504700) (lf 1062977062656868432) (lf 128104447402121)) (node (lf 106115691421881) (lf 139646433460270) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990819) (lf 8559928836122088685576) (lf 1990819) (lf 1990819)) (node (lf 140204578824383) (lf 7231916391796985692180) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 1071946878650286116) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 123158187999296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 8855446074954330406990) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 103363622584332) (lf 15906726091) (lf 15906726091))) (node (node (lf 116558232961156) (lf 3506557) (lf 1044928579018293290) (lf 116558232961156)) (node (lf 105015777091763) (lf 7084387480700872769566) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 116008409497620) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 97861903990796) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1026913085091496068) (lf 1144021519279570988) (lf 1044938479991849016) (lf 1026913085091496068)) (node (lf 106115557187757) (lf 1008898683830009896) (lf 106115557187757) (lf 106115557187757)) (node (lf 9224371956932425629850) (lf 116011094704184) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466033208) (lf 9002839848374808018958) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8560118009301034107016) (lf 139648580960286) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1581233) (lf 8855301948771138011194) (lf 1581233) (lf 1581233)) (node (lf 15638241445) (lf 738665111048454152) (lf 15638241445) (lf 15638241445)) (node (lf 136355549806784) (lf 855787293226024980) (lf 136355549806784) (lf 136355549806784))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 6494019616045590200356) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 113261241024556) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412634141899923931268) (lf 9372062984415078187066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 846773496096096264) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3375457) (lf 8707691956389057855526) (lf 13624270987)) (node (lf 106114751766697) (lf 116562057658446) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929465358) (lf 950356287525617672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 801730896981164044) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12550627475) (lf 12483584058) (lf 8781478938181588418608) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 9371873817837565493278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023635) (lf 1099000915631702052) (lf 2023635) (lf 2023635)) (node (lf 16577896691) (lf 1062953972912341004) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338833174565) (lf 102265521143866) (lf 9003074058645175894072) (lf 31338833174565)) (node (lf 69823216705583) (lf 102262903357486) (lf 69823216705583) (lf 69823216705583)) (node (lf 2089183) (lf 1062965523690389572) (lf 2089183) (lf 2089183)) (node (lf 8389615723) (lf 6493992585651732906004) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1089541) (lf 3162411) (lf 9002803831672416895012) (lf 1089541)) (node (lf 130304812916909) (lf 16643981358) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874249) (lf 9371873836529263165504) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 8707691939896383438856) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 927828394254614662) (lf 3178861) (lf 792726998274670634) (lf 927828394254614662)) (node (lf 102816619585683) (lf 16107143280) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412361) (lf 122606955347980) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574767) (lf 1044926379994693644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671579287) (lf 1335420) (lf 1062946276331094064) (lf 10671579287)) (node (lf 1116998273120780456) (lf 1116985074618056744) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101272277) (lf 1062972119015325738) (lf 15101272277) (lf 15101272277)) (node (lf 8121131093) (lf 846766899428884494) (lf 8121131093) (lf 8121131093))) (node (node (lf 57728186064937) (lf 1117004870861127756) (lf 1099008064067895404) (lf 57728186064937)) (node (lf 9371810785588751548574) (lf 1117005965339246638) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925349) (lf 74772159496200) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902529118) (lf 6567806583544469602324) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 103365099520036) (lf 13221798021)) (node (lf 61027123601455) (lf 112162668904506) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302231115) (lf 918844283468480584) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 1062924286098538504) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1225023082331226124) (lf 3408249) (lf 855787294702420010) (lf 1225023082331226124)) (node (lf 7852204069) (lf 954849988058660894) (lf 7852204069) (lf 7852204069)) (node (lf 696403) (lf 950356287928270862) (lf 696403) (lf 696403)) (node (lf 1080995317913796814) (lf 103365904564236) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1368227) (lf 89620801880094) (lf 1071960077353467954) (lf 1368227)) (node (lf 105015911276715) (lf 7527172394363048755240) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810635) (lf 1098994319367241776) (lf 1810635) (lf 1810635)) (node (lf 17114800375) (lf 6789194530728616263694) (lf 17114800375) (lf 17114800375))) (node (node (lf 101716168319113) (lf 10603577374) (lf 1099008059235991632) (lf 101716168319113)) (node (lf 12953575601) (lf 9150449851752004452406) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 6567707497755597504520) (lf 7852597349) (lf 7852597349)) (node (lf 17114800353) (lf 9002803822876323872788) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 4899282953) (lf 3424585) (lf 9003074047650059616292) (lf 4899282953)) (node (lf 62125695688749) (lf 139650862661696) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344237589254090412032012) (lf 9150593983432754987092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1071934784021839884) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691241495) (lf 3408255) (lf 8781713122063677227050) (lf 3691241495)) (node (lf 105015777091751) (lf 9371783745845017919518) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1004393987374891044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 103366441500684) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88858040197222780681601030) (lf 107214866432046) (lf 7231979461982978293816) (lf 88858040197222780681601030)) (node (lf 105565801365676) (lf 8855274919476792344620) (lf 105565801365676) (lf 105565801365676)) (node (lf 8389402717) (lf 1044957721445335096) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554745) (lf 1062952875682791438) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 58827026571307) (lf 102265856147496) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663171) (lf 7600959380553625829434) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 6494001586253917896712) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 7231979442191768993812) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 7010528450110397169700) (lf 1335429)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302198343) (lf 8265042170506912530496) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642341) (lf 8560081958509419560968) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167489035) (lf 3490145) (lf 1062952877293404198) (lf 5167489035)) (node (lf 105564995944616) (lf 13825441870) (lf 105564995944616) (lf 105564995944616)) (node (lf 113813078204559) (lf 950360685572194312) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057627309) (lf 882795691481792524) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12684845205) (lf 13087801408) (lf 103365904826416) (lf 12684845205)) (node (lf 3825655849) (lf 9150593953745941037086) (lf 3825655849) (lf 3825655849)) (node (lf 1826967) (lf 116011094556710) (lf 1826967) (lf 1826967)) (node (lf 16577880243) (lf 127550328799244) (lf 16577880243) (lf 16577880243))) (node (node (lf 26940786663433) (lf 918841539252813888) (lf 1062953978281427006) (lf 26940786663433)) (node (lf 69823216672799) (lf 954868679756480558) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 1062977069569114216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816747) (lf 7010501419716539875348) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 801730898994544676) (lf 4630585349)) (node (lf 1062946280693907620) (lf 105565330604086) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 110514274869385) (lf 954868682440998976) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 103363220471816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927828394254614662) (lf 3342701) (lf 6789203553321033809962) (lf 927828394254614662)) (node (lf 837769598262853778) (lf 17046683772) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223439) (lf 116010825220108) (lf 6510223439) (lf 6510223439)) (node (lf 110621361578709332567834670) (lf 801734195516096524) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12819095695) (lf 878296495940796446) (lf 8781695110963702595632) (lf 12819095695)) (node (lf 1531963) (lf 7600878305864728363048) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1004400585250062384) (lf 16711950553) (lf 16711950553)) (node (lf 136905641205973) (lf 8781388847497343172622) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101716168335525) (lf 1080980471888609364) (lf 1044939574134571070) (lf 101716168335525)) (node (lf 1581121) (lf 1144030862041055278) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 5460875831733246869512) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 7231889370199221420052) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 1098981674178215972) (lf 2617368583)) (node (lf 34637770743823) (lf 131953878499386) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980235) (lf 9372062992111659581512) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579047833768) (lf 8781695088973470040072) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013707411) (lf 3506553) (lf 1062952877561839658) (lf 12013707411)) (node (lf 1499191) (lf 86869740470302) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 122605076611086) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 1044931877552914444) (lf 1974385) (lf 1974385))) (node (node (lf 3020234789) (lf 837761900606865448) (lf 9002866889763781591090) (lf 3020234789)) (node (lf 102816351084699) (lf 7822338313941447966760) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 122608164421682) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 792711605111881742) (lf 16577880247) (lf 16577880247))) (node (node (lf 128105521225897) (lf 109961766567966) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953559225) (lf 954863184882860086) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 8707529810309797806088) (lf 7315693637) (lf 7315693637)) (node (lf 16712081633) (lf 801722102901522452) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 92368171745412) (lf 3359055) (lf 8707628905994274553894) (lf 92368171745412)) (node (lf 62126769446959) (lf 123158724870216) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871749) (lf 1117009264142909524) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 792714901499052044) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 3539327) (lf 846774598292095024) (lf 12282224791)) (node (lf 135802102669479) (lf 8855301933377975222302) (lf 135802102669479) (lf 135802102669479)) (node (lf 680007) (lf 1004399484933111844) (lf 680007) (lf 680007)) (node (lf 16175194349) (lf 1044936275599491084) (lf 16175194349) (lf 16175194349))) (node (node (lf 88859811120685952352403462) (lf 136347495456814) (lf 8781505964177399201848) (lf 88859811120685952352403462)) (node (lf 35738356244511) (lf 8855392013067104190508) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 1099000916973879352) (lf 15101305045) (lf 15101305045)) (node (lf 16712114393) (lf 8707718964792682594318) (lf 16712114393) (lf 16712114393))) (node (node (lf 90068884532266470469812234) (lf 113260972589096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115941660810297348) (lf 8855355991966666555450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 747672310303211528) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9002866873271107174420) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 8781415881189735350308) (lf 1335431)) (node (lf 97318390292645) (lf 12482723886) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503843527) (lf 8265060184905422045248) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 801715505831755784) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3195235) (lf 1044926379995037734) (lf 1171471)) (node (lf 131954281685160) (lf 136353669906516) (lf 131954281685160) (lf 131954281685160)) (node (lf 999912930287337614) (lf 122604673957896) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855504637150434525356) (lf 1071946878649925644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832607381) (lf 13826023502) (lf 1098981674983522352) (lf 14832607381)) (node (lf 4362543145) (lf 1116979577328959518) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002143725928598) (lf 950357389318963242) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867123) (lf 1062977062656868364) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 57727112241161) (lf 107215269625920) (lf 1062957276816310340) (lf 57727112241161)) (node (lf 140200686117051) (lf 105561438289966) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305049) (lf 738665108095467528) (lf 15101305049) (lf 15101305049)) (node (lf 1144052310303654074) (lf 8707601874500905631764) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 7010591500505180471332) (lf 2483200005)) (node (lf 26941189349415) (lf 116560447045686) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 1080969472007602240) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 1098981672299167752) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288457225) (lf 3375473) (lf 9002812842170206535722) (lf 3288457225)) (node (lf 8929061901273685835922) (lf 8264898036627138740254) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436448841) (lf 122608297689100) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090831) (lf 882798990016725004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1843359) (lf 878301993499017246) (lf 846777896961245234) (lf 1843359)) (node (lf 105016045559987) (lf 7527136365566029725736) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 122608164405296) (lf 1007709) (lf 1007709)) (node (lf 1117027414004498644) (lf 747675608838094862) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 97318121824393) (lf 1144037463741677664) (lf 9003083069142965534782) (lf 97318121824393)) (node (lf 175926223028280) (lf 1144037459110920238) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 6789041405042750504968) (lf 1990891) (lf 1990891)) (node (lf 17114783983) (lf 6567833605142233874452) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 8781505953182282924068) (lf 13355786375)) (node (lf 61027123585063) (lf 109964048269376) (lf 61027123585063) (lf 61027123585063)) (node (lf 8634004080183119200394) (lf 9371900864724097204300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 765690004797243404) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3375485) (lf 8707718980185845383210) (lf 1220629)) (node (lf 34638307680295) (lf 7527091324072197799966) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 950352989795991572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 828760191729549324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 125905424130181) (lf 107213926809644) (lf 9003074055346641010738) (lf 125905424130181)) (node (lf 9224227824150620029082) (lf 8265069178910537269288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728667) (lf 1062965522482430002) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 9002803819577788989454) (lf 2039929) (lf 2039929))) (node (node (lf 8560118009301034123428) (lf 123155906297886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1581245) (lf 1116992771468492854) (lf 1581245) (lf 1581245)) (node (lf 6778560549) (lf 6567779555349635563528) (lf 6778560549) (lf 6778560549)) (node (lf 139654621692096) (lf 7010591491709087449108) (lf 139654621692096) (lf 139654621692096)))) (node (node (node (lf 109962438189190) (lf 3490127) (lf 8707655927592038826022) (lf 109962438189190)) (node (lf 4362477613) (lf 139651399532616) (lf 4362477613) (lf 4362477613)) (node (lf 129756131049668) (lf 1117024657305698416) (lf 129756131049668) (lf 129756131049668)) (node (lf 68727060930605) (lf 855765297221763084) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3959676955) (lf 13087637548) (lf 8707664940288851722288) (lf 3959676955)) (node (lf 100617327796375) (lf 9150485867354883948574) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 1004403882979688484) (lf 581655) (lf 581655)) (node (lf 16175194289) (lf 107764756545548) (lf 16175194289) (lf 16175194289))) (node (node (lf 127005875298439) (lf 13087244334) (lf 8781532985775163473976) (lf 127005875298439)) (node (lf 69823350956087) (lf 864791188308672558) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 127557510332520) (lf 1810645) (lf 1810645)) (node (lf 16712016089) (lf 1062927584633421838) (lf 16712016089) (lf 16712016089))) (node (node (lf 837764100167843978) (lf 11275305000) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713432342661) (lf 9150512904345811009594) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 6789167505832317108232) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 8707908119275567382548) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3408145) (lf 7010510435711887654948) (lf 90119)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 9371954898024021098554) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 9002776794681489833992) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3359067) (lf 7010591501604692099110) (lf 2885804043)) (node (lf 7583703081) (lf 136353133035596) (lf 7583703081) (lf 7583703081)) (node (lf 61028331806735) (lf 1004384089891045384) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 1098959680723648524) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671579283) (lf 12214362166) (lf 828759093828583472) (lf 10671579283)) (node (lf 9076653869361651925158) (lf 9371864810638310735902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 1062965521542905892) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587504) (lf 134153036005388) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1035927981061849222) (lf 918841538850160698) (lf 8707908139066776682552) (lf 1035927981061849222)) (node (lf 34638576148511) (lf 864793387331960878) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 134155385405556) (lf 778271) (lf 778271)) (node (lf 2056315) (lf 9003056021156922195982) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 3260711) (lf 792723699739787300) (lf 1335443)) (node (lf 130304812884139) (lf 14227767342) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729796874309) (lf 8855365002464456196160) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 7231952413996934955016) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955787) (lf 3211625) (lf 846773498377797674) (lf 113810124955787)) (node (lf 7717969971) (lf 15033401440) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 122606552645644) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929839) (lf 103365233393676) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10551960982613777399822) (lf 16107724912) (lf 8560172052492199690288) (lf 10551960982613777399822)) (node (lf 136902151184567) (lf 927833887449923624) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288969) (lf 116009885892650) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867109) (lf 1099009158747635724) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 57728185999397) (lf 1008918477656555596) (lf 1062977068025610344) (lf 57728185999397)) (node (lf 140200551833759) (lf 927853678659469358) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 828737101985054728) (lf 876647) (lf 876647)) (node (lf 1711436585663037532) (lf 7010510426915794632724) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 9002839860469435924516) (lf 13221568645)) (node (lf 26941189316623) (lf 139650191573046) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874296258696) (lf 7822338331533634011208) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803241) (lf 882780299124572168) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5436219405) (lf 3506545) (lf 8560118005998136262698) (lf 5436219405)) (node (lf 7852154917) (lf 864777994169073694) (lf 7852154917) (lf 7852154917)) (node (lf 6510223433) (lf 129757338238988) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452495) (lf 1098971775351734284) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 352291) (lf 1080971123556745246) (lf 855787295239290930) (lf 352291)) (node (lf 138001394393267) (lf 9150449844055423057960) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608356753915930) (lf 1044951123838697520) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147447) (lf 765690007347609614) (lf 8121147447) (lf 8121147447))) (node (node (lf 101716705222821) (lf 139651063988348) (lf 1071984262045827152) (lf 101716705222821)) (node (lf 12953575613) (lf 7084387493895012302902) (lf 12953575613) (lf 12953575613)) (node (lf 8929278100447367282850) (lf 6051198663690790535176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 792714903646765076) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 1098968476817162276) (lf 13356032135)) (node (lf 1450033) (lf 131954281152576) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 1008919574550937678) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 855761998686830604) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3539325) (lf 1062942977796210730) (lf 1237015)) (node (lf 101717107957927) (lf 8264979101420431556638) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 1044951121959649300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 1044932977064558604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1026915284114751620) (lf 100066497314862) (lf 1062952878501363768) (lf 1026915284114751620)) (node (lf 12953559227) (lf 9371954888128416448552) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 1004407182856798264) (lf 1810525) (lf 1810525)) (node (lf 13872496543862660726840) (lf 855787292823371790) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1400875) (lf 94569274638376) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 9150449853951027707962) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 8560027915313891016712) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 103364025778196) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 6567806592340562624548) (lf 1106053)) (node (lf 24741897609229) (lf 116559775957036) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 1144016568390221882) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 7010555456314998652936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3408225) (lf 855787294433984550) (lf 11476885643)) (node (lf 132503030833321) (lf 123159127523406) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929432590) (lf 1004399483054063624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 828752495148040204) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12550627467) (lf 12482797626) (lf 9002839867066505691184) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 8855392005370522796062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 950352991003951142) (lf 1728663) (lf 1728663)) (node (lf 16846332147) (lf 1098982770468175884) (lf 16846332147) (lf 16846332147))) (node (node (lf 22542605918217) (lf 107214866972730) (lf 882809993186279486) (lf 22542605918217)) (node (lf 69823216705567) (lf 1144016568389681198) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826975) (lf 1098994320709419076) (lf 1826975) (lf 1826975)) (node (lf 8389615675) (lf 6567779561946705330196) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 3195179) (lf 6789203550022498926628) (lf 872488965)) (node (lf 130304812884133) (lf 1015854) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485877828) (lf 8265096213702441074752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 9002839845076273135624) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113259295359110) (lf 3195245) (lf 8560081977201117233194) (lf 113259295359110)) (node (lf 133603213631667) (lf 139654083887216) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434569) (lf 116010288283660) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 1062940778772611084) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671579279) (lf 1597564) (lf 1071953475720052784) (lf 10671579279)) (node (lf 136352328261814) (lf 92367298609192) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 1071972721200316458) (lf 14564368585) (lf 14564368585)) (node (lf 68727329300565) (lf 738668409583337486) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 57727649128457) (lf 112161125793868) (lf 882809985938522174) (lf 57727649128457)) (node (lf 1144019871287689374) (lf 113258019799086) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990885) (lf 1044909887320064008) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902398014) (lf 6789167512429386874900) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 882795696851320965) (lf 3506491) (lf 1044938478649671716) (lf 882795696851320965)) (node (lf 34637770743847) (lf 113262180548666) (lf 34637770743847) (lf 34637770743847)) (node (lf 7181295691) (lf 8855446071655795523656) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063144) (lf 1071931485487497224) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1225023082331226120) (lf 3424633) (lf 882808892466692138) (lf 1225023082331226120)) (node (lf 7852204053) (lf 1008893184392413214) (lf 7852204053) (lf 7852204053)) (node (lf 1745107) (lf 116011094360078) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374734) (lf 855780690384781324) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1400995) (lf 107212987924510) (lf 1098981675117740082) (lf 1400995)) (node (lf 138001528610995) (lf 7822320299542938452008) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056413) (lf 950360688390766642) (lf 2056413) (lf 2056413)) (node (lf 16712130791) (lf 846773496498749454) (lf 16712130791) (lf 16712130791))) (node (node (lf 128105521160357) (lf 100066161770526) (lf 8781713156148537688168) (lf 128105521160357)) (node (lf 12953575601) (lf 7527172402059630149686) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 6789068426640514777096) (lf 7047258181) (lf 7047258181)) (node (lf 17114800321) (lf 6789203541226405904404) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 9740205152082650513412) (lf 3457353) (lf 6494019617145101828134) (lf 9740205152082650513412)) (node (lf 35737416622121) (lf 112163608428616) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827885064449117683724) (lf 1008922873085821012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 1098956382188716044) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546515) (lf 3441023) (lf 9003074050948594499626) (lf 10671546515)) (node (lf 105015777091735) (lf 7379562407478526738462) (lf 105015777091735) (lf 105015777091735)) (node (lf 729159) (lf 950352990869733412) (lf 729159) (lf 729159)) (node (lf 13577312605488242360368) (lf 855785088431357964) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88859811120685952419553314) (lf 107215269134382) (lf 855785089639366712) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1062965522885083192) (lf 6241820749) (lf 6241820749)) (node (lf 16712130793) (lf 1071960074937548814) (lf 16712130793) (lf 16712130793))) (node (node (lf 90067113590792198824411146) (lf 105564391079976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1613893) (lf 8265042167208377647162) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 6789149491433807593480) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 855765298430066708) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 765702101975515172) (lf 1597573)) (node (lf 59926672416805) (lf 11543740460) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893181639) (lf 8855337980866691924032) (lf 13893181639) (lf 13893181639)) (node (lf 62129454227529) (lf 8707655911099364409352) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5167489029) (lf 3514795) (lf 1071960076548161574) (lf 5167489029)) (node (lf 1080969475564863656) (lf 139651802185806) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131405532717199) (lf 1004403881100640264) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 90165322481676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1548437) (lf 13423108168) (lf 1044938479454978096) (lf 1548437)) (node (lf 8120639543) (lf 9371954882630858309662) (lf 8120639543) (lf 8120639543)) (node (lf 2023623) (lf 1062965521677123622) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 129749620490252) (lf 16846315699) (lf 16846315699))) (node (node (lf 57727649128487) (lf 954870336271843392) (lf 1098982775300456510) (lf 57727649128487)) (node (lf 69823216607263) (lf 1008911876090232878) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585320401457348696) (lf 1099008065611399276) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816699) (lf 7231862348601457147924) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 8707664933691781955620) (lf 1409392645)) (node (lf 1062952877965025450) (lf 109963377180726) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128106595147913) (lf 8855446067257749012544) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 1044938476770623496) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1006739465) (lf 3162479) (lf 846774597889441834) (lf 1006739465)) (node (lf 1089973376620322978) (lf 756691601904173086) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965263) (lf 14161510412) (lf 7583965263) (lf 7583965263)) (node (lf 110620845065368920025317422) (lf 828755793682972684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 105014032031887) (lf 89620801241118) (lf 8781713125362212110384) (lf 105014032031887)) (node (lf 34638576115755) (lf 9371765736944066543656) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885001) (lf 950360688256548912) (lf 16711885001) (lf 16711885001)) (node (lf 1117027414004498644) (lf 6789149494732342476814) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 92919941079177) (lf 1144030866671910996) (lf 1062953972912488510) (lf 92919941079177)) (node (lf 35738356228145) (lf 1080987063388209198) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 6051171642093026263048) (lf 1990887) (lf 1990887)) (node (lf 17114816759) (lf 8560054943508725055508) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 855774094523088932) (lf 9597689991)) (node (lf 61027123585067) (lf 136351925076026) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772278987) (lf 8265069198701746569292) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052578913616040) (lf 9003074032256896827400) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013723795) (lf 3539321) (lf 1071960076816597034) (lf 12013723795)) (node (lf 34638441930803) (lf 1144001175226794014) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 1098994317085540366) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 1062946276330831884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88255274378863047984037892) (lf 1116985077504344104) (lf 8707746006181656166450) (lf 88255274378863047984037892)) (node (lf 138001260109995) (lf 8265060171711282511912) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 950367285460631602) (lf 1826971) (lf 1826971)) (node (lf 17114783975) (lf 8560081961807954444302) (lf 17114783975) (lf 17114783975))) (node (node (lf 128104984289417) (lf 112160789856286) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953559225) (lf 9150593966940080570422) (lf 12953559225) (lf 12953559225)) (node (lf 7315693605) (lf 9002677715489687502856) (lf 7315693605) (lf 7315693605)) (node (lf 16712081601) (lf 8707664924895688933396) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 109960357789828) (lf 3408207) (lf 6789194543922755797030) (lf 109960357789828)) (node (lf 7583703087) (lf 131954818023496) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 9372062998708729348180) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 801722100888010764) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12282159239) (lf 10940039198) (lf 7010564485504485965872) (lf 12282159239)) (node (lf 105015642841255) (lf 9150449838557864919070) (lf 105015642841255) (lf 105015642841255)) (node (lf 679959) (lf 950357388916310052) (lf 679959) (lf 679959)) (node (lf 132507192107185) (lf 1062950674377408524) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100616656707719) (lf 136352529055790) (lf 9002866893062316474424) (lf 100616656707719)) (node (lf 69823350956091) (lf 9150539918246993887276) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 116011228954686) (lf 15101305037) (lf 15101305037)) (node (lf 16712114361) (lf 8781505941087655018510) (lf 16712114361) (lf 16712114361))) (node (node (lf 90068884532267569981440010) (lf 116559507521576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681115943859833552900) (lf 918836586887086138) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 8560036922513145774088) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 8707745989688981749780) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 9002776810074652622884) (lf 1597575)) (node (lf 103915728511147) (lf 12885426222) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893165191) (lf 8855355995265201438784) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 8707664918298619166728) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3154370575) (lf 3228003) (lf 1098969576328790054) (lf 3154370575)) (node (lf 1080969475564863656) (lf 14228095060) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1071978770998050958) (lf 1044957718224109576) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1080994218401956012) (lf 1098968476816801804) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 120958896783508) (lf 14228676692) (lf 855780691592855600) (lf 120958896783508)) (node (lf 8120705081) (lf 1144001175227432990) (lf 8120705081) (lf 8120705081)) (node (lf 1777753) (lf 950360687853895722) (lf 1777753) (lf 1777753)) (node (lf 8121131123) (lf 1071984262045827084) (lf 8121131123) (lf 8121131123))) (node (node (lf 31339370061861) (lf 1144021520621748288) (lf 127555966140496) (lf 31339370061861)) (node (lf 140200686117047) (lf 1144019866924613678) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843421) (lf 747672307484426248) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347548) (lf 8781388850795878055956) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630683653) (lf 3277107) (lf 828752496758816804) (lf 4630683653)) (node (lf 34637904994347) (lf 123157516910646) (lf 34637904994347) (lf 34637904994347)) (node (lf 1044953874296258756) (lf 9372026958916594040896) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789388457) (lf 7231979435594699227144) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435940873) (lf 3408241) (lf 846777896424374314) (lf 5435940873)) (node (lf 3825623077) (lf 9371702681051725103134) (lf 3825623077) (lf 3825623077)) (node (lf 62128917192781) (lf 116011630624780) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 93463857414156) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1843393) (lf 837759151492251678) (lf 7010591508201761865778) (lf 1843393)) (node (lf 105016045559979) (lf 7600923341861002149928) (lf 105016045559979) (lf 105016045559979)) (node (lf 761883) (lf 1004407182319927344) (lf 761883) (lf 761883)) (node (lf 134706416615636) (lf 8560036925811680657422) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128104984289447) (lf 131952335093872) (lf 1098986069003206724) (lf 128104984289447)) (node (lf 175926223028272) (lf 131949717749806) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 846754804398145544) (lf 1925315) (lf 1925315)) (node (lf 17114783935) (lf 6789194534027151147028) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 9002866882067200196644) (lf 10134610055)) (node (lf 61026049777679) (lf 112163071557696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 792711602964119564) (lf 7449960491) (lf 7449960491))) (node (node (lf 5704425491) (lf 3391869) (lf 9002866885365735079978) (lf 5704425491)) (node (lf 93694038668630720082395158) (lf 9150404802561591132190) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 950356288330924052) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913457) (lf 103366038798348) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774711505958748292) (lf 878301994438541356) (lf 855787295641944120) (lf 774711505958748292)) (node (lf 9224227824150619963546) (lf 8265096200508301541416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056395) (lf 1062972119552196658) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 846777894545326094) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8560081976655523119240) (lf 131951999451166) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953526449) (lf 9372062982216054931510) (lf 12953526449) (lf 12953526449)) (node (lf 15906709733) (lf 6789140484234552836104) (lf 15906709733) (lf 15906709733)) (node (lf 139654621561024) (lf 828743700665794580) (lf 139654621561024) (lf 139654621561024)))) (node (node (node (lf 109962438189188) (lf 3539279) (lf 6789203551122010554406) (lf 109962438189188)) (node (lf 62126769446957) (lf 113263388508236) (lf 62126769446957) (lf 62126769446957)) (node (lf 129757137707210) (lf 1144050653250683000) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129722466349) (lf 882786895388639244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1302683) (lf 1335342) (lf 9002812845468741419056) (lf 1302683)) (node (lf 135801968418983) (lf 9371846796239801221150) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 116011094540324) (lf 974871) (lf 974871)) (node (lf 16175177961) (lf 12617121804) (lf 16175177961) (lf 16175177961))) (node (node (lf 819747502366670982) (lf 139651063988270) (lf 1044936275599687736) (lf 819747502366670982)) (node (lf 35738356146207) (lf 954863182198259758) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810637) (lf 129756533588076) (lf 1810637) (lf 1810637)) (node (lf 16712016057) (lf 1071934784022380558) (lf 16712016057) (lf 16712016057))) (node (node (lf 1053944578930204834) (lf 139649252048936) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125908377215173) (lf 9371900854828492554298) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 846770197561163784) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 9003074038853966594068) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155655) (lf 3457297) (lf 747687703466000420) (lf 155655)) (node (lf 26941055131685) (lf 109962706092076) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 9372026955618059157562) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 6567833598545164107784) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403045515) (lf 3391835) (lf 828753596270444582) (lf 10403045515)) (node (lf 7583834161) (lf 13691224140) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465414) (lf 1004392885984198664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 765702099425329164) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671579275) (lf 13087719478) (lf 8560118009296671146032) (lf 10671579275)) (node (lf 9076653869361651925142) (lf 9150512888952648220702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777815) (lf 1062972118612672548) (lf 1777815) (lf 1777815)) (node (lf 1990771) (lf 104458973855756) (lf 1990771) (lf 1990771))) (node (node (lf 1384489) (lf 1080971125435793466) (lf 8781695115361749106744) (lf 1384489)) (node (lf 69823216705591) (lf 1008908577555300398) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 1099000917376532542) (lf 1843423) (lf 1843423)) (node (lf 8523849851) (lf 8781713106670514438158) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597587) (lf 3309863) (lf 8560081973902582349860) (lf 1597587)) (node (lf 103915728511141) (lf 15033172014) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 9150512907644345892928) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 828737103596027912) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124955783) (lf 3309929) (lf 7010555475006696325162) (lf 113810124955783)) (node (lf 7718002739) (lf 139653010145376) (lf 7718002739) (lf 7718002739)) (node (lf 62127843434573) (lf 116009617113100) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 882796790993436684) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10551960982613777367054) (lf 16644333688) (lf 8707746005082144538672) (lf 10551960982613777367054)) (node (lf 136901614297257) (lf 1008898681950552104) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120967257) (lf 1044951123436044330) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867093) (lf 6125057700878335901710) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 57727112224777) (lf 1008918479804039244) (lf 1071984267280367720) (lf 57727112224777)) (node (lf 864796144299327646) (lf 1008918473160097838) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 106994141370981130044981282) (lf 103363219914760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089087) (lf 747678907372978196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 855787294299766820) (lf 11074183301)) (node (lf 61026184060967) (lf 105565599039546) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874296242312) (lf 8265060189303468556360) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789159081) (lf 9002893888271801679880) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5436219401) (lf 3252619) (lf 8707691958588081111082) (lf 5436219401)) (node (lf 7852154901) (lf 900806791724908574) (lf 7852154901) (lf 7852154901)) (node (lf 7583965257) (lf 134154579509260) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017742) (lf 801737494051029004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 417827) (lf 1116982328389730334) (lf 103366039044146) (lf 417827)) (node (lf 103916399583387) (lf 864783495753891880) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827037) (lf 1044957720908464176) (lf 1827037) (lf 1827037)) (node (lf 8523800631) (lf 8560054940210190172174) (lf 8523800631) (lf 8523800631))) (node (node (lf 97318121808009) (lf 92369580261406) (lf 1099005860212703312) (lf 97318121808009)) (node (lf 12953575613) (lf 9150422830154240180278) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 6272559592575707807752) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 8560081965106489327636) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 8781695104366632828964) (lf 7305658333200028598407)) (node (lf 35737416622125) (lf 136352327729216) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 1117005965608026190) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 78070694395916) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080563219) (lf 3359103) (lf 1098971775352045610) (lf 2080563219)) (node (lf 101717107957911) (lf 8855274911780210950174) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 1044957719029415956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129454063665) (lf 1062947375842476044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1368103) (lf 107214597963822) (lf 1071960077756121144) (lf 1368103)) (node (lf 12685107373) (lf 918828887084220460) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 950367285863284792) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 103363623125006) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 32438747504683) (lf 11274666024) (lf 32438747504683) (lf 32438747504683)) (node (lf 1614019) (lf 864793391358541882) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 9002749773083725561864) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 1062952876085444628) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 6789167521225479897124) (lf 1138821)) (node (lf 59926403964965) (lf 123156845821996) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 7527172407557188288576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 7231916385199915925512) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3440993) (lf 103365233737766) (lf 13624500363)) (node (lf 132504104607917) (lf 131955220676686) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644899552838074382) (lf 950357387037261832) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823949) (lf 103365099159564) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269909) (lf 13087752250) (lf 855787295105073200) (lf 1269909)) (node (lf 1515577) (lf 9150539910550412492830) (lf 1515577) (lf 1515577)) (node (lf 1827015) (lf 1004399485067329574) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 107757508788236) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727112241189) (lf 1144016570873266234) (lf 104466221760574) (lf 57727112241189)) (node (lf 34638307647519) (lf 900825483422728238) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843297) (lf 129756532932688) (lf 1843297) (lf 1843297)) (node (lf 8523833403) (lf 6789140490831622602772) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 846774597486788644) (lf 1409359877)) (node (lf 846773498580123812) (lf 17046683694) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99135754527527676485877768) (lf 8855392024062220468288) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 855787292420718600) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113260302033034) (lf 3244397) (lf 8707655929791062081578) (lf 113260302033034)) (node (lf 133602945163411) (lf 16644014200) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465225) (lf 122607358050316) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 1098969576328445964) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671546511) (lf 17046986878) (lf 1098975073886928944) (lf 10671546511)) (node (lf 1116998273120780456) (lf 1144006672784932904) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711885013) (lf 1098994318964588586) (lf 16711885013) (lf 16711885013)) (node (lf 8389566549) (lf 8560027918612425900046) (lf 8389566549) (lf 8389566549))) (node (node (lf 57728185999369) (lf 112163273277516) (lf 8560172060188781084734) (lf 57728185999369)) (node (lf 1144019871287656606) (lf 1008922871206674478) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876163) (lf 1062924286097981448) (lf 1876163) (lf 1876163)) (node (lf 14093884496544365527102) (lf 846770198366470164) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3244351) (lf 1062952877159186468) (lf 1105927)) (node (lf 25841409253391) (lf 116560715481146) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 1008916276016054344) (lf 13893214411) (lf 13893214411)) (node (lf 8855486620552901755048) (lf 1098953083654373384) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3422724115) (lf 3449251) (lf 103365502173226) (lf 3422724115)) (node (lf 7852040213) (lf 1080950779504082974) (lf 7852040213) (lf 7852040213)) (node (lf 1728707) (lf 1004407180038225934) (lf 1728707) (lf 1728707)) (node (lf 1144046262788341966) (lf 882802288551657484) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1466531) (lf 1144021518340046878) (lf 8707718984583891894322) (lf 1466531)) (node (lf 105015911211163) (lf 8265042157312772997160) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 1004403883919212594) (lf 1810587) (lf 1810587)) (node (lf 16712130743) (lf 7010555459613533536270) (lf 16712130743) (lf 16712130743))) (node (node (lf 128104447385737) (lf 102265185058846) (lf 9003074085033454960744) (lf 128104447385737)) (node (lf 1581247) (lf 918834387863830582) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 846758102933078024) (lf 7047258149) (lf 7047258149)) (node (lf 17114734817) (lf 846774596413046804) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 110512261111943) (lf 3391821) (lf 6789167522324991524902) (lf 110512261111943)) (node (lf 3288719401) (lf 113263120072776) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114947084) (lf 9150666041026793046100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 738671705165299724) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159251) (lf 3473791) (lf 9003083058147849257002) (lf 12282159251)) (node (lf 135802505339063) (lf 7527136360068471586846) (lf 135802505339063) (lf 135802505339063)) (node (lf 974937) (lf 1004396186398179364) (lf 974937) (lf 974937)) (node (lf 13577312604388730732592) (lf 882806686598234124) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88859811084653856798556166) (lf 131952334995502) (lf 8560145035292481929272) (lf 88859811084653856798556166)) (node (lf 35738356244535) (lf 7822320301741961707564) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369941) (lf 1062972119954849848) (lf 8389369941) (lf 8389369941)) (node (lf 16712130745) (lf 1098981672701820942) (lf 16712130745) (lf 16712130745))) (node (node (lf 90068884532267570048622626) (lf 109962437656616) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 46734412161093) (lf 8855337977568157040698) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 846767998537875464) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 8707718968091217477652) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 8560054952304818077732) (lf 1138823)) (node (lf 59926672416781) (lf 139649520484396) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503794375) (lf 9150485886046581620800) (lf 15503794375) (lf 15503794375)) (node (lf 62129454227497) (lf 6789203534629336137736) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5167751181) (lf 3539297) (lf 8560145025396877279270) (lf 5167751181)) (node (lf 131953275011240) (lf 123159530176596) (lf 131953275011240) (lf 131953275011240)) (node (lf 131405532684431) (lf 116011094310920) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152652) (lf 1044925280483049484) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1810581) (lf 13423370312) (lf 1062952877964492848) (lf 1810581)) (node (lf 35737953558569) (lf 1080950780309930014) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 950356289807319082) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 130849266335756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338833174537) (lf 1008913531800387648) (lf 107764756643908) (lf 31338833174537)) (node (lf 96114251527134608856891438) (lf 1080969471201902638) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1585320401457348688) (lf 639585914816921608) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16846315707) (lf 738671708118220820) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 9002812838871671652388) (lf 2483134469)) (node (lf 1062952877763674276) (lf 112162400469046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 1008911877969543232) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 1062952875280138248) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3288457229) (lf 3244399) (lf 8560090984400371990570) (lf 3288457229)) (node (lf 1089971177395601554) (lf 6715371534432717832222) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750395977) (lf 14966816780) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361574202983892762670) (lf 103365501861900) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 8191210140077751713934) (lf 107212987285534) (lf 9003074054247129382960) (lf 8191210140077751713934)) (node (lf 11585104751532957909018) (lf 9371783751342576058408) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117015867454554312) (lf 1004403883784994864) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136355885498596) (lf 846767998940528654) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 128104447402149) (lf 123153624596547) (lf 1098982770468323390) (lf 128104447402149)) (node (lf 1441187619047669808) (lf 1117015860944044078) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 6493893499862860808200) (lf 1892547) (lf 1892547)) (node (lf 17114816751) (lf 8707628896098669903892) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 8560145024297365651492) (lf 10134560903)) (node (lf 61026049810447) (lf 12483264570) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 8855365009061525962828) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 666610811518697484) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 3187075) (lf 1098981674580869162) (lf 12013756563)) (node (lf 31339772796967) (lf 6863008537417445982238) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 950349691261059092) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 1071953475719790604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95119098552453) (lf 1144006675268616232) (lf 1098976173398556722) (lf 95119098552453)) (node (lf 7010609527555859234970) (lf 9150503887250951602216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 116010422763570) (lf 1728715) (lf 1728715)) (node (lf 17114783927) (lf 8707655914397899292686) (lf 17114783927) (lf 17114783927))) (node (node (lf 128105521160329) (lf 113260301500446) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953559217) (lf 1008906380411404342) (lf 12953559217) (lf 12953559217)) (node (lf 7852564549) (lf 6125057697579801018376) (lf 7852564549) (lf 7852564549)) (node (lf 16175079617) (lf 9002812830075578630164) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 900812293645844612) (lf 3440975) (lf 792724799251415078) (lf 900812293645844612)) (node (lf 35737416605737) (lf 136352864600136) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062970472097464516) (lf 1117015861212676192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478765) (lf 828743699054886924) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 819742003734659206) (lf 13087522846) (lf 7231925414389403238448) (lf 819742003734659206)) (node (lf 105015642841239) (lf 864777998195752990) (lf 105015642841239) (lf 105015642841239)) (node (lf 778263) (lf 1004400584444756004) (lf 778263) (lf 778263)) (node (lf 16175194345) (lf 1098979471933243404) (lf 16175194345) (lf 16175194345))) (node (node (lf 127005875314855) (lf 10939760686) (lf 882806687403638840) (lf 127005875314855)) (node (lf 35738356211759) (lf 8855446056262632734764) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 116011631607876) (lf 1843421) (lf 1843421)) (node (lf 136905641238713) (lf 882783597659455502) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102815948431499) (lf 123156577386536) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111747322053) (lf 8265069188806141919290) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 6494019600652427411464) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 1044916484390387732) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 6567833613938326896676) (lf 1204363)) (node (lf 130304007577771) (lf 13422362670) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503777927) (lf 9150503900445091135552) (lf 15503777927) (lf 15503777927)) (node (lf 66527500509225) (lf 9002812823478508863496) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5301854223) (lf 3309923) (lf 9003074048749571244070) (lf 5301854223)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (node (lf 1071978770998018190) (lf 1062965519663857672) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1067481769849749676) (lf 765703198936973324) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302559) (lf 15033720928) (lf 8707718983484380266544) (lf 1302559)) (node (lf 8120639529) (lf 819747494782418984) (lf 8120639529) (lf 8120639529)) (node (lf 6510288981) (lf 116011094589482) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 1099005860212703244) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 26940786647049) (lf 1008916280780783688) (lf 129754989428816) (lf 26940786647049)) (node (lf 105015911309471) (lf 1008916274136809518) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843417) (lf 765686706262343688) (lf 1843417) (lf 1843417)) (node (lf 1711436586065756268) (lf 9002749779680795328532) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 8560118002699601379364) (lf 4630814725)) (node (lf 26941189349391) (lf 131953610063926) (lf 26941189349391) (lf 26941189349391)) (node (lf 972888033719779464) (lf 1116998269026631744) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835899561) (lf 855758701360300040) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219407) (lf 3441009) (lf 7010591503803715354666) (lf 5436219407)) (node (lf 3825623061) (lf 6715389548831227346974) (lf 3825623061) (lf 3825623061)) (node (lf 6510223437) (lf 14160625676) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058063) (lf 1044928579017981964) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 15033958558) (lf 878304192522305566) (lf 828760193340211250) (lf 15033958558)) (node (lf 138001528627387) (lf 7822284270745919422504) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007691) (lf 950367285326413872) (lf 1007691) (lf 1007691)) (node (lf 136355885383892) (lf 6789167509130851991566) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 101716168335497) (lf 1144046259834699888) (lf 9003074065242245660740) (lf 101716168335497)) (node (lf 1441187619047669808) (lf 136347764326446) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 7010402333927667777544) (lf 1925283) (lf 1925283)) (node (lf 17114718399) (lf 846773496901402644) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 1044925280483409956) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 113262583201856) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710789) (lf 8265096221399022469198) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 801718802353078284) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 3416479) (lf 8707746001783609655338) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 819742001921966110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 950367283447365652) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 855781789896425484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1026915284316102818) (lf 918828892922937388) (lf 882808893406216248) (lf 1026915284316102818)) (node (lf 9224218816401005428890) (lf 8855446054063609479208) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1663131) (lf 1098994319501459506) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 828740402130911246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8560118005452542083208) (lf 136350046027806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12953526449) (lf 1144014369366966326) (lf 12953526449) (lf 12953526449)) (node (lf 16443580645) (lf 846766899026231304) (lf 16443580645) (lf 16443580645)) (node (lf 139654084690112) (lf 8707691946493453205524) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 1138699) (lf 3391829) (lf 846774597621006374) (lf 1138699)) (node (lf 7583703085) (lf 116561923440716) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472097464516) (lf 116007603634184) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792429613) (lf 81369229328396) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269907) (lf 1597486) (lf 846777896827027504) (lf 1269907)) (node (lf 105015642742935) (lf 8265060166213724373022) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777875) (lf 122608164306980) (lf 1777875) (lf 1777875)) (node (lf 132507057856689) (lf 127555966140428) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1035927981128999074) (lf 837769597188259894) (lf 1062950674377605176) (lf 1035927981128999074)) (node (lf 69823350956079) (lf 1008906378532012078) (lf 69823350956079) (lf 69823350956079)) (node (lf 794719) (lf 129757338894444) (lf 794719) (lf 794719)) (node (lf 16711884985) (lf 1098956382189256718) (lf 16711884985) (lf 16711884985))) (node (node (lf 1053936882281627786) (lf 11543101484) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111478853765) (lf 8855446063959214129210) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 7010528434717234380808) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 6494001601647080685604) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548871) (lf 3522833) (lf 8560036937906308562980) (lf 548871)) (node (lf 26941055131661) (lf 112161729380396) (lf 26941055131661) (lf 26941055131661)) (node (lf 7822338331541218279556) (lf 1116994970491748410) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 6789194527430081380360) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3318163) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 91882494649641645491191848) (lf 139651667968076) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100948774286038799349235726) (lf 950352988990685192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 792723697592205324) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12550660251) (lf 12482723875) (lf 8707691961886615994416) (lf 12550660251)) (node (lf 9076626847213796245654) (lf 927828392979054622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 1098994318561935396) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 1044939574134423564) (lf 7852679219) (lf 7852679219))) (node (node (lf 26940786663461) (lf 1116994973108994106) (lf 8781713129760258621496) (lf 26940786663461)) (node (lf 34638576082975) (lf 1116994970222805038) (lf 34638576082975) (lf 34638576082975)) (node (lf 1827023) (lf 116011630723140) (lf 1827023) (lf 1827023)) (node (lf 8389615731) (lf 6272631656766815633428) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 8707655926492527198244) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 16107044910) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 927847084676726848) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 8560117987306438590472) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 86871016292486) (lf 3342697) (lf 7231916403891613597738) (lf 86871016292486)) (node (lf 92487031319406406267060242) (lf 136355548954736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5436465229) (lf 116009885581324) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 91264834125836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86441664369572064459407374) (lf 16644595832) (lf 1044931877553176624) (lf 86441664369572064459407374)) (node (lf 105565532897448) (lf 1080956277062221864) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901705) (lf 1062965521945559082) (lf 8120901705) (lf 8120901705)) (node (lf 8389599349) (lf 6493992582353198022670) (lf 8389599349) (lf 8389599349))) (node (node (lf 31339370061833) (lf 1080976073842098252) (lf 1071986466303623276) (lf 31339370061833)) (node (lf 1144019871287689398) (lf 1008919572671741998) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1892581) (lf 855758700151930888) (lf 1892581) (lf 1892581)) (node (lf 69827243663423) (lf 6494019607249497178132) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 882808892064038948) (lf 13221666949)) (node (lf 34637904994319) (lf 109963645616186) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 1044909887320621064) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035389090457404407816) (lf 3375481) (lf 9002839863767970807850) (lf 10035389090457404407816)) (node (lf 3825508373) (lf 918821190502826014) (lf 3825508373) (lf 3825508373)) (node (lf 7584096337) (lf 950340894765252622) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788374758) (lf 828759092217905164) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1351843) (lf 1116999920575774750) (lf 1062952878098710578) (lf 1351843)) (node (lf 138001394393259) (lf 9371810772940340330536) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810643) (lf 1071972721602969648) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 8781415869095107444750) (lf 16712130803) (lf 16712130803))) (node (node (lf 128104984289445) (lf 94568603549726) (lf 1071986461069115472) (lf 128104984289445)) (node (lf 12953575609) (lf 9371783759039157452854) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 6493920521460625080328) (lf 7315726437) (lf 7315726437)) (node (lf 17114800369) (lf 8707655917696434176020) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1122313) (lf 3342661) (lf 8781713118765142343716) (lf 1122313)) (node (lf 3288719405) (lf 12885917760) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947140) (lf 9372062995410194464846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1044913185854963724) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080563207) (lf 3383707) (lf 8707908131370195288106) (lf 2080563207)) (node (lf 135802102669491) (lf 9150422816960100646942) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 1062965520469164052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992432) (lf 1098976173398310924) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 30239724216359) (lf 102265520603182) (lf 1098981675520393272) (lf 30239724216359)) (node (lf 12953559213) (lf 7822239236948668891180) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1044951124375568440) (lf 6510321741) (lf 6510321741)) (node (lf 16712130805) (lf 1044938477173276686) (lf 16712130805) (lf 16712130805))) (node (node (lf 25841543503883) (lf 100066832859176) (lf 25841543503883) (lf 25841543503883)) (node (lf 1630403) (lf 9371810782835944980538) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 6272640657369000624136) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 1098981673104474132) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 846770199440212004) (lf 1204357)) (node (lf 59926403964941) (lf 131952938975276) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630279) (lf 7600959383852160712768) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 792708306576998408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 909820593553129611) (lf 3473761) (lf 1044938478783889446) (lf 909820593553129611)) (node (lf 132504104607913) (lf 136353267253326) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405532717255) (lf 1004400582565707784) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823917) (lf 855774093314916364) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1548443) (lf 12886237248) (lf 882808892869345328) (lf 1548443)) (node (lf 4362543159) (lf 954849990743326750) (lf 4362543159) (lf 4362543159)) (node (lf 2023647) (lf 1004403883113906214) (lf 2023647) (lf 2023647)) (node (lf 16846348531) (lf 1062957271447273484) (lf 16846348531) (lf 16846348531))) (node (node (lf 31339370061863) (lf 900827140743299136) (lf 1044939579771912254) (lf 31339370061863)) (node (lf 69823216672815) (lf 927847081589604398) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600517712) (lf 134154579509328) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816755) (lf 846766899831537684) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 7010564478907416199204) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 102266795671606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 9150539929242110165056) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 882808890184990728) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113260302033030) (lf 3309933) (lf 9002803834970951778346) (lf 113260302033030)) (node (lf 133603213598867) (lf 139654620758136) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192783) (lf 116010422517772) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834702) (lf 792726996127137804) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12819095703) (lf 17047249022) (lf 8707908134668730171440) (lf 12819095703)) (node (lf 136352328261800) (lf 6863008542915004121128) (lf 136352328261800) (lf 136352328261800)) (node (lf 15101272265) (lf 950357389721616432) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320661) (lf 8707601871202370748430) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 97318121824421) (lf 1008922871206674499) (lf 9002893917958615629886) (lf 97318121824421)) (node (lf 1144019321196298398) (lf 1117009263874179118) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876131) (lf 1098953083653816328) (lf 1876131) (lf 1876131)) (node (lf 14093884494345342271550) (lf 7010528441314304147476) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 1071960076413943844) (lf 2617319431)) (node (lf 61026049810471) (lf 123157785346106) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 1117002667073142856) (lf 15772262603) (lf 15772262603)) (node (lf 9150634525732254580904) (lf 8707908112678497615880) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10134659219) (lf 3473785) (lf 1044938479052324906) (lf 10134659219)) (node (lf 1387172460663029780) (lf 1116979577059917854) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1990867) (lf 116008006844430) (lf 1990867) (lf 1990867)) (node (lf 1144045712696983758) (lf 96762392346636) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1351717) (lf 819747502097350696) (lf 8781505960878864318514) (lf 1351717)) (node (lf 138001528610987) (lf 9371846801737359360040) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827019) (lf 116011094655026) (lf 1827019) (lf 1827019)) (node (lf 17114783987) (lf 7231916388498450808846) (lf 17114783987) (lf 17114783987))) (node (node (lf 101716705222793) (lf 105563719991326) (lf 9003083094431732973676) (lf 101716705222793)) (node (lf 106115557171377) (lf 9150539923744552026166) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852630117) (lf 666607517010395144) (lf 7852630117) (lf 7852630117)) (node (lf 17114734785) (lf 7010564470111323176980) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 110512261111941) (lf 3457357) (lf 846770199574429734) (lf 110512261111941)) (node (lf 4362477615) (lf 116561655005256) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114897932) (lf 1080980467123880020) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 765693303332175884) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546503) (lf 3506559) (lf 6789203556619568693296) (lf 10671546503)) (node (lf 101717107859607) (lf 7600923336363444011038) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 950356289404665892) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 101160438923276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88859811120682653817520134) (lf 131954482479150) (lf 8707718987882426777656) (lf 88859811120682653817520134)) (node (lf 35738356244527) (lf 9150503889449974857772) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389369933) (lf 1098994319904112696) (lf 8389369933) (lf 8389369933)) (node (lf 16712114409) (lf 855761999895183374) (lf 16712114409) (lf 16712114409))) (node (node (lf 90068884478223274941366282) (lf 112161460944936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681079912863791333380) (lf 9150485882748046737466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 7010510420318724866056) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 8781505944386189901844) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 8707628904894762926116) (lf 1204359)) (node (lf 59926403915789) (lf 12214255662) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 9371846814931498893376) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 846774595607740424) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797121270128132100) (lf 3162467) (lf 9002893904764476096550) (lf 9887797121270128132100)) (node (lf 131954281685164) (lf 131955623329876) (lf 131954281685164) (lf 131954281685164)) (node (lf 1071978770998051014) (lf 116007604191240) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080994218402152620) (lf 1062939679260966924) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1810621) (lf 13691805772) (lf 1071960077219250224) (lf 1810621)) (node (lf 66524816023607) (lf 9372026940224896368670) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 1004399485335765034) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 134148203872268) (lf 2007157) (lf 2007157))) (node (node (lf 57728185999399) (lf 1080971125838446656) (lf 1044942878306795588) (lf 57728185999399)) (node (lf 106115691405495) (lf 1116998268757737518) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 666607512983797768) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16846250171) (lf 8560027921910960783380) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3195187) (lf 846777896021721124) (lf 4630618117)) (node (lf 1062952877965025444) (lf 113261912113206) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 119310502109321) (lf 9371954901322555981888) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803301) (lf 1071960074534895624) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5435940877) (lf 3342703) (lf 8707664936990316838954) (lf 5435940877)) (node (lf 1089973376418857106) (lf 7600815249972386922526) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843418185) (lf 116011227922444) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 855777391849848844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1581215) (lf 819744752982736926) (lf 9003083061446384140336) (lf 1581215)) (node (lf 11585104751532957843482) (lf 7379562412976084877352) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761931) (lf 116011094638640) (lf 761931) (lf 761931)) (node (lf 136355885498580) (lf 7010510423617259749390) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 101716705222823) (lf 123158389555296) (lf 9003074061943710777406) (lf 101716705222823)) (node (lf 1441187619047669808) (lf 123153624596526) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 6567680476157833232392) (lf 1892515) (lf 1892515)) (node (lf 17114816703) (lf 9002776801278559600660) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 8707718976887310499876) (lf 11208302727)) (node (lf 34637770711055) (lf 139650460008506) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 954875279510765644) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 738668406630367244) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 855777393057972266) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 7084369466302363254814) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 950350790772703252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 1098975073886666764) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 125905692598437) (lf 1144021519011135528) (lf 8707908135768241799218) (lf 125905692598437)) (node (lf 9224227824150620029098) (lf 9371864816135868874792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056403) (lf 1044951123972915250) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 8781442890692871716878) (lf 16577781943) (lf 16577781943))) (node (node (lf 6789194545579406164104) (lf 116558836432926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953559217) (lf 9371954895824997842998) (lf 12953559217) (lf 12953559217)) (node (lf 7852564517) (lf 6493992579054663139336) (lf 7852564517) (lf 7852564517)) (node (lf 139654621692128) (lf 846777894947979284) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 900812293645844612) (lf 3457359) (lf 8560081975002093977638) (lf 900812293645844612)) (node (lf 62125695672361) (lf 13422788680) (lf 62125695672361) (lf 62125695672361)) (node (lf 120960038027460) (lf 9372063005305799114848) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727060930637) (lf 103364025286668) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080595979) (lf 11544059948) (lf 8560090987698906873904) (lf 2080595979)) (node (lf 135802505322675) (lf 9371810767442782191646) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 950360687451242532) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 104466221613068) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 127004935774343) (lf 8322048046) (lf 8707746009480191049784) (lf 127004935774343)) (node (lf 35738356211743) (lf 837769590141796398) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 14161510480) (lf 14832804045) (lf 14832804045)) (node (lf 136905641107641) (lf 1044913185855504398) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (node (lf 125907840344261) (lf 8855364999165921312826) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 6567806576947399835656) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 1098959680724140052) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3211559) (lf 6789194542823244169252) (lf 1335435)) (node (lf 103915460059301) (lf 13690830894) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486430125394151096454) (lf 918839885421969472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 846777894142672904) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301985295) (lf 3342691) (lf 6567833617236861780010) (lf 5301985295)) (node (lf 3959873587) (lf 131956428636256) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092016033906830) (lf 116008409006092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994217999302828) (lf 792724797103849484) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10551960965571011592206) (lf 15033983072) (lf 9002866888664269963312) (lf 10551960965571011592206)) (node (lf 66524816023593) (lf 837761893560336424) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385289) (lf 122608164356138) (lf 5973385289) (lf 5973385289)) (node (lf 8389566579) (lf 1071986461069115404) (lf 8389566579) (lf 8389566579))) (node (node (lf 57727649128485) (lf 1117002671837872200) (lf 130854501072976) (lf 57727649128485)) (node (lf 140200551866551) (lf 1117002666804314158) (lf 140200551866551) (lf 140200551866551)) (node (lf 843877) (lf 792708304429219848) (lf 843877) (lf 843877)) (node (lf 1711436586065756252) (lf 6494001592850987663380) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 8707691955289546227748) (lf 10000343173)) (node (lf 61026184060971) (lf 136351656640566) (lf 61026184060971) (lf 61026184060971)) (node (lf 1044945627757707400) (lf 9372062987713613070400) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 8560145008904202862600) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3288440841) (lf 3457393) (lf 7231952432688632627242) (lf 3288440841)) (node (lf 7852204083) (lf 819741997224280094) (lf 7852204083) (lf 7852204083)) (node (lf 7583965261) (lf 127557509644300) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 1062942977795899404) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 303139) (lf 918841536971112478) (lf 8707691962986127622194) (lf 303139)) (node (lf 103916399648939) (lf 8265006128515753967656) (lf 103916399648939) (lf 103916399648939)) (node (lf 614427) (lf 116010288545840) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 846770197963816974) (lf 2023543) (lf 2023543))) (node (node (lf 128105521160359) (lf 136352529088632) (lf 9003083072441500418116) (lf 128105521160359)) (node (lf 175926222979120) (lf 1144050653250650158) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990851) (lf 639585919246123016) (lf 1990851) (lf 1990851)) (node (lf 140204578889919) (lf 7010555462912068419604) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 1062939679261327396) (lf 13355835527)) (node (lf 91277957880799342247591950) (lf 116561118134336) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928820162629) (lf 8855392031758801862734) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 828740400519954444) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408773) (lf 3473789) (lf 9002893906963499352106) (lf 14295408773)) (node (lf 93696104730989123407855638) (lf 9371765731446508404766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 1004410478975811604) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695761) (lf 882803388063301644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8412490009117514285188) (lf 1116999921515298860) (lf 103366441697336) (lf 8412490009117514285188)) (node (lf 9224227823600260169882) (lf 9150593959243499175976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 1099000916571226162) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164280) (lf 8560117990604973473806) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8560118009301034123400) (lf 10604216350) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1581241) (lf 8265006138411358617658) (lf 1581241) (lf 1581241)) (node (lf 15638241477) (lf 7010501413119470108680) (lf 15638241477) (lf 15638241477)) (node (lf 1144050660901912768) (lf 9002839851673342902292) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 1006739467) (lf 3473749) (lf 8707664934791293583398) (lf 1006739467)) (node (lf 4362477609) (lf 123158993305676) (lf 4362477609) (lf 4362477609)) (node (lf 129757137707204) (lf 122604673400840) (lf 129757137707204) (lf 129757137707204)) (node (lf 68726792233005) (lf 1044916484389896204) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269899) (lf 12214255651) (lf 7010591507102250238000) (lf 1269899)) (node (lf 135802505322663) (lf 8855355976573503766558) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827033) (lf 1004407181514620964) (lf 1827033) (lf 1827033)) (node (lf 16175177905) (lf 129754989428748) (lf 16175177905) (lf 16175177905))) (node (node (lf 1035920284480454790) (lf 100066497888310) (lf 1071957873766563896) (lf 1035920284480454790)) (node (lf 69823350956063) (lf 100063880069166) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 130856045215854) (lf 778319) (lf 778319)) (node (lf 136904835801273) (lf 8707908115977032499214) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8633913990596238000266) (lf 100067101294636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125907571875973) (lf 9150593969139103825978) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257831) (lf 765686708812726280) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p39007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x391c71e86e107660a1a957c2d1192e32646f88169009a01440138dbf0112021408c8560a4af495c6ff52ad8b86009c0bc85c3004e1d5c955c0f3061111fe23f8dff254e4aa610f8e30a54f051c95385a90b5638c419f82b7003a07fa953c14702c60034007925d056e16e40ff529d8af2046a23fc1f31c1e11fc922c2071b5111fe23f82d1253a4a9472682cb1c4a072c72381e303e606c49148df1030a383c95385e70bda49147248e4308ca36a2953c5f5028e058c007802900920ad46d48e430b72494c22d84650d3a3922952c1470bd61c340b1800f05694a760f1818503e6383c1018157253a38940d881cb1be248a472385f524a2392432c85c70dc207b441487e3114222a431086810eb21c9c72692a38e1a1cd2928c22b1c6111fe0f1818503e6383c23f929d24a2389294ec157040606140f98e0f059638c4726822b0e1a36a472480810cb207c441487e3114222a494581b51c8e171c370868308b6119439a8e430eb24a4c2108626a5170c340ef927f8ede1cd223fd2651c4a0b2c718847f1c9949960f19257830a07cc70792518362072c6f892291c8e17d40b5881f0fce20ac925cda90be3020410381ea88ff06140f98e0f028e17ac3868163001e004c014804924d636a472183390102081c71e823b03d620a441587e30fce20d440f847f1be206c40da8e251c8e0ecc14392510da21b8422d928a88ff05ac2f885f724a2170c72584650cba39220f9c14724fe4994712847f1b9e0af492b82cb253a38646ff8e311c9a06140d781c70e1a050c2f58df11c8e058c2fa800f24d60ad46d4833106720b4471e924b02d607cc950c81f253f235c4155283835e051c94f815f0b4e16a4941529f801600340bf85b103f94a7693f9269a4c2390c0a3815d24d2056a94dc66303f907ce04081f30caa196c32c8e4b1c921bcc34b524b8496492c6ff52998dfe1a5a41dc147001a058a3f5c7eb10754a5e0808358a497096412b924aa52b051c0b15241828e4902949c3e5009217b420452918f7a1f7a947c3e5009217b4205528d86921b32945c69b1c914a260a385e102b94a1e46a8828a50b198c34c447fa4fe051c022847f1c92179c0b1447f9b5249fc0a3847f24ae37fa941c17f250300540fe447f841e19c4022927f24ca38940a3816302b616ac2f085ed0bd606bc7238e431c9a11943ad8e3108f22dbc15f8e1901a2474c15b874d06721e04282830888f311fc2a48478a4ff0894718527d87ca1034013857b08a211ea93dc01701c149e6908811aa4ef025c4579275910e1ffa939c52b24e315e4273526f83e249b6936882890c71ff44628862a4db1f8c928526b8e1a0ada932c1c3028e4984721926502ba49a60228dcf1b5200a400683e3028e16a42e285e70bd63924726846509aa0fcc43187e90ffa07f46ff92678102083c04b52658386498e0a3815aa4c3051c02485ed02bd22b6456925f918a205a4aec95d057a0b047128de124ae057470781b116c9496e336808d03fd495e92b8dcf24b638940e1815d02b616a42f5800d1c9a07fc1628e1924bb0cfc718525b857a0b2c7188e191c9a0cfc92cc5eb0e1a0adc0078162a4af01140ad8163038616ac2f58e251c9a0afc7188e19067e034415b5255810e25740b185a903f9494e04092510fc62074414816b03d60b4414f833105623862928c7fb012d493e3f4889b0b492d966f8895d04c62d94926d22904860914925cdbf1c96492604392478cd207f2922c5c50bce392432c86e103da490e341882911aa22a2920c339247f0ac4159800f0b56058a34fcda9016a36fa34dc69b0b521a7a91ec14300a209340b640af91ce2022056c0ad002a02ba91dc31f062e279a91cc04f0bea05b26fed2391bce37d41208dfca47348e46f7823b1bd148e612582391c1548de2ed8234a46b03fc919c08d0ac148c60448560a45f021c3318200a45b1d043b1922b877a232c466885490d7230443552299be2383c11c8dfe8ca727444ed861713b9194632985a70ca1489e142826f144d48962c284cb0a5214626f2c193030e378a6e1cdc31ba60b046f24dc3858a0b0c6e152078b0a481a901c5872405488e21a842f0a31488633486c8996f32dc65c8518a43f05341a482b70b7207ea90ec66b03f9486e90d86e50dc6460a90dd1050dbe441a90cc35d242f1e5c3ca85c2888b47ac09a8105004d10fe2228501087d48561f284e10bd21032909c1470bda058a333c09b2425199633386650ac1484e4e4809f13a9484607e80ff004d21f6445862991ba21f2313c6290b3e189a907c105011d483646e888a88d31124234520b828e05240ee48798b1214643d985608f7f162428c87bf0ac11fce3f9887889eb13ec27a87aaa413161c2099207889a1262902c5852407104c24e52018826161424c51ff8f261c4c15b51fd9bd2381c0cb8e108d9b19a410046cb8d9a16c436551fb8b0603e43c6812323f31eac8fbc80f112623ba8fac51923e71d5c2e151f183f207f4080866b23df19b42b04357868a022c0ff435586ae157c1aa46818cb21a028f6c00d03f947ae0758103026947a613790fea3cf0c6c1dc51e5861e0db48f1c29f05bd0b3e14f82cea3c31b6436a91a2a3bf15f428e85650b254776532830f147d476e0748120a3b3392c72486d71c1d475e2de85a923ab01140b151d381a20ad28e8c13f02a5) (ReplayFast.packedGroup 6 0x2572152ce4d054a38643428e30854b072c72385c9036237c42fa8681030a051400281f3028e0a9414f82c51b9e01140b185e70bda392472183e30e0e37fc914865902d6169440f88d711311c1e8eb8045028a0014198814703fe4b2c44f46858d02051400283310e0e1a123f1cdcf008a03440b185ab056d1c1e3408145000a0cc419083688d0b051c91f4681830a0514002833103e6383c0a38203255237fc3838e190fd238940d881cb1be248a472385f51c6208ac6d48e49010219642e386e10d0a07bc168882905661f8c38688a11152393431087270d011fa63f492511c911fae068926a8fd30c343838e19255237fc1018145000a0cc40f981470cb238c46d480810fd239341658dcf01a20ac495981ef105220ac3f187e7106a207c95747e9a55237fc10187071c3236a4040865902ae06140a28005066207cc70781470e1a0acc95981ef10521f8c41a92b125151c1e9548dff04060514002829f1c6208ac6d48e49010219643428e25057e393415e8dcf028a080c9548005053e37fc7188da9010208ac72486590d0a38941998e3d02aa055c0f98e0f028e325c64c92c90e0e06d472385c70dc21a0c45487e3105207bc11e823f1b7e392c02e860503060bf417f921f0e76325c64c85b90f7a1cf43678771092a1462383cdff0cb206146f8922903de20a441587e30fce22a440f928b02d616cc2dc859f0bee1a0c95f8e4a8d0b37fc0c281f30362072c6f892291c8e17d40b592a103dd17c63f888b08767235440e4145828637fc95481451c32050c9538dfe82b74aa40ad400583e6383c0a380050766080c926815c876700140a383b30bce49440ae43b3800a0a1c72181471c9203340ad92a91bfe0ecc0b080291b520204232926e876700140038e4d02b64aa46ff80cd1c92173c1438e4303e6383c2f08e470dc236a4153c08108ca490c0f84287828e01242f68160848f173c1f1803708ca0fcc396868482b7001c7268e4903e6383c0a3926102ba056c72185a7001601146d484791b9e119416282cb16ca386471282e30305033672481470caa19646ff92a923da056a003ce4903e6051c2f5815d02c200a40248da91c86091c0668659000d091e7248e0f0da21b848ec8e470bf21dbc32540cd9c9217442328683115e1fbc3ff80970102001e9548dfe800b07cc70781850766386412380071c4a0af415f92c7258a38c46e78e4d1bfe080c0ab81550456492c6d48e49105220ac41686590fc61f9c3f488351152207c41c92c9000a0a1c341830f0b3e171c0b58e47036a37c2002c18503e6383c3708e47036a49fc6f8870505aa0a9c0028168800f0334954800682b322a434140078fd6072c72381b11be217d412383b31c3206146ff925724960a8c41587e7103e05b400381591c92171c4114159a4a203363f581cb1c8e06c46f885f5048e0ecc70c818503e6383c0a38707001a003c014804902b201146d48e431b9e0f8c2e582c51c6239340668dff24ca17c492982a3105a116c23287e91c92226c2d286550d3903360668e430b960f8c2fa895d0cc607fc34e86970676116c3688e3d05b205ac40e881f0fc61f9c42f88a1106e0fcc31082a709a61d64382873892bb390c6d48e4908f211944ae47078fd6072c72381b11be217d412383b31c32051c0b185c50bce17b42f58e491c8639341f187071046227c6ff48218fd2208244fc14702c617b472185e71c9207cc7078da908f2119492a869e90474b0432c882f0b4a1fc444f47eb83e6383c3f592451bfd1fae10181cb1c8e06c46f885f5048e0ecc70c8185028e4b2c9668e4b0fd6058c2d485c50bce17b42f581ff1c92390c726865707c61c1c71885a50676226471e87e705b2207c0b547eba596080c0e58e47036237c42fa8247076638640c281f31c1e051c0ac80451b52373c10a82c5019a39247188e4d0cc607fc19d8e3d0ee60b6439a816b0e0a208c3f582a6a59b4b2c1018147248d4b2e10181f31c1e051c0068163249b36a42f382151c91091e1d98e1903e6383c0a3824704064b1471281b1249a37c2962c147057a0afc6e792c51c99091e1d98e1903e6383c0a382471bfe48a40d881b51c4a391c15e82bf1c62373c72680450bd6058c1158da91c9202042e386e10cb207c441487e311521a0c964c45b08ca4854721424783e6383c0a382471c7a4b1c71281b11be209141218e4b1b7e19a40438201067638c2963c147057a0afc7188dcf1c9a087c962c0450bd6058a95ac4930ac1487e26f84e10a3210fc23fc3e700be1254301841e848f07cc70781470492091c7258dbf0cd2021c95481fc876707cc707814708fe373c02280d1256a475c0b185ab0bc2179c8e982b71c8e392437083b3258e4b1495981fd243e021c71e82471b7d4b1e10492c2a58b061414388350fc620a496092c3a4ba37fa960c65903d90ece23f8dcf028e011495a81630b56474c16880d1056e07cc7078e31067e0ce46ff8e3d24ca0ecc71252bf8da24af63de86c6a5771a5495cc65f0cc2158295ad2b506ca38c2925c1f32496383a95bc65d0d8d4ace6ff92b31c1d4ad69548dff040611fc6e780d103e6383c0a382b105a2495c718822b1b523924040865903e220a441587e30fce20d440f92af256748a411d82f31c794abe71280d1028e0adc38985bf056201140c281f31c1e4abc958c1b505e6)) (q (ReplayFast.packedGroup 6 0x390c72685d702ba0cc40ad813f1b5200d4718833f079e37fc32c808103e220b4462881702a606141934c97a50e204a121c15d192e04041214e43829a1c3415a4c9782d61f9e0a687130569090e0b5815d02b605340028de1192e3264121845b0fd2390c6d485d9007a01f48ea87e690cb221c43251d5800a378410592c28fcf0cc40a680051bc204fc04b87fd0ff6231446a88171052054c0c282b51c6216cc19f83391bfe38f40f5824b02fa37c203ec07d010237fc10e929a8487056c8ec82428eef0ecc4094699829a16ac15a424382d6056c0a682b50b5616e437f869882d705740028de102d638c419f87e682d738c40028de101a2373c01c815d055e035400b833102b6053409f8c971932485419f833906860f3c6ff8e3d02d60b3472682431c924b0441688c5102e054c0c283290eea1ddc72391d5103b06346f842438452178c39a873b0eee15e427285610fd2198434e416b849637c40db817a82bb056c1ee8243029a00146f0813f24520b4417082e31c7a37c491f92451c8e17342fa818d02a6204c46a881d02de05ac028824b04b236fc6ff815d1c9549160ad921f83a2487a921c1131b9d48a60a680051bc20acc158870d01a239341668dce8487090c0ad47e79bfe082c6d44243840638c41e78368847b105c01341bf8102025a0b4c3e309aa0fc20adce0f000a37840b481871be20614171814d033e056a0b4ce0f02d2090c19882e3029a00146f0823d0fce05ec0c181bf0c0a391c72585cd258605340028de1027e081411f865b03da20b4462881702a600e48e98dce8fcf0b8c269c14d002e0ad211ec33105c605342d9870d0306393402e8dbf258600146f085d7027e08f4102808303d620b446288170fcd090e0b482e3029a090c2d984d30305090e0a682e3056505a6707814d1be205a41219229048a09046df8e4b1c7a021c94641699c1e00146f0813f02d2235440992430fce48560028de10bae393438680051bc217142e692151c8d1f9e3f38152a47f00146f087e7806a36a20b4cdf11c1e48fc414881d029a00146f0813f05a21f9c0b485a30bee000c0288e4b1b7e490c0f78dff0cd2021c92e8200a48700146f082111b5148fe6f88e0f029a00146f0923f0562492c0028de1066204fc9618829103a07b40f585a3000605b291fc8291c1e05340028de101a2373c921923f000a3784922924b840a4b0a922c331000a378409f81ed2585490e0028de1105220746f88e0f027e168c0b6800324860cc4961813f040a07aa921c0051bc203446e7814d247f0acc38682cd1c9920ae36886948fcf00146f0813f05a20b8c6f8818702d5091e04080051bc200d471e813f1026091c0f781eb0b421964198833323a239247188e19030a08a40a68e0f033e066c0c38e471c4a37c42ff82e30302134e00b82b0848f091c6f8882b0fce207c40981e3000a378401a8e3d09a6392411882350ba647440c28189031a389472383cf243f1dec19748a98da2192a269c0051bc204fc4548e4d0bc6134c8e8859f0b9a05ac72382d905ae3864712870d242b1dd439a44d3800a134c6f051d9845238c24aec52b0a3122a60028de10bae4744269ce31030e08a4707424790be204c0028de1006a325c64c814912ba391c2ff91d91c32487c8e88185242a390c1238e4909a6393416482cd1c4a38c46e782e301a206048e982b100c2018c38883610a321dfc19444d38bb6390c0c280051bc21c3426986fd1c1e1cd40cd87751c49134e2ed83e30c9a10841f884d30e75091e1f180051bc2204c01a91d1030a22a442f8659000e119412386d107de393421085dd0c9948562ff8149000a378490a8e4d05923894171817ca42b177c00292151bc1487e0028de10b8a175c2ec8e4d1c86485638687350e761dd42708e25058e373a8ecc95d1c8e17fc42f80051bc20aec16082c31c4a373c7268775037e1774327842123b2390c8f6c4e10e7947660028de1006a0f8c2ec83f109a61cf24aec8a9102600146f080350b9a47440c2819f0346383c7128e3104520f3c724895d23af1b4414c495d8cb21a0c003845b1c86257470c82e3064d475617181490e1a1da415a801701a606045b2c6090a3125760028de105820b0c6e78e4d1163011c90a48af8cba1a5a44fc10b0212009a44dc82d104248f241cc5b90d8d20de2fc86f525791f963f28008906b179c34b48238be61b6c31047ff8cd615823f8c3e30baa13541f947ef828e47523f4c47308e215823f1c55b08f505860a385e102c11c1e2f38685828e0582340c05f0a3110361f2840c83e7018c28c40078cb2050c0408465000d058e02e817e82bb021c366415b82fa17fc72341458bd603360a3815c800f490c0f7400582c61a0410180051c9a4944003400582c6051c0ad8161008a373c6d48029001e1a0410182871c860514002833103e60b1470c8e310562087c11592b31bfe3924066808108ca49b40f7415b9b521a0410181630bce056c6ff81f31c1e17847238e490dc203342e282871c8600dc040846524ee1a0a340d26902c705140028331028e1a040b18e25258a38641528e4d05961f8a152c14724b1058e3408145000a0cc40a382a50bd6058c007926b1c3238c43428dff066638f41e083688d0b051c0a28005066217ac0b1800f24d638640228dcf1b52012400681f31c1e07fc3318e49042a) (q (ReplayFast.packedGroup 6 0x15dc27147af8b021eba03dc14d00f549a626592688fe300ec3f84dff828637fa0aec14b02b9090e192824282c705240b1522f829648ba935c14d24d54dd63029220a43b052c90e51ff829a47fa366c14b0d9910161f2840488170f942054715899e1c521abc14b06ad035e26880d682bf051c0af4181829206020c1c149030507e60a581f882ff05240bf417d829205f20bdc14902f513a626584e889cb132c272445987d21162203c3e5080d10261f284088933161c24c441f87ce107a100c14b040107ee0a581fa83ff052c0ff41fd829607f224dc5870935125e2c38496893b161c24e449f8b0e127a3e2c5890f8937860028de09c3301f470c42b7829a0ada15cc14d05710ad60a682b48563053415842b3829a0aca8e9c14d23a54d1e1ce9346a5cb1d3c9724df1829237c292dc14b24b54a0e10c9282a3d7162c8f55373808611da9b8c5330c821e0209ac58b02694dbe20a8518a6db047c29f8486a6d7113423d48c7918e1d829b4c587082614629b3c2cb059a40da9b2c4330a314d8e1ce80f106094d8626a8d48a6bf220447045938afa164a9aed27707794d6e42883ba90d3233443453398b021e3499c48e591ce160447287aaa6a30c549a853598f1a16041c287450f554bb697684ef09da47e29abc5250f1a0e2c97653378b064cda984c5550a311fb618f83bc8013002444387eca48f052c92351db8b060e448ed489388264c22440c8931101201e42e880690e3239c438529b82964a6a271c4cb09c549962659264a6ab22549a9c85b077d4d461358375076922fe46088bea4931d549249304a69f21441de51fda0ee06b48fe534d80ce110a419c8c110654a2e2c1928a91b71d84181c30311b54c0e2c1826f01364c0c1dd534ba3ce4cfc9a4d2cd10a549263c9839f020e49249a351f98b0247e296cc58125b14d1e2c580f1020e04d29a2c44d0ac14d063c29340a6871e2c9a0c72725814c762be85690f0a4c72181c8dd11910c06180851706054cfe3c5933d8e4e1e7a989d3130eb947e68fc8120a677132439284d8a6731d041b992d8a66f0484940d28107794cd693b83baa6671b4c3cd53318e824b12960c57d0a4a15a49605273899649ca16fc2df10830cd4420884791ba211a997c4c907da135a41fc8e7107d4cb614f913a918f4b7c463532b8e9e1d4c2e15329a5ce0ef2938c4cb24e14c9e2a092da90b7217442d53258e521d82991c26f07794c864768877918221da98fc7270ec1478e3a1831323c54c763d592e10b254926924835aa637149c30b8762a5e316041c992f08b1f148c260858ea633133c2b053178bfe193298ac4d109960382989c4f708594be63c292da9123148c26185909013214442c88e71126202444892f90241204642e881090870b7c4668842a6231d2c3a385c2a61f15d427352c387721e3407c885111ce4b0a945d28b02414c3646e88db0f414c2e428885911ce224c4048891024214ec2c952d786f24b5c96e5277a4ee2392984c6bf092d4bbe9778808a60f1e443c785c2a5cb133c3c78714901f203c97283baa60b16243c983a10f89139e26584e689c70fd4271530390b24aa409153018bb61a5a97fc4cb09c54bf6449889080f70344158407980f2002c03d52fb8f260da297cc4ef0b254bde3c5879ea5eb0a7c8a152f38d6e1aec2e152f18d521eb2976c58125d94bbe4738888a587160496152ed8b26222447392c39012239496152d38b024b4a975d1df25d30ee4973c89125cb224c42c52e38f0a477c96d92e191124b7e47388e4a5bb16043a283790f554b6e2c0874507221eaa96cc7ab25af2394473885107714b561bf858325a715a493792c511b613b446e888b0b254b4607c878b0b0603a414f8383066a211c46e880b02414b3e2098442a59b237446d52cb8b060dc407c8120a5931e7c90691dea58f132428e84d910fa477a962c5810f0a49bc3d588db11ba23a2961c12109f61eaa960c79f0b26483690688daa57f027406552bd89961cc433285c2a5670c3c1dc52b18a821e7a957c7170f3d4aa6449880ea54f019c065528d9122224c468528b87724a06404927791ce2142937c7850f3d49b622b856082a700f40a952698a5615e427252658aee0fd4272525d88aa4802303c6090c0e14625b2c6690d8d05ae0a48b6505e21464304816a96cb05240be83290e962d9292cc5b90b7a035415b52578b7a16c402b817ea3db17a48f652558bb6192a929c5e30d3949460458560a49b17e40ee524b8a66146203ec07d2487389471880051bc20b1c92152458c0a19a49408182a47f198c0fd52298b721a5a90ac6fd0bb617fc0dd864aa3b3053417985ff037605f23f5c14d0fd5475632e82349bff196c12a808303dd37c62ff81bb02c523160448491105b029c414c05b0a31205e2fc86c687e7020c12681ee879f1be41e58298848f04c41d242438e9a07ae29986470f0105ae031817e82bb021c0fe407d80fa38c20adc3e308ca0fca03ec16b05c637c41708e3d02ba0cc40ad814d242a0cfc6ff824b048601f47248da9000a378409f8e3d1be2092c960882d118a205c41488d5079e00d41238153031a391c380829680fb0f3c0028de1027e08a46d4803500fa07ac41688c5102e054c0c68e470dfa0a5a121c15d23aa36a20b5c15d000a37841218e4902d60834961416b848639240028de102d6) (ReplayFast.packedGroup 6 0x283aa3cca0310fe1f4c507547789ae0fac23b5471872651c2a2ec5650b21515635f849690ff280c09d887f1419512e139809b0195506639692f6a5c7145c09a487fa5c6512c501813728ba1d645028a0b1426271c260887f0c2e15948ef8725140e2224445888d0af602bc43892df259a2274a2a875d142a13eca0c8a09089a51dc99f8a00a8ef16241b181010f26158439b8d80a8bb280c09b8a0b1426271c50891df11124b7c3e5945ca8eb0e249ed5473871a51c604d8124a89319b404681fca5c72834501944b07be512429992e3141651be5098a15142251b639294698f0a4b02971ca03026e14142818a0b1426271c8ef8889015e20c4971839b061205944fe809b04e651a450080f928d70e1c09152e3a5c6280aa34c36302021e4c1ad87c503c61a8412f546781f20e2c3c692eca8cb01b4a31c06f004d518631a863f0b85517e32e85c2a893282c5098a0307be15b43968a0d23be222c96692f71402512c09b89c702020d8c44492df2892517650a945ba57a27f2a24c56d0e5a477c44592cd25ee28049718397111202bc36887550f961e4c39b87c506b6516c958811f01c60c249ba8d8126d14b8e39689ff25c6512450a87cb142151261899448a8b7026c4fe5457801a515aa2cc79306b1515e2bd9278a8ab1e143a0879b0eba1b4c3d4545380fe025aa00c09d28021222a28c09d023d513e2bd8560a89b057c005817ea897282c28e8a0ca893477c446889d0ec21d0c4ff54478cee281aa22c8671035510e36186c10b8551062f28408a87f107c28c539581d24e52a1ec8d90f3521be04e93b288d315ac234886f09ad50ee3c58542a87321ec4088122a86f014c0555407a80e047aa1ac5b30e6950ce322844291a32344a18d2fd0b2550be3858734a85b201c471542b8f261f12a14c3130ec1509e2898442a84b104c24b54238a7a11b29c1c89d10d24e0a9f6c67727da119aa10d2fd0b29507e2ae847aa83b0274091541b8816179423d5419882215fa0acc5a502b1505e1cf87c4a62701a430e9312a82b4bbc2c8541385561c52a08c7452735503e31e85c2a81b17b4206540b8f061582a04c877111d501e27c8486a6fb0e0c07c937ca80b1a9ca01c48b091213e4a00c53f023d4ffe96f88710f0a1a9c3d484f70915478e1c191e2a7fb015c0ec53fb87d61c5c97f53e3881e4f8a9fcc5f90d910026004860f11314fde35087a8a7eb1c4c8e953f3a6be1e6a9e5d3cb11d94fc624293210f514fbe23693ed8a7a1e6a9f5c0f10eaa0e8c18253e982ea1d5c30553e7808601ca9f2c75507461f129f1c06708814f86323863d08114e5607c9394a7bf014c039457f813a15fa9eec87710194f6e35487aca7b31e143d453d789f61d829eac04308f14f4e29e87a8a7a315042c05327815e4b7c8edd32723b54f3e2e193cd88a61ae424b48a78cae171c3118683114e228a9e5c87709114f261a98560a78f026c1c9812523ee16029e2c10702694f0e01f8072a78316cc39953a9810e491a96dc39127524b6a9dfc6710dd14ef63a08580a77719942498458a773104c24c53b78d56027c7bd487f87da21fa9dac45108ed4ece20884869107188444188a2a763141409a53af8bc61a5a9d6c3eb09ad4eae227856091cf03cc47353a991de4e9e954812490ff159439291df10fb21f426b486f90de21fa9d2c83f23c54d5e2b29356a747122c99087ac8fe71fcc46153a181d6009a9cfc36b273b1d049cdc7850b014e6633b86e8a72f17a4204473d889a125a39bc73d0b561cda9cac78d070647e29c9c449090d4e4629f8486a71f17348e853578b22222c3149356a71b1594392859110fa13629c5c1d3039e1e0206bc0eb01ad4e263028182a70f1994364538580122262955c17325554e0e9c1875ca4270124909538389ee10aa9c0c0af1112165a9b6c44909094d5e39484d8a617011c20452c98d520e3c3d752c78c8e10fa95ec78525e149f63a68780a48b104c21d523f807e010c272523981e647ee02c8518a3e3100497f4de58e2e19c43cd48e781da009a46ec04724f9235e39792bc8aff15fc9b642a78ba20a9a46ac569259115f62be930a901315f440444458b161112466c14b23e1232e07c9356918315949634007841e001a167c30f059d22de1c591fa912315f444841538bb2054a459c14b247d0fce0a083f282b717440ad48ab8296491242ec1911bc91eae0cc92388247160c09145978afa165a0b6c14102d905c60a0817083df050c0f741f1828607c20f6c14303d90fbe1f183ee87e30f8c1f844878afe121a26cc4c909b1135e26484d68b2b15f42ca45818b021eaa093c583024d047e2c1811e824b160c09247ad8b021eb23d4c5810f511ec62c087b0891b15fc246448b8afe122a242c57f090912262bf8488907b217441e488391ae220a3f2c8d70fc9218646b8860902b235c40a48a791ae22aa437c8c110dd20164608804913b2334465488591ba2212436c8dd10d9150e4738542908b239c422483191ce20c2427c84f116d221e42788a690cf213c43347f7910e1fda2d2c8d50b49225e46a88b28b4b225c2d24899913a1692441c8990b49150e4418542910b22142a1537f8bea05be0a0816e8b1f15f42c7527f8bba49fa9bec0e90243160c09045918afa16429bdc34903f616e40fc9379803a0ada9bbc70d01a60b9415a44e38a56)))) (q (q (ReplayFast.packedGroup 6 0x190c3ee4d7d99fa085c6be55b98a1e16242c284ff1a031f6c3ee87010f01326e2c485850dfe1f72642cc85193606746804c85833e3212242c4490f0a121292ac6fb24a956ce6788c8b034a3512003c5d1000d32160d58c84ab5701740bd4d0f87262f9a686c09d171d1a0e32b868299d30dfc1c88b78992700fc03a42dd8bfe56aa0d0c2dd19d2324c69a818903423432674c2dd030a33c467c818f034e33a4ad98c84992706140c3819b033a343cad98c929a1b061416e8d0d2b66322aadbc05702fd56d602b817aab67015c55dc5ff02fd2ad655a8abb071a2cca55ac393071e2ad255bc09f01362ada9cac745272956c63b78732ab5f15a4a3355ad8b1216143ee55ab82fe006c2e15595809e5652ad4c7810fb5569e0dc80572b4b18140bf55a3809e05baad0c5870b121b2a668c5870b160314668559f8cb607baacec5f30c45566e028825b2b2956661279594ab2f015c01355958bee05b2ac9c6d12acd564634585c2a47b48f49508dfeab1719a4ac5558f810e1b32ac6c5950b2e14dcac64cd1815a3342ac6c4eb090d517628e945c96472acc04e8b22ab1718143675589967e2cec2518b38ab0f188c4438826ab0b161c2c495838da21b2a6b4c60502c50b7616e8d691a6a067c67c51b9870e03e49c05137858e414216ec2dd1a8a068c67842dd833606a468042498492447c8578253226d092612491b9047e436a124c23b049243b216dc2dd09f60b6aac0c02f23a155fe031805d093155f62f382210d3955ee331821d02b955e62e99577115b22b43415577806a4742abac59f0b461a0a9c0c09d09624e0409155738d5a1eb2ab8c4110952121aab7c6ab095e1222ab5d56b1fb640ec160913caadb0b1c15e901caad755ac7e882c7206155ae15d82bd1f2955a6ab482c7057a40caab4d03f058244faab3c65d0d29559635e8419092d558e2bb844d0d1a100423a55618146483aaafc4390bbe010c205555d8a4612a42c8555b8a46165aaacca5909c6296aa3ac78d28e9555e02e9506aaab15ec08d53838a4e185c9c14485895e1a9caa987a909da13dc2c894090909554e47688ef10ee4bf424284eb0b2155467649021042e4452aa7c23703f555368be91030dc245eaaa5c31314755526100822caa8f22fc4475545884219228a0c24b12cd37568a0819f032606ac6ea5141a28206940c68de8a28345046eb5543a0963bf41089112aa8341241058efaaa675504a998eb5041a3a32a99c20f2a65550677f904d04164342a9fc6ef24a904ae0958085014d54f68c890c9041e3bdaa9dc01900364caaa9cc039007a00d473d5537900e2252a9ad0491df608448885533842e403aa0ac0b50186505408f5531842a4362a97c2071db154b687790ff06664282a95d01b20d2082481455299d3641a410a9028aa4f19a40fd514183323ff281ac1c524c52ffe5ff829f17a5402e8059035041a082c7725035a066083c744500ba16e402c10b8eb09fab3f5481a90f9040a40ca81ac209041a40727ead0b7213e084c8054fcb8bce1fba7c5cfcb1faa40d41658f8a9fab0b241638fd49f9745047e582cd2055548ea918e89040a3b12a92d3bb0ac1548e105820720395486758909f0422402aa8fc5e701995476529951b8e4e2952a8cc4bd098e2a02a8bc4890a6e1642a8ac645259d544e2b38590aa23159c25d8590aa1f02940518026aa1b011402484e4aa1716d42dd86c8aa1316a4364550783061d4c30287c4aa0b15e497f51f981d21d0c292839123f251f6a3e8592aa0714ac96755018e1a53fe2f18734a9fb1cd42f484e4a9f7152c2a6835aa9f3181c0c154f7a3d653d409a84450aba106c24c54f58a2a03bc24c94f388aa009aa78c49d093614542ae8134a4cb14ac93254ef8cc211629fac35b27ea0d52a76c5db03b553ae3cd8095284553a62d582b2a9cf221c40d54e58b9a47443bb816ca9c703a4a398a2aa9c316e439c54458e8a4c72460c72d1181040ea2283ee81af040c06b484181f21e2c42054df8fee2292a6ec4a32867112424453a18a5e50ca8f1c0ef2741210614f83831082478aa6dc6770f161e828f1c0e923c5536607e84590ac15206a408126a9af1e443e254d59dae082c85754d383f25312a68d25f0ff9533e35f80aaa99b19fc3d054cb845a48bc11b549f8e4e527aa62d4c5299a532c85154cd840a084475a54cb84163b22a62d021298a403aa64c20504264342a63c20d222953161038e8ca98708141088ec2a983033c07a54bf801649eaa5ec045297717ac94a54b9801a007407054b18a4a52c2a5bc047081952d629c8592a96703a44ee54b18a422a52a57c5fd0bf61462a49d4930b2152b62c58589075d4d7e9af926e918f1c9c3c288c70b0152ae3a0874314852f5e3a0874317ad52a638691d2a94f0d6490e83549b0700340fe4d519b0633f41618d50a3f314ec29c91f8a94b0a2411b54a383ee170aa50c7290e4e2a6aa4fc8db267d52762638594a9370404a2c549987fa037c9345497a8f210eaa4ac5f10d05524e4728888a9231c943b0548f8a66190421d548d8bfe060aa45d2cd101552260068072a90f1aa43d75485810e009aa41c06d004d20d6331883490ff280c09d887ea9034f74245547f8f1a0e242c0547da64e2222a3dc0e1023551e6021840ca8df0fa42b0487fa8f221fc505946f141921fe501887f0f9e) (q (ReplayFast.packedGroup 6 0x59d2b3ec7cf156159ee29285670f9e2ac425e96738e82164444480af2cba28aa236d67306c60d9c39385250ace164c960888b0a7a1e2c4368a01097a11b2b39c7590e6e12f439391a0ace30274549539f8a4a159c2c9888b259a59c4939926907f64e7c1b18a41267e28ba9cfc5250b26222c966888925be29043ac933f0e6a50bc517870d02021f3c1ac939f148559c6b398a38a957290ca559670ace71f3cb3956798d12170a9fed3fd00e50cde52b8337070e28b2a3fd47f139159de39294ea866f295c19b8a2caceb597450c5673948651b4520446d8cfe02542365671acba285a5b4cb692cdf04dc531566d8e5221f2a49c785292559ae44e961e96d32da4531565f8bca52dab0fc7432851117696686290ade148439284d708ba587a43ec4b507da21f42c84b6996d2276aa92c5eb0e692da65b48a9ea9af559ca6b869496d32aa45b4965ea53b23641c592df27392da6292856f0b26222444592df0c524b345b4929d01b24cec54b8727267e2944a928aab273a0e4c5135525872e040406f85790996248c490845b0b121d543c9966728561584a9288e70cca1164247895d0a32289c53984df096a026c7be56678b121e4c919835aa53b15bc292859311164b3499f8a5116d2040422d9519253a1c9c3ac873723412da61b183672cce2da439396698cfe1e72b33c56f267d117622e879aacbf2aa4b2f856f0a4a164c446889d147a1d0c98f566580ae060aa75d2cd10da15bc33f94eaacc750bc39a82ab06b1598694984e8866f03e404d812283cb079419b565f862628f2b2ec3930136524cb2dc54102455966393963906070c0c3af565784e209ec4fe565581f24c0a9aec3b925161d8e42985410d474b3499e425d86fa4d749ce40f7813612fc138837b245a0ef427784fb01d2039c428885510ae02bc418889d100a048c3b1931b0192032c07b86190c1e0254049806b0fea0ecc94395a304c2097435181f0aca74d243ce47f38d56593c3f986e8aca312fc355964f0fe64e62b27c6ab2865536e2b794db2c9b4d241dd564b8016003405356498a5e4b3a916c09b06f64a0409248e586fe2394277922cac8f112404e811f27ba121ab22d6132c874d241df564184f20efab1fc0f906e24cdaa11c539284558f615b830aac77037406f802691cb1d041bf83bd266e21442a088e4a90714bc209843b0886010ca4156398e4e58de33b879cac6b02bc96f81230a824ef2b19c62f0c764c1a618c7270e5230c2b18d19121a20ccc8a3562f87ce133428c54d9803a1344a6c552baa5658bc109820521d558be89a820d215d58b676b84d51ce1429e8538215040e4372853d125041e429ab15c0ff08aa023ab14ce811cda084c73856278a12133c15b8306aa63081ca985625a21e446426a8fbcac47105c03256218bbe1032992c5212649587e264856b11091d7e3af84ed0ec94b163a0856f0e4e4b12b0ec7af264250caa1dc0f92875136629084d8ac3725244a58026ac2b0dccb0a54e18b525382b0cc74106fe4b129f8c6a727e1585e3aa874f056958563a0856b0e4a4b1246dc72711b555e61f595f285bb052416e554d842e55e290dd21b2a99584e2b794daa77715249dd52db81d24b6a46ac72d11a94c0e1bd930299a302e46684ce9872633a2b08c03f00e14b263a292c8aafb198cabe5137859644daa63c205298d583ea588a98a8e703a4a3955d58bd25752b06c78525b954fe2fc953eac170154a60556188aa558281ac0412069582604381f8a76b15ec9da48938b12224a0a9c13f02a5056e01b815aac0f1c442dc85b30d921c4c3e255d78a52575aaf5c78d06e64ef2425c3351096211c95488e92bd558164078122a9e7127424d841b29e5163e2c784c1111e22fc376495d899625722a1c0af0b061e2c96580f909e6150ab01c4cb0af258062b093bb81124eea46dc74111b649baaf8c3e50b7e16b42bc95f0aae31124ab855ff8e9214624b2c36f06da2592afed1631dd211948ae55fb8a5a5412afcc36302020e64a2c55f78af611f2afac8e9259a1e6aaf9c5290ae24bfaaf8c73525fd4d5e3cc856089b31c9426c51c1a382449c36b91c29fbf14949ab4f9d9f163f7c15d8f9cabdf1b1c24f55ed924e185c48a55d99baa26f4356896e9bab1aac353897a90bb3754aec885d200e06746f95541aa824332af5c0f92bd30e2caf3c5812bcb13ec090434d869a1582af1d5e1218a084c85055e1840a083488355dfaa9e08baa0ec38b283957767638ef304123acaaedc3e907ce5152aeccdd51c2240940c59076a91f0f941f3948ea7e714b48b8c57909c9459629684e4a29f03c41845059a2e2416415d914ea29345248b282bb209d13662b693f309b14e6625f9398abaf15c427255d589c2102aa07c633281d1e8e13e95d48f3b1e7429c87a2abab19e4374538d8a4a4e32ae9c81111e21eb2642d5c51909574625c8c1092eb25d44bc85c2a89b17fc0d785e12899057e0fc81fb001a057a583c09f160d35f66be8cb4ab9f05340a5835c8f5705043d555b380ae01c2642cc852b65571e2a985510b12162cae38358ab9b539c310415f8b52057a694d35523bd330e6948ca9041a330a694c20b042e34a2ae5cca319da083c68255c99a6a08546b655c785d20eb2ae2c5ff02f9570e1d68358ab8332d467e82111a7156fe2c5813cab7b16242c287db2b77) (ReplayFast.packedGroup 6 0xada236c13b08d95036024940cad73026c08f446d88da2a8ab5bc5a90b561e62b5ac0d1056d4ff69fe806d03c15acea5e96b1a52657cab56c17b02fa0184303569d8a524c3c9cb95d6ad2b19ec13e917f812a3b4a36bc6d722fd5a3e0468200ad13105c4ae5681828e052c116446f829a0aa4956446b88d614dc237543bacf65a22236c72708d913662f687ee88db04ec23644b78a424cea236c4b708da13641ef968f2d3a0f84b4a44d9a876044c25b846d0cee5a3c26c91a8ab2f034418244d9a87611b425b83df021a044c368845b0eb21a6c14487d7079a13643c9949b06b6053406882210cc607d434a85ad0bb607640f0803f2b2d136633b80d909b1461e080879306b545f688391870dba45f226cca4f0f16136454a44b7827612daafec5e50cc21a5225bc3df2876037406f8579099611b433b86d108b61d643eb8113021a0f34afe954b2d3a1d5495596b1096e14acaf892ff2d5a0feca6b9680ad63552c3aa969d2556037406f857909961b4422d87592d32137caf896812d5b526cb33814d004d57f6b5886d108b622c4b4c95fc896f1b4422d875914e2185c25b91c92d5a4712b58c4bf23015abe3318694ad5b176c32496ab8b621a52b54c66304015a9e02280e0ad4b140c2828304ad471c2c3cc446d8762047423656a18b5216e439a569f813a121ab4cd51529fd5a5e0298070abeb1e14afa543b82760f7ca1d565d844e1a6aa1dd65d07620474147943b08b60f641e683e12d2e19dc39391a89eb309cc04d92ab014e3d62b4bc7272d325a5ab4ec31d13e95a6634d96990442179cab3824914495a6e180830901da0adab4cd1372d063f22b4bc7272d2b5a0c885566583b259940f0565d8eb2597439b568f8eb21cdab2ec13b2cb955a6ab48fdd1f320aec7e9568b85ee0bd428c568384e62892a1ec78b271a50f2afad5f5273959ce27f8560acbb1d64a1d87d707b20ec408e828f079a15e4b2e875908b659ccb40c677149e46441c38a24acff1c34a9256738af259ec34a87912ce559ee2f185e509d159cea8a87352ace49c428187c4aa2b16ac2dc8694aa271a849cc543b87620474368846d827611b29c6c5832875231e29088c688db2da4236828f13b24e344ef547f8892128c35695530f5d51a620b8442a71b4e3429287cf13c20c4c463838f13914e36292856701b2272c47a88f328d20d8c1cb87cf13c21d043c284bd0b224e34445888d13ae4b3444e87270ec21e6cb34830d063a19c44e389c5051a5a4aa34c9cd0f9e27843a08567267e236496f947e919714aca8a428f96d20a3c46596730f9e4c4e8fc8ab0a4d3128ca8948cbad1e0a3a2bfc5e725290a3e5b4828f0afe14942b384bd24d115fe5b4846d051e232cb3d8b690e4e51a43e785250ace0364989830d064227ec39384bd0b264e34444888d153a02bc438889d10d2132c06f857ea6271f3c292856701b212f42c9938d1112222c4468a9d015e21c4966889d10d2132c06f872729d62854b3f89fb063a15fe98987610ebe29e439f84fb09ee1834295857f15264da496780f300e159fe146839706c61f3c393892d125e5a4cb3ac6710f39232eb3f85250ace59d43a0931d11965a0ab3ac5250ace164c44592cd0f9e1c9cb40566383ea0d6a147c46d16d228ec1479662acdb59b49ce428f954659d4527839706c6247448f80d90ade1e143938a252d160e4c27793bd118e23a4186831d0c524b344fa933b0f3659a41478a950ce22834b49c0df01ba08cc11b81f503ee055c01392ad0ea24aaab45c7850e825a2ab48c17503bd4a762f5868491a323441c58393170923464688c02918f1d04463446d88da276494e846d2d1f5a3c5b456618af249ce9399660ad1f1f3c5528aa301d21d0cb46c7852d174f1c5125689a4e61024274529d88da4a744ec56858af2158294ec46d14764a7455156758e8222dc04d8a24a53b2da494e96638f9e2a9294ec7270ade1d6494e8a4f06c60e5cb3187372cda464a9afd35f09ad59b61c98a24a9fb161c209895ca95715e4a14d4fd24e123461c38bb888db159c292846d0e8650a418988d113a212d42c8888d113a1d8439389de91a314942b388d10ec24c9438b966ca85311b42928567097a1644a558727285159ce29285670e4e164ca14c88d113a1d0c2929428acdb49cc4eb54ab8a4a159c25e8591111202bca71546da8e628b2236cb6908da51b44ef85250ace274425a859111164b343e789e10e4e49baa36cb6908da51b453b8567096a1f3c2929673156151b65b4846d0e4e14942b394ab096a1644444888b015e4b3499f946d0f9e5a043a09674a8db2da4a36966386c615e4b2ec10102354ff69fe81e0a95714942b384bd0b22222405787cf14f21d04b2e8a1ca8db51b453b94ab153551b629285670b26222405787cf28da12d4a558a9d0e825974511546d94f251b453754ab8a4a159cb3652698b22222405787cf295511b623689cb13be1f3c4f085250eb21c9ca3689d724e649a41fd85672cc612f44e685912cfb483497b529d8e4e4a7497b539f8e824c7a236c5670eb24e7c236927324d20fecb3196852cf95a1e44480af066d59f652a88cb2cf95a1638b87cf0a4a164c444888b25be4b34b409467273a5a0e1c98a18ad034bdc52b566386c604041cb966288db11b4b3d567f8ace14942c98889015e12f4b3e874128ce))) (q (ReplayFast.packedGroup 6 0x14842b584d6a5034a04277963ea5030dc49405303a9161582940d63f09f61a8a915c26f04fe2c928f3c09b072658d27b8c36502353db63aa839f285523969a483b6917715bca6648858ade4bda439c7270e5231aa234c09b08d111b627d812488d30274510445d863603e41b8845d09de4a2a22ec37101f20c6c8f3928b117a215207bc31b11c9031e2368f71018e11742348aa9063603dc142854301f20dc494081228ec75b5c51540f781ee28aa2a1c09b145511a63e6845d018e0c6c5588a2b06fe09bc04d83bd2c6a214222ec72708ba031c3b1854308d1160e30c875e88d31d6439b831b08d2160c08e96d310e60d9491380ad2c862a3404e8f6c90e722ec5074543818e0c6c2a146a3a4561d822a1c0c72da61d643b186a30a5e15bc2a1845d0e6e160c9a58365110a21cc981534b910a283a981c7592daa36048b3919301c60cac176936890070dfc401445d8e4e1172234c37109e22a3414294da88bb031c18d85750996031c9a5930308d2160c080858508ba1e4c2b086a308b61d649be81132dda522c1b592272c864d32a45c7932cce50f61ad93e38cda11629bec575099604042c287930ac214bc22d92712bae5a841fd84590e6a0234386811b06be0d941b5839f052e594c913832b1d8e118c881445da696031c22e831b2dc62aaa9a5c0c70636031c2b787cd26064d2c9be811d2c322a4cb69809d094e28541b280ad1ec94df6b0c8a56a69715bc278961915254c0e39386a30eb214bcaf894990996031c3b187d90a5e0c6c981934b0cee2484b6f934dadaa03a451e534baca64c0e1bd837726065b8c51e53038a5e23ecb6f4583917629422a1c0f906e24bdc46c80af0b06150a953c26f143148b6b6b8a2c91b7485c2b04763818e15bc3e6831b2c3228b41bd93030ec60ee2442c677082614bc22d87590636590cb2c87370c1a1b948e494970bca10ea2c1c4472dba048a279c26f062e03a491644f1813a11242b7858301f20dc43c5812309e2202c2798884917b22749eb46a3818e1a8c45d8a730f9a117453c48bb850a0c6cb2146a3818e1a8c3938285097219dc30b86ed2de622ea351c4b90a4e15bc3ac84690d4619fc45e8a51141e0d9418d88db22be2aac195839f144e0dec8c648bd8e4e1f343518469097222f4080867f0ade116cb0c8a1506ca4684b7388b1232a119477d48bd88ba295a351c6a30e4e0c6cb29887386f6289a351c7270d450976137825c8d471f342b786a30636594c401c37b14591a8e1bf95f488d315bc234446b8d4250aa234c371269511761bf92c4818f299c3518a630cee522c2ba8a670d46298c45e937d14be031c501852f0cee12fc2b7841308ba291408083651436026c13984690c525bbc25b4469900622ec065934d0dd9117639284c90cee15bc22e943d11765bf435096772731031e39285210a5e12fc04a827d08d655e44398803117618343d186a12dfa4a9c52e809d08d2121c06383eb27c54df653386a314c619dc9be948b94ba02743f98a1aa6fb299c3518a63117a5264265852f0cee12fc2b7890f122215d42c287590fb25b7c518937d148a04043c985611436111c04d827328e6202c406886d100a119c06583eb00ce5bd29bed33f29164df2953d2052c92026495356fd888e1124a128a5c917b299c3518a6314b2185c2938677097e15bc3938a1b013609cc37688b9117622f405792cd113a1e6c3ae854109f6047ab3bc273143555e633b84bf04fa11ac45d86eca9d7129c24346a394ce286cb7e856f07261e143a085810d4623a2235c86d012a19fca75967708d61c5cabc8a5eadfb1f3453456fb8cd248cc0fe84cb2972046ab7cc2e50a314c3e294930eadef13dc9b656f58a5e104c21e423d87ce08f2b79d2cd0f395bc613d83bea7df21b496693eeaddf036408d56ed8aea04043c98585099615841f494992b9e14bc3aa839f2dbe1f14b33835b0cd211623f9c4bf04e61fca9a6c60d26995bae0fa8232add30404b73c57502355b960899270a92f104c29794972c914fee2f285db08751d9644e88690eca4fec2154bbb850a2eeab71c2852c85591e35188c8ac87590cb1c44f18b06112404e84a72c8e047c278888510155b861c38b9aadbf1d542ba858526d2104c07988e7242211542b087b5092d5b7604c920097cf1e143c58be6a46748cc4664bb38e860c5c3b040098c2200225aecb5d17660a045924b5d84d609c45ae56cd8a965b32b29d65307715b6e392879ea61b214c2a0930cad8f157408d4f719ee228ec074846d14c20ddcaa596d515453dc6b63846d14c204043ac8aa30ade1c9cb0c8aa50b120e7c3aa879328561f8435f86f1144a2a2c1bd80a11ee21cdc8db91930cfe0d9450656d9883a182ab6bc26f24595b562b7935cada759a4471885b2c813dc622d96031ee23dbc2318e62ada321c4246564f894a0284b2756cf8d9a5a3cb65c0ff0ac15b1e23696c708da5b2ab66c55f02355b2eb65837b06e22e12b65d6cb17bd5b1e551856f2d8d5b2e1c38b92ad9316a4347820104615b1eb638a60a86b169ca1a56c7a696293ab44c8e72d115b1681b913905823f5ab61c7270e5231ba0c0c60703015aae2d396aaa6af16fc2dd83e926ad5b062d685b50c9157be2da83e70b760fa4af751518582454222ec58301f21e2c22e56bf843a1a6ab5ec053014d5aee18483010ea2) (q (ReplayFast.packedGroup 6 0x4d123c4c4b1013a1e1e43880af0a8214f4a03475d95621494a75888b0c5215ec54e96ef096d1c8e292968729d51bae20184e48d6b1f3c0044619889a5cf2004c0090eb216343eb4583a3ce28aa243c09d2809112ea368a4283c70fac9f640e78af6157423e40e58a260192004c5250b1a039408083630f260e64ae7949b06b6078ca758889111a02bc438889d0012248c07383e10e4e587c51e941705561a843078a8d0962027412fc44b04bd0e5631183ef0127218445140098a4a078ca75888d113a222c9668889015e15a407283b10b1a1c9c1ca84872c3e28d448188ff0cee4fbc3cd8093012215043c4878700125ae450b4487890e132c1cc810106c615e4b3387930b1215841f4852529d6223444e872707be131cae78755282e0f84b0185830c322794955963b02351866139809b1ea1121e29294eb11161c9c446889d259a121cb0f96391469121e3ac87370a4a1e4c1cc94eb111a2274445872707be131c44788bf259a04041b1835b07621d54a0b83e10d421e8c43f81f50b0658e408e8a1f1eb227ba1cac52501ca1e4c1cc81e329d6223444e888910e2222c39383df098e4b34057856902020d8c19885890f4a0ec43ac857b07c21bac26586190ac2111c226961f120623fc51b809d0d4a122424383950d691bae29294eb111221c44458727098e223444e8629015e15a41b181010dd6587c51c8fdf01b25552375c10106c61e4c1cc835b2936573ca0b82ab0552555406c80e12676004c511860f0d4a2a2235ac11f09ee15049994619a9360aac3c994170eaa15ec080835b2b9e162426596670ac20fa4226937506121414079963b2955097e258940083c703942928aa9098e165c4448895111e02bc4188807117e1ad408083630f260e641ad81e3282e0f7c1f086a1145609cc04d86eb04be032c306861902ca019c0ef89f88d6b538c5204611813a500a307c57b0b121134a21974b2df50c8629294eb2cd62232072c52506420394a8c8597111202bca358a2b0a4a546439140e7876204749df40e5909a120419087a50b1a2fc452a8525098e165c44788bf111a227444592cd111202bc52485671216241c1d8858d0cee546c9f7879b0122024c2a087890f0e002408f941501361bb49cc860f0c22493c45a86b4801313ec07380e500121d725f8c3b1023a2fc2426c3210762163408e9381109a4efe1478a80909b03e4292884d1522558c54253818762163408e938117e30a3c5f853818a4a131c2cb888910e22864524964f14950c862929747098e165c444888b015e4b34190946b2e8a28aa426c525098e1c8e2cb888b259a5d12190c525098e165c44788bf112a201c4448871015e15ec52a8909121a28642b48273013651cc0658a2f0eaa0e6c3528a4b089a1c6452386172e7201a4375867913d21a8450083210f8a0d9c144974b0f1e4c1c0ba969a8e331134ba1847b0d424efa352c09b0d56500a225c4f909150e5604e85690a4a131c2cb888d113a222c966888910e213e427d80e9090e122c29f853d08961a949c09333072a1c64391924f10995d2e2bd8693046e17b423e5373a6e6046aba4d3d500e54cce999875cae8f29442928a27155251ac97794eaae8b15a499f546b81f251aaba1c44d28495d0622686c326315cfe2c395652631558e25885670b22222405788712e7d236eab188daa633170c90b9318ae7f112404e9406ae7b15ec1fa8476aa2f203405788771112545aa35c09b28d55cee2268892ad8f5b1c23b573189825cc284cce4720ba062c84c57398c2e163ab9bc4af181d5cd63568b94ae67106428c547f8ace51fab98c4a918455cbe2f2840cae5b0404ae7572b863a27aab94c15113d5505e3aa9416abab011caea572782e60192b92c27b0775595eb2b9723944e0994507572190b24bf4aad571f90120eeab8ec84f104d5c6e272939709cd50c6a188858ae3301149315717829a052418556ff86ee5bfab8ac0c714d55c4e38b930eac4705ccb115711829a052c1aa570f808a4a72b35c7272cd55c362f285e325fd21ee43d8811023d305e2f28696971b305c1c98b8c97db16c434b4be997d213042548bf697d32fa42578bec86af198c1ab53ef8ad2149408e828f0cee12ec2c893ef11154dce2bd855d26e64842b85c5bd0d2d5c2633895dd041e0854850482980be20a2b83c7010fc14e369c6844708f552462909490a7db15bc9f652b18a764ac2a0dd41b08ed2eee1378bbaae0b0ddc0749336850309c41408b2a975702745d557038ada5c0639292f6adff0dec5bb56f3ade6222ab7ec85b07755bb60fa835cadcf09e41dd56e38d423db2b6fc6790f395b7602e80a6901f203c090540b88a2502ab6ac52529d512de2b684b6a8ef2364470938d1102111ca3b56d38a0e1582a4cc3f524ca4ed4a4c56898ada4bdab2cc78b2c9a1e7ab29c2710775590e142809d2c095266a4c96892c7557d639b855b0a9650bc20095f4ac7f0da4b0cc69108f557d62f18474aaf314f429b933ca9d715a42c95353a6a6234aa66c4b3098a29b29aeca73095a2a32945c72706360ee442a889d27ae4d7429d928aa7af13bc9eb47658eca2152a11c67f012a508c45d44678ade1e8429e8466917b13bc45e531b88fe14623b2c6170a4e22743b284f726354e4e2519392a9171afc7b64583863a160a9bec3ed26954d3622494eaa697) (ReplayFast.packedGroup 6 0x112c5c38a5708962fe444492df14a2295495e8a18970f04742c6813d0fa62e1a5fcd3f1148d2fbe07c92df015e1e34af44b87a8da112c2c18bef18e22e1c44491df15312e1e0578b8728d6519c5df4b87980e30243c2947d170d2fbe5fc844b0b06186463280af11124fc46278c512b5e2fba632cbf90c3204742c6813d0b0629d426183d90b06112c5fc84cb089a161c2bd8c650abe4d5ca0380df01ba11ec34387990b82294ca0e80990de253caa0ec0f902460e2c55754078abe5552632c4cb089a15ec41880ff08ee11ec20186870d2207fc2bf954114212fe6225858317f212c4a038889015e294c07c941d155d2fe65fc8c672b5e3192b9ec5892e815b5e07496d6ae6f027404d8ba8acb718145b253dd815e596ca3e52f9813a12c497c85970a7614dc275812327ba5a7ab7ec0872db921ee277887aacb7026cb2d56f78a76165243dc09d10f61222b6bc30f2dad097e04e84b125f216541b588890f8a02bc43886a104bd501635f9404addf0a14a4e9693adfa2252aadd3272e9d52d6348847ca93318dc3c0545baabe010c20585e90f014fc6261955aa74f0c641df52f9896216549c88888a5b71bec23c51db82020d94aaa472b81364b6a352c37706f62e02307d60723a5112e2bd810108961e4c2c4931f0b06163408e813d06c61f2c1cc87cf2b9e0d6c553872b07c222243528a8f089a158428484cf0c1e50aa352c871015e131c3528a289bcb0ec409e4899815e4b7c3d687af0a8257922bec5eb0e7513d61bf885110b215f496f92fd296a13d23c4c7850a870c3c96b4487864a1e02225c543274e5cf4225848715522ac41b18a2b072609ccba8458f8c36163a243c0d90ad2230444c8a9d11121e14a3e8a228897112c5588aa9098e1e2424388888f13165c2ca955b09d613b429c853714ee18649f88a90890f2aa426581010af602bc43884871522161c22685610f0651f4515444ba8da14b426581010af615a48ed892f125a2aac263949d1112222c44a80af10e21e24966880728de28542258397064628b404d82730d4a032c54980670b0e113430c856114f21e5c3ca806913f60a24b49973702ae3794b7751db8ad21e1497c91db28b65274444888b015e21c496f92cd257a52642578486a9330f841b180df293208dc33887a0a9330d8c1cb97110e9a0c8c26581010af623f45108587089a1864ba58561242e1a143198175255601cc0ef545b8ad252642ca88910962516aa4cc7851112289ca3ed2df015e0e4c27a9470a3b751f4a4e8889015e4b7c8ed547d947a51f496d8523013a516e539861915194be62b492f92932283c263859511124b7ca2d549986c60e5cb88874d2e8e15a41f096f72eae248c2b495c12dee238497e8891293229cab7bc78524de1e8433896f72aa20b24bacc2151d194be62b49759141e4be44ff57598f0a5d6451e80e90e8a4f1c51357598f0a15a433c87a12eaf2384baad2fd29395d4e39696de9133477c44c8594a8db160ca368aacaea30f341f0910ca8db160c55787850e56222496f946ca74f1f4c9d3574f91121652ba6d47325de1652ba3c0df297a4a5420095faa74f160c5568aaf2e7a03649d388c115314e9e5568925124e04042bd93a6ae7b0d8c0809554a74f1c8c54793a714515ce606896a6ae6f503c0f057318bc21fbab7fc33906115bee2f1873aadef0f7c81b83e1042643f2b49c3632e220a24b4956ef8f2a1e5ca0792170e961e02b69c3e907ca11f2237c2ab08dd5ae63c287a0acd7399405f8f50a74f0e4c9d3564f89a2133c15a56398b121e4c98f847b08ee179498c5563862a0ef29d3c7852ae64e9c47784ef2a374bf4a7553a7aae623bc05093a6a9c7106424c4c13a9c65cc460954e389825cda638c5690aca31c2a37c6790f414be697c84c728435084477546d94522abc9788aa6a3b7476c51e8a41257a285a44cc4c7152d1caea0384c7154d1c7638e872b1131505e3cb86b92809505600d802107ce029c24c539190e202bc04e8125024613e49c854078b2a15a455654058b0e1134b69873ca807128cb7b5401898630329f7c313146113fe27e84ff24654fb628a8308a70318e49c053bfa68a287a5e1c38717854e761c9939c9a1b026c68653818c5a170a0f1c71703c54dd626592650ac21134536534586f64a2a99dc451011d4cce348847b08f2113cb47823504660a2c143531f899a51ba98ec2650775493e2b487a0a3f30c6cb2051e78c322a427efc4b1181d3dc626184c718253d6630186c897e315a49374bd18bd211f2073c0e70235242e2638596920f163409e490382023dc247fc31b2de1236e3c5856929d648343d048b78e4e1ca45e848b58aca135a43fc3712dfd1ad622696d3093d160e00485438b1a047409e428f86364c7a004c58d023a0ec400486d1051e1ad42a193411509150e35a85830e82149443f838b116e4c742a1487f8eb229543c2951d2581160e00486b510fe22d446d8a9b23be160c44448dba6821ad245ac363072e5c44080857b0e82149445a839323ce4c74444892b0b2e1c8c2588a90916b4d04515487fa3f21d042928a41263a0e4c50b484d8c8a10ea3aec44d09351ad62c683b1023a0024368828f0d6a1f3c54347238996161c226956511b51ad629286b5156253ac444857b0e4604041b187270eba132c96087898f061e2454988318b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe403558018b0a16243ef57ff80865102bfec5b90bc60da439d857902024ae2bfdc5b90e75537e31294df00d55fe62f582030a5a4a542bc950cafef5a8434e57f58bce1fbcb3057f38126189abf8c5b90d39136e3f794bb0e765d2c26d950cafdf108403957ed8686558e38982b690ef09fcab1480d839e01e2244c81111e2203443b809d0d4e1222bf5c52b00f15fa68f18518afcf0dfcb6157e586fe2fbc9ad448b882212b424553a38d5a4e8abf1c26f07755f8618b9721ae420ef2befc317280d5f763a68306a7930d449e457db8c8e5f32becc74903d54ece25693b2afaf1a843d657d581360e4c09143b584d60ed2be9c40b08f154dea9b8594a8ff0df4a3f5793af26214a965d2f711b2238405792fd25965f4627794eaaf9f14cc9b4579d8ace128cbce57cd8a66110abe5c14d02920c02a3ec5cb28f95f26083879307420d6abe3c1d10c995f16be2900503324262be2c14f034a42627bacf751eed5f0e3a087ae9eeb36fc2138f74af83160c06357bf8bb61a5235ac5870af61ad2998c56d0e4a4cc2bded5bb0f015eee36682010cd64f4ab61c7852ba74cd49de54c9ac9e474c3898560a63b0dbc98e4bc586ee0dc45e2549f857645629d2c45101554cf60a6814b06bd22f626782b6909309cc5cc42df8f161c9c18d829f0e860b7c29d933d293e236427793a485bf1d0c19a82df117a2122587c08901552c365878b190e5a2c32587c7270e522c3a56ac5b9057121fe43f94c915aa0dbc55f54c986da0dd4560500985aa1dda431c863012d3e7e7d38fbf1f722ddc7cf4c79841e40225f6c5a717d930be6188c3d0e5a30ba636d6c318f21cb46364b7997062b0c1c18b7896ef0ccc12582d916ed3d6628c86651eb14c963a09324a98f574c092524b82020d3c919464b8c9a192c3a6924aa3c3531c8f0919b0da64672a63d19f234a1b7c8d35367a6ce5324a6390a2a6cf40848268209201d3f5e7eb936722cd5ee6bdc82bf059240b2bdcd037058644e2bdbc1c72511598e013889f2cc55ed635c9424a9031044256809d290118462598610af6704c405657b1805a172421384d507e25ebe04986248eef00bcad1877723a15eb6080834724655e260e19788af57089481a57a9807e073cb4b416b82d65ab2bd3c33f056d5e962e982172aed4f2e356809f27961ea2bd1c87125be4db427b87a886470c8c3a6830496e319fc33b8b70af43169c2ff979f8e761e02425c78d01f20e2c42553db8f0a4f6abcec6ad0892554cab95431a8620eeabcdc36f07715e669d585c2af2f018c0bf53d184e20dbc1dd5351899e146216dd35102ce214441f82da89eb214427a880925be13b49e85795819e0382971d2e30f8922661bf889926b55e4e96696b891371a342e143f391360fcabc8c7bd0d955e3e2ff8162af1b177c205416b85de05aabc5c5b10c995e2611280ccaf0f30442568c20af0b00540068074a297452c7c79051058a40b28a5d14b1f9a0b0c7f3514b859a0b048a55783802a003403846838daa1a0a001c827105e05b400181eeaf0303c49e9855f02695dfe07d8134a69f0dfc216826f269d0f061e0832a972b09fc1418b94aefb005c00e80aa990b3214b56577ba59a584abbcc4bd012a56bca9bd53701914abe957930eaeef1c1c1199262aeeb238497e945caee71c3415957718af61134b0c576f8b8e17d421486df0c455db62e587ab07de218440f576b839e01c2bb4c08704015d9e2589390aecb014c039968f801a02aaaa8d5512d1d5d8e1d0810726071e4c2c49302aec301a425c8004aaaf041c3c9930527520d6aa83d5072aae03bc09a575fa296414415d9166aebb162c07d931eaeb75d6c97095eaaeb714942cb575990e24b7c2445403a5be21c435694030f515d5e24b849b0836029aba5c73b22ca1cd2ba3c04102c15d060cf9576aa7354e4ba08e6d00763a42ba0c033006e3e4ab7bd01f207a064c7ff4f8d9f1a0b148215551adee55441088efeadef085c1098ec8ad1f4134bac9550a87f181ca1f568787a61dcc197567d87620c6c8ee55fd8cd607eaaf4c70b2d6e1ceaad7c567097a1652a8bc4cb099e1ceaa43c37d290d4f4e3aa87c48913122c24484f727a521ee3d7932109191f96258861111125bdc43d47b1824a048c27c84fb0a7e150424693210f6102461f1881f10c21f9404883eea9eb003c006833f043e07fc2dc82b6a8fb109c1f7546d86921b32a10c2210afd507615882b3002e16cc0c15413a8424b227b8cf7118221314619540786da0ee29ffc28526aa52729fbc66302b9184643880af0c214f76406951710ee13ac245487b8b2a165c29b887aa72315a42ca52f9a722222497c53bb8032007c05351f180b653028f3c7310a5a47c2638c3df065531962ae93ba916b147445a4c4f8ea2504a60bc4712bf92fe6336968e97ef03aca7a42a782860a9a5c3cc1708ed127e2258b87093e2fdc5fc8aab098e313c54e968723bd313e2718717156215a4b3e8594981315a4b3e94ea97f3519c1c58bef0ad2159444492f923ce2a6a5fbc49f08962fdc53c968727e12fdea338bef0ad222249f88a76893f2e1c2258bf914ae112c5fb8a4d093e477a603c70d0e752fde225861917ee29445258a55013a15a49ff974e97ef131c2588bf6893f222450c842d87264f72065c2830c36032c2168099081e13dc9fb849e97f3) (q (ReplayFast.packedGroup 6 0x13b42c8425f890a006c01080a9123212c416785bb0b5a1a5427886c50e921e4c4b08f7908d6250c4d3856704bd11ae258893d25f21f941b5846a927b24fc33b894a8d8b16343ee44858036008405489190b7616d43e586c5127a027449f8943129a12144a5493d896257647bd44f18b5a16ec34a8983131624f44c2809d0cee3de2272c927123624ac272899f026e13c427289191322265c2429689133513c6272858d07625a243ee44e5826e24643e385690962165444484e51322266c3c28f9c89cb2464167890d0ad21f1c27884e493530284356839327ba1ec2242c56709092686977939092df1ab44b74961813a258248dc927123212c44ce8973125e268448d945d11164b344958973125e246c3968bf0934315ec1f2852d25fe24ac38b85690f0a165444592cd0f3619c4b69496f8d4e25ba4cfc91909620b3c4c289190042006c4b480ab2a164eda4cec2cf121926062bb916489cb24ac2728905125e222496f960c92e71e4c2c483e9099a0404a2749658d5a0e3c7b944f18042006c0559346859f13c4167491587ca245c48a892b12361284392859787da46ea278c4f10276247c2c1859711e9258604f89348b2f04dc278c59712222464278892301f20dc4b2144f189e2257e09c88f489e313c448f4947862e0ef2278c92b059e165c27885690f160f94b6a92c111161c5c39292cd12821e844d88671291d165e4b0891912220b3c4a3895f01f6162c29284b10b2e5d6c44592cd30b20cc426689c326ae15a4b80857913652586483895f92be13c24a3c4f1128e257e426891e928f0b3c4888919128e4d0c4c04947896214942cb889510b65f7a4a0c52b2a0921361f2801307ce006c297884d2be10b3e167892692631a9cc1244f192620b3c27887e0926313c409c801b059e246401080a9296a16fc2d687332d8224ac49388f51246246c04e95ed0e4a3e0a278c91112621f342ba8919059e0cc42dd85bf296a1e64bae895b128226a44df84f1128d25062ba85bf066216ec3cc975d0b1a004c0128021003625044d680c72c3525062ba85bf066216ec3cc975d12be24fc4a696151281257e2c680c7122d256e2ba83e507d211da498c931133a0b3c4cf9343134124c648f893112320b3c2919269111221c4ab8888b259a256cba2962e92b7027c4b9495981e25dfa498c91f059e24c49f8888b259a26b42b4933e9263247c48c84a90a4624447c68931059e165c44a885b263a25ccbad96e712f60dc44b28934926324642548523059e257c4ac896106de46e413797e112b624c24b0c95f2eb6258299fd33f135107961b781e4abe301c421e55d7abae52f4af9555d87465e02a5ac5292be13e362bd83e507d252d2426c3e507ce14bc42642cf859e24443e58f8ca80702ac09a4f9da80625aa43ec51d10f93e3648c892f066216ec2df892b0f323e34aae891e9f1b12c42b4946711ea5dd4bae857912353e2e7ce8f8b057e0b0c7c6562f813e25e2afbc4a32ee95576167813b12210b3e167955d11ea246407c83710fa2590c49142cf859e247aaaec2cf107b04e448f42cf859e246447a892b0ad220f4272d55d09ca165241ec0f906e222240578123014223f2167c9191256162c167890501e26134b178533123624542549774859f15a4167891b107a610c445548f87ca0fa4b0995f7122d20f6aae945d09cb2454257948f12450b3e1f2852d2bf615e438b84e501b24bdc167883d11c5256ec2c895a92cb2594c2cc3a30042006c0789490b0af0a7c1b6913a85bf0db416f58558f264c7e2c2857502024c7ac28c74d30a158be296874d2c5d5a263a493050f8e542aa48c0ab2efd2326a48872511924b34b4458538f0a2352821c58b020e4c7a7cecf8b1f3a0af41609042b0a31614298962eae8f0734ba3584f871e5112c26c74d0b1603c4b174c298aae154428c4c039d163acc1068ef297732ee41b78c0297370d8c1aa46ab98521aac5cd4c0586e23012c25c225028961262878509022e043c95c56798d1e59e2980d2b9260100ee2e484270075611e2f58c06a3e71c34bb9926b2d3600948f9584582625af2bbac5692eea5062c21d2cd2831610607d8830ad1f002cb47583f9d8e3a2c1028eb2b07b27940348a1cb0774bf49c85839a9d613b49cd5837a67e28a2a74d4e90d09529ea5381fd0b720ad2c1ad607056952360eb948d03c160ce1389824b063110c21f83f9047948e691c923f00e160be0c49104b05b1d441558304a74f09fc9d3582b8276280aaf5c4b32bd560a62969270abd70dfc2445325abd623ac44e831b264912263538489013a1ec2c13c26f13f9609699a87acb0475434a5d54798bd251e2a1fc1f3287d60863a68518a3df47bc1af507b9ffe0b0483d581fb03e440c84281872075607ec0f9023031e4012c0fc189033641d2c0ec83f23c9606e2d98757056e0c12c0cc74f056551f6018947cb02f006c01280f52c5d6056843819f20e5604e01f80e0b023011c20347238aee1c8aaa6c4632a994bd61b692f482670ce415940938b96108c36c83ef0126187a042c133010a603ebab80acb01b1264367580b8be6188c45083b3049e1eaaac3c1990bea109c01885d12eda1eac33d958682d3080c931403b807605a2c04c2032425601e02785f5033205bac02c2030082498ac01c20320694c5e02a807090cf06ec98b47f990ce) (ReplayFast.packedGroup 6 0x7c42cf859903e204c41e481ed06620eac34197b30b0e1f0441b85608b331f0c0f8859907920a640e382970af608d4ab3859e906f0f2409881ed06620eac34187bd01091f0e1e485990532071c91b829683e30f2409881ed06620e9414c81d11be225820f6c59907920a640e98185052e080c6f881f10f86344468e81ed19291f0e0f886a10b3f16641e48299038e0a5c11a85db0d065ecc09880850b3e161c95d85a38aea04f22cfc6830b320f2414c81c7052e08d404285db2f66161c098857b0d1620c424b83e70832017c053801f26324c1c1d541f18f860f2409883a505a20eac2cc8deb0532074c0c28297040637c43de90d31c6e424c78080811be6207cad1859f0b46560464b81f08f870f2414b85990532071c11a81312f66161c0e88683027a04042ba87c31afe15841a591488f87197441b46838b3237ac6f897b30b0e04c42aa844d08aa124424980a7009a016c1e4829903a2074c0c282970d060cc41d283ab0eaa14642ce813c83db196c12781ed25425652341c2030d061f0c7398ded2b3237ea739ce731d463ad412795949ce739cc06090cc9ce702045d580c1211937ce40a929f2b0216840f84683903e1a0c3e1d19f1c6e03047804683a53e1a0c6f68dfb0cb607b2341c81502a64a7cac085a10bae1a0c0f881ed01023a8a341d0d5219622c485d82c71f5907b612781ec8b3337ac1e48299038e07440e98185052e080c6f897b3026208742cc87c317f2124c1a4868322c6375615d91468d07174c6f997a50d06204c23183b31ba937ce7518da51e023ba476d85f720111a0e2e997a51026206c1d985f11baa1a0c8a44dd5a33e42348af8e31228a17dc16a95a28f87021cbab946d1baa353c15d8d608b3304c404397b30a925d5c2a38131010e029c02d805f07925ecc2c385f916ca1f0c28c8599027937ae1e48299038e074c632cddd18ca41226eac58709260d34ac74dd382620f2409e4c6581823a325d5c65b049e2eaa627c74d0e920eb25d5d595254207ba1a6c34f06992de6179941c938758b476649bfb07e26fc80f8207201926fe108820b214126f619282b29373041ca2c49b781362eaa4d9c72526f9255e09c8956936304e405349ad826e255a1f8c42707e113d61bf84f4935321fc5bc49a78742555a4d2c0312ed925ae139896a820700f4081415f843e057a4cfc08730892676108974090fb159c43e496189a225824afc02112bd0a9e10782a6906b088441a413385c204ca4cdc4532f69255e1f48956928703cc4a14999abde00224cbc55518c90d5e1118356932b02349f149938aee479a4c8d5db0011263e13782671405262e0b185b102b92616360973c930715dc9ba497baf964ab24bcc6692d9d25be00593fc92d7027cb284969a99a4d723f9c09f0fe52596085966692c3142cb13495f803e515a153c659054d255ea0a8008929b15b4a0c494b86365caa4a1c06d2c451ea63d49321091507cea56818300c207ca49fc0f90ad25c7a49ec2852e0a0ef429d975510b124d63ca8c4e8bb33e9c1058e70875f15ec2bc840c82071764081815286830e9c09b83ae81ab0d0406a926a8dd715dc37541a7a07e0854745418f831e24d48fe81a9034e37ca49ac18f1bd641cc0d59086831f063c49a81910326389a49ac18f1c0e0664882418f831e065c0ca8e108337066c49a96f7031e065c812419b927a60540cd81a320ed24f67ff8ffd0352401a49ac187031a60ba493c5a92ff5246ea8c8a9f097e29fa48cd1551fee0af48c049159c56374c15e8e1c920b12f425c8a70909b39d474182bf1ce50b3e2e9958084bf3a7c76a825b1cb5041608286cc82cf108420f401386fa4f6a004c01304be059c09d8009123d004e4ce825f023a059c3ac89190b7e00842d6801b059e004c4cc8995263e52d43c9873313261c94054809d0fb23df442684ad131d004e167899d04be059c00989b7018e26944b989b9107b0dfc9454013859e097c0b380c7133a4c7c3c981670eb252d4009825f02ce24ac49788f90fcb09e4bf3401386ca0404009802501c2555448b42cf82ce160c12fc95f123e23d409b88f5059e24340b387590b1a097c3ed45b58d5a0df43d7425f8f26410c2bc89730b7e059c3ac85ad0e66163448c83e507ce097c2828517260a1f8437a843b1229097e1d081070042006ca01416782ce1f9447a416784be059c488425f8276097a0b3c1670b6a24ba0b3c92b0f0a0dfc12f892702ce61440718919013a049440888f10f5a1f444b7416782ce2412244c4b3091116d612f87c9124d059e1bb80e91232059c2da897b12f2583447792a9013a04922dac2cf12d2615412f4167803616d40c180210fca02c41bb83b1124e097c2988585123216ec0508167074a080479b8f41049e3dcc3678749302d059e48c80a106ee0ec412f9855003616d40c180210fca02c412f89190b761b3c1d689651ee63cdc6ea8245049e059c98f89bd1e9a3d044ab828b2439097e12f891e8fcb097c41e44f1812a3c4a272c92f0f8e248a242d7592e9d11ae251856709da13dc2c8940926d9097e48d89271232139412f84b10b7616fc2da85ad08d6252c3e389c3135225d2235c46b090a1f1c4a644858f8e25ec3e984b113360dec97c446b896211ac97c89a906fe1f4c4b5446b8f0a12c449f84490d5a24d2224c5670892554cbd187a91112))) (q (ReplayFast.packedGroup 6 0x2dd46398d271b0e04cc38f86731c8a187a5bac5f50be6342c69581b70df20a4a339c6730cae19d469586f916e9391663985d7027e132c2d289af8e5a26ba30fc759100a346c62c87751ba6349463985d7102622847018185031a06946858c8700ae569c69586d30c3e108469184231a42010c03a4e03af4a329a586c77518b20614149413398e634744028d1b18b21dd42ab84cf0a121f843ed86f90f8a04cc5864d879b0e349a6e9c77b2e0d361e5098d03842e329a4d2c42713491dd662c880507b6346a39cc4cf099617743ba873898e734b44028d1b0ee6132c39b4c59900a346c2658c591a5a1dcc39b4c599a2a31641088ca698b3345450984cb18b22dce396872716e531664028d1b099e13443bd8d25033e278c627c325056a2c361618d18899b133c26685db28bd2bb601a8ca68de71bcc4cfc65d0d91201616388051a39231626784d106720ada402c11319b11fbe37c87bd0fb11f0e27e96728e7f15dc23d46b38bee566c351d71d0d65186610182090fde39ba2d1d1151d92083c851459fae12577410390c48a835c2488343cf879e084410a8207202d0f3e1de8e97040a3afa1dec20904263a121a5c211042a340a0f6d2932e1e4bfa064c2c9293d0216bd983c90262168c042841301921864ba186f9079e1ef414b87d92fb60eac48194b92d790326bd980850826168c0f681312c96161c1e4813d2c92167421d8f7300a65dacb4b81c50df21ef409582970756240c1b2899f27f6597c26592ba810b0214064433d8aaa2312091c4651b0d02162d197b307920cf409187db0fc21edc3de844d010a5012091d7b3089a168c1e481230fb21bfc23d41238f7a0214091433daf6611342d181ed079204c46278dd30b3a1f243e883ab075a0a5c14c91db064a11dcaea8780854f178ca8b40c98b460f2409880c9075a0e94080813d02475ecc3db8e750f7a04c424b85550b3d03263e18dd306960e7c1e487d901921f0c6e9834b0b3a168c098964b07925ecc37f81230e2e1cdc265969d02260a9c19e89cf2f82296a19ec6f9073e168c098801b2c960f24bd9826306d60cf418d83bd10a2215496f889d277a4f5c91689e0867b04042c3826306d615043c18e750ac2573c739845506ba239c466851905161cfc4a586a309de149c99b89d0854f2994080839f0036592c2c3826306d60a9c11a814b010e0d3c4738e750a321cfc5578aad266a4e6a153d24b2a662842091cdd30df21bfc06487c306961674080839f0b4607b4098964b2f66161c1e4826306d6048c203840909965a742d78113054e3f5c1a687832a6608d45018a112ba62852153c4cb0262592c00d97b30b0e115424888e71ce614641768b64824724d400d88372c96161c97f85ef01c2048c2aa845508a61244053801900b647d2091c1012c96125cbab8c591ce903263e18dd3069616742d181312c960f24bd9929315da1be4064855b0f2a0cf4bab95250b324bfca5c40c99ba65ecc1e481312c9620dc2d187c30b3a0d2c57686f90dfe1b44949814727be04041cf8331003607b42c3826306d6026473a8ffd279a125c2aa845511ce146439f87570ea254942e192ff0b8a03844818291289206141538c2f0776214442b80af25be201406485810a82048c58640c99c0603246394e038e522aba153cf231d5a0a9c8e491cd213a394c70190ea854f0a9c72290df212e02041078baa9d5b3ab478b8f1d1b5e3b0c701c42930150a9e1538e0301824392791d1bf21da3c8c15391ce95db0e7c3ec434b8262592c9ef859d02020e7c00d81ed07925ecc131836b01321f44627829705320d94192920b0f021c5c1a580e30a2a0bd4473808701120d7424b87830d423ffc8038aed0f5a29a2576c8ed11de22fc954812515da4e645784fff9ffe401e4ef94c715613ffe1dd982510a2214c05792cd024a1e7458b867716050d2e1e48299052e04041cf85a32f66161c1a58e751ffe1464a8b8e838b4e16a4363434b86ca04c400d97b3069e0d2c6148307083206bc74192169fff5ecc0988e751ffa39cc1834fe788c636223e1c13107920eac3e187b70262592cbd985870792132c09e969d021a167c7eb47c382620f241d587bd0b4620dcb2597b30f8603842cc811b0aba5d5a3e1c13107920eac3db87bd0b465ecc08787c31fcd3ff602e96dd025602247f3ce75092d168e09883c90b45311e26184c7188d3f5e26596849f3b04c409e401b803600840534f83992e0ce47c54f7d8a3e4cba4cfc3c9052e04c411a96fd133d3dcea1292cf08aa5af24cfc3c905320a5c0f68235133e07727a6c57b2835311625f84c718893d0608b85609e6f17d4bd84ed586362a9a741c5e3046939d62c3850709221582739c5872d16155424b4c59867a166262bc087014d29be1de92770f59032653780c918b25b0c62b40c98972032404a8a0a9be715ec23d41ed8e0207b26f5d14b192e0b841944c979fae44dc7c782c91fcd2d96bdc975e83e324d41d641ed87920a5c0f6836503e120de00b801d014d167e2cf8455014d07c61e481312f660eac3e188370a0e07c241bc1312f660f240f687c30756161c0878117106d1f0e09883c907565ecc2aa84550f86029a41bc7b70ac11f0e09e859f80b6017c2ce859e8f831b1c5b291d48d0715642a3811a8b3f161c3dd85188b33005400f802124f107c63de849683db) (q (ReplayFast.packedGroup 6 0x2e4b354d1d8b4e4f0268dc10106b5268626389a08ddb131c3764b358f1e1c243e24b338c0e56da41cc5b310712cbe21686a911721ba23f3c3550fce0d6a596c0452d6a16ac3424811902223c4964431386264cb255ad15b208a2ad416482c723261fac7f04ab5a2b6411415d914287030e0458e8b1f070a2cb21c0cab507120e045994ab5965e0e3c59a4775956a1dd458e4d198aee14b497f4d15813e4e8a0acc5cf02b1342e44495ae9a071e4c1af4bc5879e409c856820b1da52f0e1dd885110b22b9e96f92fd30712b6e137837d2d852b5e5e28adb06da2b9a4d4c30f30ad21fe0fe944903f6042c2b0438d90fe26a456b8381071a2b8256bcbc315ad2e865d08d032022083c7474d03842e083475b4ba19e12415c10590d8862b2e8491d831499d7300c1078217201933660fd896503f90c5618a8a3e994f580409a4c87990e329c87d82bb2051329e16482bf2039321e885901f058643ba404c0f906e220241dc43b586320ed2639d5f326164c3a4dcc3a11371229e36988a698d7021c0554ba193d648ec4fb4ac597420df41bf8ac497432e841bd8afa98b31be43e24c4f8b9a06948e84c4d841633ea624c0810316082c5d54c43827e125a5e7c5df244614643248b878a5a102a5bac52d0a312dce2f081c70c992dbe8718f130416417a5b6d60f296214745504b6b992e5ad45b24653a4ca194a406c80d1bd92d460ba8308961b5494b584aed8bbe177497f4ab3858e40ba4f1d64d0f4107ce30381f2901b203484749b5939a0dbc4e449af8e4e1cb45e748bd80ba53e2441c04502c1213e2f394ec905f2e1c34d480d834a4002402c4d111791fd6a1f8308835b57949cd4123835a048c6c64775965a0e445594721866248ba339c2151af5187e6738d9309aa3622266c5550996151c23d940c87b707640cd89e2848f19749d741ad88c23f9a0d4c3c3048d04ce32d81330db617cc417884f0d6105be26784cb0bba56c2099c23f2b3d00f601e8ceb0c3e5d1c01e8ceb0c3e01040b78d150aaa133c26584d10a8e34942668d21194e172469681a90266072466c870709aa349c23e846516a2064c1628d0b1a320b8c15a41a9835a00f467585c91a5a349468d875b02de34540d484fd0a121e0465384cd1a4215542a385e71a4e11f410a846516aa055c5b741ad807a33ac0d6861f0b9234b468d80410d0a06cc1ed82bf1a31172626784cb0af9136602081c900e11336265803d19d650340d685550a8e11ec115921287b7133c26885090a160adcb7f82b4835b05bc68a803d19d6329c34183db017e321a0cac1cb02c105be01e8ceb02de089468e416f807a33ac0ca8145099a321c01e8ceb032a52f466c802d030a06bc0e181c71a16346c692804f0bea06b4690842700d61fd41d9816f05a20b549528d18835b00f49098cea832b133401e8ceb1a5a06540d68185035e070c0e38d0b1a3634942e4875b09b234942fa8c87009e3484018842729bd06b601e971919d5065601e8ceb0ab2151c0ca8d1b035a34942f09789023506b666c803d19d6065468d81c324c2348426a84cd190e141c27e860d084e110465384cb16da15542a3809508ee310a0cac4cd190e3364016803d19d6132c0ca8185035e071c6858d25009e17d42e4875b2f623484947842129bd06562668c87007a33ac26592611a4213544f98195035a342ca268d24899b00f46759035007a33ac1ed85590a8e089408d43db80824c5201ec4cb09a2187c01e981319b100f601c86731a4a173430f88051a3600f40e783db00f210843908d0b031a17d4266881b110e475c31147218c3e201468d81cf00f219cc28384fd2b661c7e021843a807b0b34696803d029e0a9c118471d80865cba33ac5cd031a17d43114673900a346c3398cd90e720b3469646738266187a32ac42100f1187e6438d230182329a266c03d0406201468d91d10bae173469687391a4904fe2fc84cc807b1dd462c8297007a316437f87d11a4e340c33a413389961344c09403d8eea31cc62c88051a36374c6928b750266187c693803d1a461b7c09f86550fb61d64339818d034a342c643805700865daa339c5d70ce519566938c590df234ac32b86df100a346c3ba8b7518e6175c2ab85090f4a1f1432a8e031026206c44b88870d5e12a4311467598e6132c5b98a128cab201468d8185031a06946858c8705d256d209fc61f1a4e201468d8c590eea374c6928d230dbe2dd463985d70fc21d645868672807b187c4028d1b18b21dd46e98d2516ea31cc2eb813f1a4200f432a4673ab9a380a32acd2107c6349c69285550996141c2a384fd1a4610ec23a842308be31245b583ef188619d4432871c8c3f201468d8c590eea374c6928aed0dfe1f843ee869b0eb22c3422d861f1a42201468d8c590eea2dd463985d70caa219445286250842109c4068c868cab51f41f78c870842203230fcc590dfe31cc2ab85090bca1a5c32e87c5058634744628d188267201468d8c590eea374c6928b7518e6175c09f84cb02661bfc3f08759161a187c339871f0bca1a5c69186550cba220c36c8d2a8e3f201468d8c590eea374c09986ff161a1f8463984cb0e3e1c843968b5a8e4331cc4028d1b099e1344627471f9a42349428384fd16c2073c6438441084e3132339c4cb0e3e1c84635461f935e26d2099c8051a3631643ba8dd31a4a) (ReplayFast.packedGroup 6 0x27de1d889f6862b0ec418a4c7998f20ef610a83bc8b3300342cc4dd387ba374a1f8c5cb07e1313e0cc976e933b1e4c9504997805e313a123c6f1048d257e2e6899c8d7700544af46b78a9e265a004c6bb0d6e1afc00485c2812300ac04855238b665e82a90c19930154d761b297ac97734d745dc44db8bd6136aa85c5e32fed53e603397c4914f17cc45354f58eae1acaa76c17506014f3e558933914a94db652b837113c1302e29389d097834db45e0836f18151ace2898751279d120e241825b0d65537e0858451263153761b78a2aa99b27349a28a18a98f041c3c993472c023db2567d737159e027c58253358fd257ca576c09f266919265768648a66b1ab41be826f276e4cd4c12885109ee14f4b68448b8d5a122a337c6b903ee19baa5ac5870eae5ccaa58d50d046146e63aa80f107465c5c8dc549f90624e1aa4cc3f508f105ce0798173060d2b361be8acca91f0df4b29493d86ee24f2a3fc4bd2ab551b6296873129312b7e56f837906ea2b4a905c78914792dc69058b71142548e6265923892630a14498545faefa47aa674c1070b1633a2964c37d259151762588d14a8b3260c5425457a5d256ba674c74d19d1513e303944d8996264c2bb941ba42e5e629d5c74b2622485c9d5540989465024a6e416b8e9a14b4265816b06094db61be936c8feb1d3429683252f79090e3a6852d09960c9412187f488d71ab4235947ea833132cb8692ba82d70c2c192816aa81350242ca54158932002291dc6772475504e3459548a80b4ae434b54038ae658629fec37d06fe2b3a9fdc37d06e62b029f1c33b067e0c129eec74b0e8e59e29abd37d06112f1e2168a2a957f0df455f4b81a6ae2f1c1b78b80a6af0dd49ab53db8ab204d29e0c3752fc54ede1be97e2a66b4cd42da53a58e2e59d29d1c37d14314d761be935ca73b4cbc50b92c984de2f0a674d22f268d2afe1d8837919d22afa925d2c924ee492a9bec51926f3181cbcb5375a5be4f629b6c37317114d761b98b84a6af0db45c5533f94a24cde8e48a26a65f0df41bc8a16a65b03cc473889f2dd9219e2ed886695bf2b7c1be8abea6431aa41be878530654c7e354837d30654c76975837514594c563968c74a6171a4cac852f984de09fc59452f38ae64daa977c7550f260e7c62c52e1a3d60ad28a7c7550746453a956d3050742145c9e252a18742041c1af40938be6024a94fc30f14814a761878a3aa51b16cc946513986d65bba16cd13921020b648ad4bfd8c0e058a1dad34907692fd604f956e97d32fa45fe8be917d62fa42558bf4895312a4539528d8b721b22934c6030c0a14643be8308a49709c41ba83baa47712ec37449e384e219dc4f152378f1a6092245c09f091548be58785188cdf114c3374b2f84e62cba916d1e7092d482e5b8867b18dd47f62db85bd0d9147d61ef8ee8a3cf156c2ae8358a3af5f548fb939ca3ab1b6488947a98d4e1ea28e7c4c72e9947261b797e2a37f152c2ad8476a3774b849c851b98c7658cc97993d298bf12c462f489b8d0e226a8b2d28d17652dee1bc8b7a91ff216c47f51498bc217ac3c051478cd2180c367513bb076238289bc4c7282543b63a487c496f70df45bd50e589de13b4c0e8850a1c70a149aa50df8d5209c444c50d98d5a1ea286ad1a32096085c77e50c7846e08b4b8696aea17326541a642ff85fa0bfca1f50af872602849d141edaa1a07b494e9272a14715cc4184b0f80be141c2b08e75161d425e9d28560a0f7066c0c780410e0d38a61078e28a0ef27ac18789e69f4341ec7d0503f9fb240e4160913a99d73eec88582c521dd27de4a5831913ed300e67590c51806082c81f5051a0a244641088f02819341dc7448213019141de15d82bf2a5133ce16690fa99ab335467982c51a0d3a26744901d042a40ca82bd5232a41410e4df8c8705760afc69a50359e420b14772502b840e083c87c82c522693c767228f1ca04f1404281860aa04b0f9c1f484970011404687e8ee9042a458a804c6690d9d3df624b8b13a752512424c4ae38ad63df2565c3931549234657188d115960e245895007a2323c0c10390d48327401c0c981911b55401e6cd81ab1d513ffe6cf8e9f03323b427fed0fd1f7a0af48784d399a72347c1038cb48b47168c7fe8fff040e3bfa7ffd0d11ffb08541048eb49fcf17043a88027055a1c52698c5b30eae58f2692cd311a493f86877902b042644fa571c8d115c53496692901e978b0f3c5e24fa9840e3ee47e482bf1f753dce10a909e9e473c8c7d590c7058a42c2791cf231f6e0af485c4f2385960afc7d44f1d9f6a3ab67d382151cdd3a168578ec3042a43aa722ce45040e083c7e34e459ce208247404d6d8596447a41dc1fb03f216a441d459f9a5653d494a45418b3e15026add82325fd205e32e86ef102d2f165e28c799ab6085c63c4d5b9d0e08347574d31abc634c269ace9b040e406a698d00d041240fa682cd05194634c41098d5b057635b2698cd35057634c2682d5c91c8a341410a8cf09c8b0aec10b8d5a9c07181ca57819a9b1b36347018fbb058243ba701c2c705763ee26c6d01f2ada3e226c3c2bf19e534ce10a8d329a47201469141a7834e407a696c215207d34ae2d485ab26f207fa559cd2b15663f3a695c2bb057a3e42693c2b3056216e400e81fe9a4b57848504d2381aa1582690c263018a)))) (q (q (ReplayFast.packedGroup 6 0x3de18d93ce814302843e6858d142603dc71486f12661396e0608e5aa6632ac44ef8279018e0dfc54283bb0eba2144548809d27f903de3068ab113be09e407b4e2994261c0c3508ab113be09e444c40a1827202825e3ca6914ce4cc452f40a1978e028437f87d50fa202b4979858d187730ec4e74df99b4638a46fc53fd86fe58d2050c6f90f9a1f543e88bc7014114fe2b696da8143299453481390b1a1d045338a1b139e1e148eb93c7187614fc27c875d014229729dbc42d10a24eda5e3c2630f9a1f4409c8bc727fa27725e3d75d178e5d7e516934515612f1e1bf83bb2d862f1c42853fd955e4ff41dd8851085a28a2baec9e113922b6c4ef4db99c4a368c05b8db898cf31442568c66a6f314549bc501981663a4a74cce99041a082c78f4ec1a1d23b0410b90189d33419c1078e98a32b46547bd80c11cd1465605d80b31e2939668ca8ebb017639628cac0b301823d0a128c25123290bc62d3975c85df0bbc17844a189423062baec5b10d395d3e8278f2904aa403a607cf3f04163ca225ad74f1b49128625084b50946303a1f8c03107e15d6e163915eaeb35e5428c575581a60ac28cad19b1c62109c8ca471f80f25a5c299871eae9f37ec1058ddcae8b5d3cba29754ad8f01043425415840e3bea1f4c57b2d8d0f9e1f383e928295d3eba78e60aeab3d2c05b9110ae9f3b2405e8efaa9130054a44574d801e0ac2ba2c0c3016a3d929b9c57b26e55d0667d8d37042232ca77cce771df213547814b419682382476480c122215cf673b82bd1db5128660884a11841313601e8c4d19655cde8258efd0416433ab9ac4bd1671571608d80fb0279192e32595c4a0431c24a92419d833a408470481a522255b3e1c48c368c9717fc55d80630c9507f610181fc972b5b3c5ca573384b6195c34040e58a2e0392b95c4272fe651f2a73d18d01823bda931c2cf29ce313a8fdc05523f5360e06692630b52360ab8fc52d0a664a3a3f1c54b0fc5507e2a6941e8c9701843255673a11a4334127919e905b5c1441651f385924682622c4c5188940de2bd811b0d76156446641a38bda0124342828b252906260d1903722c206248255197801659ca128d1f3232e10a4717424d84a20932b8ec0812ca547ce21184251c65095e25c84bd169909461288f3504963cfa128c25704a241ba7e6cfcd205a0af47c74fcd85760b1c7e650c9829a47ca126cf63211609348645037a06e068a840c94b13ee299281bc197031a40da310c5f50b9a1884a739576901b420440657159ed2398410b8f28ae13085c77b5081a10206340cc8ddca11f26dc5685081a09638cc0c5908e96eb132c5ba41a3a11e40040d19080adef467482482171df52e8e5d184b117494fe633493f8ada32dc453e41ed8a5207b2abcc4652ca52e56abc8ec896835bdcb684b27964e09b45ca4b27964e2d020fdc20303f55c162c597e8ae03478c09a56ff8c021b3ab7bc0c5017e3beab76c5f90bc2193ab6ed58f0cd22fe4c0642b986a61c4c15c56d38e160d3cb06556f91ce0c1a340c5f72add06ae05481ab0d015b466d280c300095b3eb678da5016a36eab67c0b9017e3982241c657090506ae02d80a8833b06746ee81ab209506760cf819d1c655b062f985f7211d22b62e988ad059d5aee21084088d4717dc3519594837f082c0df56b58842188ab58c1bf2d175344abb568988525482a4ac57b106106fe01a81be83830704bc740038cb208e4a4a800282db08e40b6568580ba31aaaa3d5472a210bc61788518988f12f462356738b4e05faacec6d32b39599e10c80871199594e01b886307dd5946101857eac7b080c34d562f85ae4dfab0ec13901592e3618d89dc95d72e345754adf863629d255fd61d13a11a9655f86a515bd58b6396926eac4f17d43bb4b5d96ba30cc1418b3eac4719acbb4561dae2a29d2b0dca5900d227aab0cc9d100d22712686c09b30792bbe6868aef013e2b0a92cca53018e292261dca5b018e2992602ca1f018e28a25f0c66317f249441004b17a4b21582181c72506052bc62b796b895cb2b945f08c0518752b965788b1706e62b925f0c37f07162f823ffcbf90ffd583e53f89d9018e2a82914c5ab245158363358798abe3297c3928a64abdf3ba481b820b217557b61018296abcb1bfc94d94c49a5b5c34a024277842234b20a8c15104ee3c9a0d0c1a126f94a161019284abc716acbf8487b871e5042050c393014221eaaf0d5e1155219fc54055e18cf219ec54255dd8e5a52845564e979d2e0b0c7724dd59baa4132aedd5db0cf219ec60f55db987219fc60d55d9a09e3c0410590d2a50b5544a62970d2509574eb5d981b02fd5736ae686a90d4e2e3aae6d7351845552690b9548a89f132ca2755c98ea20aac9b146b38d6653f2ad9c6ad094e027cb0e487b8d5a21eaad8c67714b5569e87e8211206d2d463ab8b50994f162c653559f8c9e1c0aaccd6330c7600243e2559182ae08daabcce0901663d2aab8c65b009e17dc127956f82da5c74358556da88208daaabc3eb087d554e8e489fca91f184452544eba6862732246c85110a6215443892cd113a55e424684eb09ee0a3aa43ca3307da28d2593c26f164d49dea439277291d51960968518a6a75184a3298308ec34d4c3b05549a9460d6aa79c06913f524fe1b8893e8893128c224477783161dda950d02529e5) (q (ReplayFast.packedGroup 6 0x23fc42ac36510aa280a47fc3d901ee29a43c38857a2d638840608eea90ab09f414b8e0722060304763480f899634b23c3ca450ec30e2c4e74653985e1cdc715918101823bd2246c48d077d13e633c827b2e4a13e4407446d88da4e6a27cc53b2619119e0598eee88bb1614226936b105e197460592b881ef04e407b43778e5a2b8c53c41ad90da4b3423340f781ee15d43b080a1035a13e40898377050a11744e68b8d13ba0efc393885310aa4b3444e894d0ebe194c4eb445d850a1174393831b25020efc428885310aa4b3444e879d0ebe19c4369936b291d1176529965514510dde1d887d906ca0f941bb89c7171a215c4ee4377850a1174393831b25160efc3c3837710a228244ff96e30c2111765088a8f0966117242bc7270f0f5bc49a496de88bb1174b78967d1eda1a843d186b38c2222e227cc761014206b407b858d02260a1427c83650d6627344e98b8d2c891ace92c837125160eec541977b10a513e634d84f90d66271a27cc4f909e2238c47f8a828d672844be08a0689f35d4c49c41ad81ee06b42ba876101421f2456689e1050a13e452b936d01f20eecb21960510ae2a4c04c88bf26d61d7490486710d4229e426286e889f31f243b080a106ca0f9450a8a930d66117604e84b310a2214c22e80af0f0e4b3427c8b0b28a12b365438285159a0d9452b936d29b52b36543869b09e2285249cc4f12dbe5c4c53e46b390065b9a22ec09d10a2214c4388787259a1accb4f40f7827202840d680f715561f245078365022624e452889db08ba2a9a49bcde11b9e0b0470c40f7814203dc51e830f07621d841018369035a15d4b208853259a24dc56687d90656167408989390f3a19c423c847b24261144601833b067e3e2c39b94ab248e2cd249bcaab0f9224dc0898938926f214c9669669150103de1d8876104060da40d680a1027224dc1f28acd0fb23b547b686a113b62a9c54680f72c812b363e48aaa87cb04042ba8585089a4dac23b882f07ca16f470549398e2e4c3c636493781421d84101869b07622a0433f829704f245fa0d6c13903591ace29b946e835b1acc3b083b101421e943ec8937035a24e255ec6a709661e8a0d6c10106ca06b41bf9321139128de33b8af0835b0a143c283bb304a214442986a7015e4b7c9668a3713aa1e140d6853b28de282251bc2850776214c9668785304a1a8451b89c70b0a5d4cb6f88bb0e2e24d447989d711ea274ca2684190e7928de14283bb10a24b7c9cd84fb10a64b340578785304a1a8409281ad013214ec3ae946f288e5ae249cc3650ec2028449c8a3713b65c8c44c83bb0d42214442980af25be4b349cd81ad09f614ec09296b901321d74af08a0e927324e451bc37f159924e64ed893910a25b9c5074939815e4b7c9cd84fb024a027454649378d6602843b0920b146e0a143c48365020215d42c2811316ce0dfc49c8937157a382c34d84f115b12d9e3c487850b0a0eecc12885110a61a8496f92cd204a4e6c27d8b670a7615bc4078ad9126e382a5b3d46f255e1e7c3968b66946f1e241428a3706fe272a51bc7890f0a60943538a36961714eca3746b382721aca572c5b10b661e62359c6b315c924c633b8b0b07751ace3b080a10aea044c359893106e647e414283bb10a64b34b09894d13a6275c9b593a5261d24c64e6878506fe0a141dd885110a602bc96f92cd035a14ec3cf92af0e5a2932359c7850d660dcc8fc893113a947e691397e49617214c9668af095cb04e43b080a10226489c1d887a515ca1e141dd885110a64b7c966939b09f62c2c957853b101e276a585ca512fca253458551d784060da2705c44d26d611dc9148bed105e1794a0d865d1817141c39e47618ec22ab43e48ab10272277c3b2d3b7145513c625f867b09e11d863b0858d02721d8e54280c713bd1d8660580a11c160d9450981390ec21e4c08085290996428c1b28a130ae6044c932831b155229dc4b487652c811d8618d8aa91536277ca50827b0a421d8427d87629c1704e47058113261e1c5c52a845d13bd382e09c875914aa2a6c4ef95dd08b9302e3ac83b101421f62359c9cd14a257ac52543fb87f61aca5e3c45128052a660618e0681431f4405087d514ca02843e687d514d204e405087d5139e028454c4bbd94360e4c5e34a998faa1f340898a670f0a286c216839323ae23645e3853b255d099645d82652c9902863e687d101422abc5de80a10fa204e40898e0b15321e144ee8a83181615bc9574e2991764d24b734e0b822604e4705930f0e2e49943c2857513ba29d41bf8c0b255e1e7429d85370ce24dac547809d28724eca705c139153131ee88d8ecb0182382a54cc9dd153215b4b168c0b86fe23644718bef10b6294cb73836514212ef605087d10f9a31ec09c8b19276e2ef2147c7850e82591c147411f8ade29f207bc09d0919028609c87cd01420d9499c80f68143028404c81130b3a1f347148c0b13c2285418d87272c8221444298855015e4b3444e93d72562047a605c7410f0a4cc413c91f92fce214c42a92cd113a14fc45d89d713a645c41fa8c0b051d38a65098ab113be09e41bf93fd26b502863e680a11c520d9499c4d95817a030c6ca5339a67227849b6928aa67320f44e6831b267138a605087cd1c525d7c4f04e299c524cc656d89fc9c532b6c13c97e7139102863e680a106ca) (ReplayFast.packedGroup 6 0x55c2e14db1ae22041c07591e30fcf07d43f34d35a8be60d2242c4b10d5a12123d1c7a3061113069a18a668953130425784a889832a342608a6c894734d425d84a29a6b2a042578a7a9a5f104c9dc8533261134b6a5387e699d34a4cab64c6d8d1e577a14dc6d1053518860c68620981b1b64b4443bd842a0ef2605c0a123392fde050915e87cf0f9c5fb46ab87ce53da2b8d67d0d5507b62b881ec977b171cace4b8d81e65c9a337c7970cdd2d9e05087e0961f03c46744b0b8a124eaa4f1c56f13c50c8e00f94de82d70c8c0b54af18e9649a2064c263019107cea5681f28c331e5c8f743bd8c320ef2573c2a72ff92b8e3a5952295b3162ca634acd8142463255ec567281116fe2df8fe68a1b14345874a3783263ffa4acc18520f508fea618d34826708fc09948ff81424442251c4a315191bb613986ec919f28ac89b8ab089eb0dfc27a4875a5be5f5a437d2c9143121ae46c8ae711c11d861b98760870b0e141c48a1689eb214427a80af25be14ec29c95e683cb14ec29c81e490ab3f1c89284d52269203e0a5948508891e8e265852d26f91e762bd949e8f0f56bc90695af097a222c43694228ec709e4a1846a7898612f4606465387462562324c32b0d56300a29fc32b2cfa300a28fc0c714a513ee6d98db1058236da278d34725c112262b783ed0a3e1cb49af445d8ade0a3a1f2c13913b90e46b2a8a1c82a30dcc91b40f784de5962050c0a101ee0f642c683910f9205421c8c0f707b229a40508a5b07ca1d645338391146e236496f87d108ba0d9429f8a4488bb0f6407b80a109e2296a1f2c0a101ee0f642c68151827230ea050c0f70aea0f64050848909f61f245328a630f0e0544294923f0ec601cc9ef8a5900b2100430b92070eaa1d4c52e86ab0656192404e8f5e82a30f6407b84fb0f0e299c3e4857502a21174522415187b203dc27d8a670f92299439380a10f0e1224531806706ca0f945018a5d04fa0544b6f44fb8f461d8c2ba86530a62028491f879d023a1d6407b83d907221a9c03993df09f61ea602c92068f471e7407b83d914ce29a452f856d0e5a49bc46c86a717de2912353c3d901ee194c3ac83910f3a0474244836507ca1a9a3cec0f707b21e1a329c653091303dc1ec87d10f9a2994534878709122ef23c3c139139d13c607b83d914061a6c278411f8ada047a3b1c11324c91ace3b18aac87cb0d941f24151a85a0542329c3d90fb112263e880a10a52044c98791712956499424493e68c2319e433f8afe8a43336c69782c51a911326655820b19dd12263848400888f0dfc9fd440180aa0164912439194c61f44532415189664afa050c0f707b20284531813907b203dc2c683910f9230ec1c887c90226043c09c859d07b2054407b80a10d5610041b283e51eda280c3508a6514ce273c52e86790e4e184446c879c880315d42c28a65148a299c4e7872708ba132c8b8930f24ca0fac200942f14b220c47eb84c527062974223887510dd117652f845d099215b44a68671271a236222eca652be2297c3ce84c90a4215b4a3b439182720f6407b839108ba0d945228a690ca6299a22ec39107b2028407b8a030d36576c501827d09110e4622e836507b204e42ba815101ee29145348a67139e212c5f78391057e2364b3a936a88bb0f64050810f027215d407b845d0d4f1a9c50146538ca6273a353ca6914ce273c52e8abd0d4e1aca27dca690f0e29a4522878d09f51d7e4f086e7818e2a1a355d3ef23b9194e5f78a5b11b228da29fd4751435149e522935914610c0e71391851de2430c81e8c49210d054609c83d901ee0284531859d01ee0f641818a6701ee0f641b28a0304fa04042ba80a10b0a19e40a8880f09130a5c47f415181ee0f641b28a030cf209f40a887c9014230bc329879d0656237c7b688bf0d421e8c9cc86e7098a12cc3068a5d07ca5924606430382a21f241ec80f70b3a043c089830314cd10ae78b8e4d017e44b2181c58d14ca291461d87270f1610ac52c926514be15b44a68521060623843068881275a10fa215ca650e4e131430b852706061d7c52f88cf09964c3c8b8886b2bea0fac851842b08222972181c3030a7d05460a880f701420f645314151827205421d4ce991d810e463c3848885375734355415182a20d943d483d901421f643bd877301ee044c5348787053608ac114885507520ba4192839090ab31ec42a8e3d0dca38fa42ac0bf018a3c1214dca690f0e0a6c19289eb05320a0c63d88ff05d22174143847910a90a6e1d48acd053631ec1128ad915c638f436f8e3e95c703048da8feb059a414a56ccf070dbe3c1214dc6e305350e4642e89ea85371b848d8415181ee0f64501827d0f5202843ec87730aea043c089930f02a21a6c22e8a6907220c9414d951f14ce5ca452f872d20510e461c8848882a31ea41ec80a10fb203dc3b68a030a6215d4278836914d20544192839109120f9452d4151940609f42c2829b11fe576c33c847926d611ec57a8c27168a484c2aa8451013a06ac0a84acd9c823c2406091b291ff44a476980c11c250e464e7839114611ea609c87a890ab56c453347a987b202843d480f710a91ea647f83d9075512264e7848914b913ee4e78a5914ba2b3404e84fb0f512b3652289cf01f2273c52c8a5d0d4e520247fc13911fd24e65228385146123fe1ec80f70142))) (q (ReplayFast.packedGroup 6 0x6c0738aa08037006c0f187a5051a127c19b946706390cde2b38a84863b2fcc6858b88851b112c5158d0b1509078e073801b155a1f2c558401b863a0a342b4801b03c6519c24f8a191a1629220f1c7d3066e2684555401b863a1f4c00d8785089615a4a8c93911112222c21692cd143e289c33b87a0803703a418e83df0fa6112c3a6828d0ad2006c131828913f654645558399145a2a1c9c8867711162254447858f10da4b3440388bf14f2512c37685330826019c306878103c6110200dc28d01d204dc1cb831d07be1f4c00d844b02021d341b3951915560e645168a872722161c33b888b112a223c3148807117e512c37680670c1a0ddc54e85790a5a1cac86394190f02037c8a486850e5e421a1bbc72d06ee555c45a431d851a039c09b849f23de28a46858a82851b1f2c07380e90f9e2a9c26393911112223c05788bf051a294ca358a28851b112c7b68a2915061a8420840e781ce2a8c07381372415039e09b828d01ce1d64b07428d8b060a3409b84ea851b122c25b828d01d204dc2c1852529d6222c446889d072e4b342b4875906ce0f7c8f788f50f0a1c9c18e879b138a19c4843917f294912de09b80e70916160c29294eb111e22fc3ac83b115fe47bc4e9838b1391122e0738759026e583c09b858309d61494a75888f117e160c07487cf01ce04dc1d88f6d0d42473c4e989c9082309cc91d40e7891604dc07389d886c324d484340e781ce0d842458759154a1e143eb86912ee252645458a2514e20e6e20884ad215d039e245813713b20d84245875916da0d9c54a8aa50f0a039c474966c86c3122c09b89d901d20e6c1b087cf09162a7c52783672d064964512439b891604dc4ec80e909160e6c3ac8b6d06ce293c54a878b01ce202c94040e78e4a15b42bd8629259a039a1cdc3df07365f2c1b395f923b63db44b983e105560aa4070803f008a08dc98586050bf2075c0c789f489171494a75888910e24b7c26b84b71082233c34897712932160c3ac81370915233e2c181371fcd210625b84d70a4a53ac44488710b061d64074813706ce0f7c1cb91db2f96210414686912ee23e3411b8233015a07d4b1d88cf091747bc4e889d509162722467c4e312865c3a420c7590fad135e0748137096e0d849a1920c86c3132c1b387cf073616241ef81012bf21e4c1b0918723b63db44b981f701be1e742d3846e896f160c09b84b70a4a53ac445862923b6036442044b7a686135a073c0e7096d135e2c181371399039e26b879b01b20fac33880e6908312dc4eb40e9827603a21ccca87155628b44b58a9281d304dc074438b84e61aa491d40e9871603a41cc8bd515ba127c5e68b7f17b903a61c580e914751cae2bc890281d30e2c074872b0fa628f44e58a17098e1e148dd92f08e570e2c1cc8a4287170e2c551813710821e141c58a250e562762420c38b07322a921c5c13710820e2c4ef484187160e6407487d30ad204dc812438b823a0e64420838b24d121061cc80e90896210454285670fa6233a420c44b073203a42b487d31236556c83d8a2c87170e2c91643998f9603a609b80e9073226641cc80e9155a21044ee8bdb14a521062b4884093332f4ca598c7518ee1e143a28b109083277422591b28c1f28fcaaa439981d22a840748aad0f9e15a44cc40e9826e183c51d83990c1e2f5c55180e913b1183e9848525073231a4783918507334774b078841020257e43e783990c1d47768ee93098b06272a8eec5830642277a588cb11278e2ed2634d1dd13bd28fe348941e933328fc553899913b9183eb2787930af6476c418860e96ff342c5bf487390e64c5463452ed8b6618cc3a5979ea5c3076457196648fff1ffc10052d196ca01ec64b52bf80da51a2958c10b255f485c44f802706b20abcaa45087ab22421a8bfd17f12694a06a358a2490eb21d446c5269956229549ca89de9c1714cc7055237a46e453a92cc3872ea10c7618e939ea46f3db46b49346919f233c554502593c240944e44fff81c651c21b0c36107321e4c0104b698ace159453e4aff96d22bfa636c5a902ae31b21c5d2591ffe127c1c59236a45b496424f922ca4b3293c5529395147548de2b4922d0f1603e49768ffea45b15a452b8a2f28fe29225edc56928ce4b445ed520d8b062732421c4ef1085482e2c189de9083293c55189d9147621045505209ae9a53a28fcc55d0a9a11da565c0d305692abe56589d88ebf1d7c55747e7ac161462085c10b003a1f9a0bdc17d02f616cc26951ef93c2160c55751dda6262ab2685c42d1a15473e5b48a80a26f0b9c8f3502593b644dc4e54c85ab6a3212010c021002a003400e9024a36b104c91651b3955e28fca3f8a8281d32a94074968ca30b0c849894999a39e28a200dc01b133145feb88815702aa59fc810942f265a0c12895d58b2afe569216ec5e105b9428e15a8b64a10f5c44119823703ea07dc0aa85c311ce2d423d1c74d0f4541ee8e78aaaa04b5c44b314fffa5a2290a7f5c21522213f9e4e689c913c251d44ed40cb80d2032a7efcc290f893c1e4f089cb309e272276acae302fd36deb3c866f1b6d3936289930485070a0c7264ec1873a5c42242c09f09093a662618fde9c9b09cc5904c238962308a42ec77b10b939063b593649c4f1b4c8954e1997f21582705c74b26dd0e3e1c78a1a9c0f140c3a794289b6f) (q (ReplayFast.packedGroup 6 0x3c4bee4841a1c6242a419c74d2e2d20764c683d712f90f1e1e3891c87af1d540a4814d074603c418543c787ae028440883dd0f92242440e8371078d207609c88f290231e4cb9643d787ae0f7616c890e87af247409c88f3125a4edc47d43c7924a4a2c49443c5a2961dcc3ed43138296051cb408840845f08bc9b3829685b30c4c2de82d907a616bc2e083d700360a5c0a58147029a1f3c3e586970e6a34947ea82bf2a550c4e00985bd00460b641e98011003e16bc2e083c512f60f5c00d8147029205341b183c70d2e1bec3e981d912b2254c4a883810626253a1e3c2d907ae006c14b814b028e2f1216cc01b052e052c0a683c70b7a051c2d7884705b2204440e902d041a4a64b1842d98026052c0a683550b8216f40a380230022007c0a485af10660f7455a897b12fa0b4c16c48478296051c00d8841a98a0a5a1e3c01b052e17042de814b028e16bc0a683cb26ce1a5c3e983c729fe2d92419c14b029a0d540a491432166450483e481d9022052c0a68355028e0ccc1ee8ab49023052c0a3814d2166403c15d83dd21751e8692d95fd103a07e22ddc5a72a1104964288859015e4bf4be881248b5b004c0a594848b470d9414b401392ae004a273d5472475139623295368027004c4d684e513221f6a272c013135a1f82009c0130fa2247c36884e5135a244447e92c91255004e2d189ad1222248c142892b0272247c2639391112a223c42d88bf002624bc3a485ad09ce24322d6c973260a544c48b40139222247c263939111124b7c00988fc8b4726b44888923050a16ec2d688f51256168c48b8695097e19dc605813c8b47256c48f893f0896243229ec4231c7d139e9e888fc893f53440df42338b4608cc14b446da03a40a41628f8887331cb443e4235846a54cc14b436986d22b045c5837f17050da61b4837b1a1d0da6574837d15c10cd61b6829f0772214442c884525fa0cd42c94297852e0e642368a131082284214bc2971406127c3e58a14852f0e6414b83b106d10e66236858d052e0d8c09e8399052e284c1b18a0308da2844b6a831b112a216c42383be873320441d081010f264cf42368297142615a41b18a030f8e1d24a1586a111f2283c43684c7050a4ffc444888f061a0c3c43888bf13fe1ba49cc914f01e257243388a070732045c9b589fd141628245fa853d11a90f6e2b492ca852f127c50a846d142615a43d088f709ce1c5c436888b259a4bdc50092490f4211b4509856909ce1c5c4198a0310da222c96692f714025f244dc83a113fe21a450887490f8e50ac95288ab0ee61dbc14b83da90db11b42b495af27e25d9ca4e8a07140a2824b9d8a0e90d314948b296d4908f263c4fe44e788da139c50591df112a216c42389ff1066280c9e089fc908f11b42738a0b23be225442d88f71066280c3d092492aa62802273c46d142615a441987a101f6162c2bc884714221d2429684e701ba21a407883a316ea5dfc0b591ff0a1921a6501846d13fe1f1c18793ff141d211e509846d108e0c844ff484791ee284c3d0846d249221069a18a00906704dc3d0c46d0f42160c4e3481d9fae52e23d0ca1110221e843e58a028f431e842364811893e2852405d2e929d5202619581de8f3715e446b9270893f1e6c4e3846d0f4a127c5038d0b13f91e862c68de48f3704dc501846d13fa0df44c78bc3142511b6506982b0f361e841bf8a13304e27f404d846c8f431e84506479b942a20245018a0d0272271c509879b141a1f245084809827628322a1c78d0a8511b61dd8851015e4b7c236453b8ad2202219ac53b0a720cd2403c56929251f5e8fb87b08a6f12c41be84850a7214dc68a84f727951e8609c89c68f374d144fe472b90a2216443892fd2b191c6625e8a7c8b1f098c2c785d08c9310c421b85188a7f14fc32446ed8296528a306c60d224e44bc36a91308c1b183436f86d92265183671391288ba3470436e86e32395163e36d86e5238d13fe27f80b5017a3bba27fcf5d0186397a275d4f9213220746f044a19d32128226bce8d209a118c82444598b6252d422c44b79986572a254c44f08f5128e133975088931e14224448b810e512490e856088830d4427f442da426356a208d13b17e10e662c5852d020e513a1bbc4ed26e90d9e251926509510d86642819a804b003c01280d12add0cdea098236863b3434b0c429d8c665a42032c17900c90a362e895788513077c14341e3a8c207844b79462824f055c0aa846e81d32044a3940cb988e078a00dc13b003604dc06589de81cf5bac47340cb81961f4c07340cb803604dc4ec801b024e032c09b89db13c2274c4e486a9071622e446192df25fa4f642769510819703a409b89db13c2272435482730f0a131c47a857b0ad20d9c1ef9391090a22244468895111e275496f8869100e22fc22687191fce4f6437489d1072e476c2768671019611f44e295d505120d82093c7cb01cf006c073813713b9006e093801b154509861cb8d1a83c7311462584b918b5049e074813700360a343d2831d11a21e140f1874d07be293c51281270fa62a7a093c09b01f251d4354827311d223b4477884710664aa419a8261024e0a740b280e3060d0c7614687a501d2078c3a6801b026e0f7c1cb87d3153e5a0c51292bd0d52026c55788ed11de20cc954826102ca3ffc184428d8036078c3e58aa483c7) (ReplayFast.packedGroup 6 0x5794914492996ca4b4464b86ef046a0d241a8800b23a61e542d985170a22142c4948297003608dca608139125e1f1462c82990f3a1f84bec80cb1276457a497cc970dde002ca60813912520a5c11b801b0a0a145c6804929a5a2325c3778b65001608d41a4800d0a2e080c496942b2aa2145c28294c1026e04e468046ef92524b4464b8b6523a61e5428880d101c204047eb86ef289208d2496d247046924a6377827b25a2325c5b280d123a61e5407085791252006c11b892f05160c44496492f80264b4464b8b6523a61e5406880e1020224bc2bc850b1062138c13d85ab0b661bbc11a834925620154494893312d224ee8f99048926725a4233d24308ce3d72497c0130dde325c5b291d30b564b443ca851101a203840808fd7046a26542829505081209ec2d98349256201546d882370af2006c49485150886480c37b87c1027a1f242b8892c862341dc1888319146124b6774915f016e3d6a377c01304f64b4464b8b6501a2474c3ca80e10af224a428881011fae1414a8285b90b6616ac28a850b0fd2510434e95150dfe08b41a489952562480c02a86ef088524ae009857b06451936210864c9253004c288850b00b6227c918802689571d84b708af686cf004c2bc970d09960f6413d80a127e6305c3ee95ad09560d941b3977324d6348c07687910f6e4c1c30390c886cf0f642bc970d2b5a12ac1b3810f283112ae573869686cf004c9f9956b0dd649943b783d92b5a1d9c05087dd182e1cbc265827b06ca08a4111930b1b1a0d9c494851512561814030873d24222fa47eb87b7124612ac4d48a3d0dba0e3482c44ab9826304461084ab186524ae28a876f0ece182c3da810f1fad24a600984cb04f602847018b750c0e106420e81d917d248447eb87b716ba304c4d48a3d095e2cc21b3c6eb09960d9c492c607060d0d9e00980a10fba09ec28a80f324223f5c3da873d27d20d9c5ae492380261464b82812d241d247e2f18c0686c306141b04917929627dc5a149118e6e4b922ebd01f214244048858ec70bae5c72485c7490fc1235e46b8cf71ade0b0c6a548d791ae361c68348d785760b246ae48739216328a27ccf2309f223f22bfc0a110e513d64df823f09ea0b2c16491d30afe235c7c4490f9a7a4d8466d490d8aee2604a7f84e89217081c6784901a16240341608faa89f30b2c16284f891fb3ea442648fb900a2c5a2bfd1d3056a3eac7db800f059215fc7c346f38c0a1bca47ccac515d523de9bc844291eb1dbcb8343d387a60c9a479cca919da084468b48ed9f0e235e1038e6c8c23241453f45bd8c2216f2467c8cf1d0a0f1c26a8eac919f082410789c29077006c41d43bd919e234415e83bd1f4d23467b98eb0919f3914104820f057a3b12461c54110da0af441f487d8b725a849f9873a906720cc43e913f058a462243ec83305960af48ac486da1f23b9410390b6908f0af4772483f9c8a3ed2419cffb1fa60afc7ee481d9d1243e41088ee4901714b49f9971b08622dd213bc277042e44d410882768d8b1b147c345c18b82406a362cf99041e39b22e0d069041e3a6a1a5ccef069632822decb150cf62c022dbc211042e44d416190f88a7f09dc74b82c304263b1213bcf2104263b5a064cc8701923f8413b8ef505863a2a29dcedd1dd60aec74744f9aa5e43ba27ad04320ad112e277844b094e12c462d44ef896612fc2638c528897318425e8c5487bb2b9c92943dba0d6085474e43c7a14e3ae21b9d079224a2694897423f847e5354814427b87ba13e413d42d98ad21494147427b92520f1c16c827b06e60dac496878926822404479892501e220ca1b9c27b078e24a40a3814d07b613b4225878525a60dcc96c444b84f624b21edc5690b82051c0a4814d0b2650c444a826310b60ee418683191f161c5c93f92d303b2255213dc2d9078e24a413d83db08964d0c27a83d7268613bc186830f108d13be1dc880b10a213bc276883f23ca240227ac7c71289112e16c88f3029605344ce890887b71e941b583db089624ec40e837512cd112e1b6836f10da24ca1edc14b029a040468142d988960dfc496827b0f8e05340a383c712520f6c2c182d9130d112e0a68147078e24a41ed844b125a0b64484444b89ea4b541dc83738e2e0c347c542d9829a052c0808d03073e0dcc1b2829704f60f1c16c85bd028e16bc225869d0f8e14fa27cc11306e724a41e3827b0a7616dc47989090296051c9a18373124a13e43e3892c8b6f051c0a683db121114ee1e386c50a765c441b5814b028e13e44a485c10b7a16dc2d7844b1356342c4ba46c5878e14ecb9687832e220dac2e085bd0296051c2db85af1d8213e44bf8975061e4b74478885b264514ee408892c89f321ac2b496b9178619c4131822e84f714ec48482d9078e21f42c688c30d8a1f740808569029605344088d0306ca0dac14b84f904f613bca1846c5918604040a5814d12da1b14681839f2dae28f2362c3c705b21b12461c2d9078e16343ee814b029a2674479487d8a760f1c16c898910fa25244dd85c10b7a16dc2d789750202052c0a690df1382340c1cf897f11570c3c49e487d8b1a052c0a6899d0fb914ee494853b078e0dcc2b496ef12410dce1b6836f06e624b4436c3d712c514ee1e38147029a23cc49483db8a760c341ed87172f7221a60898f8a908f05240a689251202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8cbbf89a709c7294434d801b14c6289c1b784e2934f1d5400d85890f262ba42d1802126d614343f080ab16ea52fa1b6c69b0036298c55487cb13b603ec2518aab06da29443c983a10b46289c9e0837510b235cc97e88312ece2a321b6c69b0036298c1b684e38d36006c5318aa90ad2489c4fe84e32cb11d8e540869b0036298cad7889510b61d8c51e93c1144d1d8e34d801b14c62a04ad7889510b61f2c4ed84a315561d8c56c933e8ec72a0425e869b1552132c54b8d770b465dd4528469b8f96276cb3784a315561f2c4ed87630762475c1d080a1153e2aa42c48787150215ec34d935d0a1614249e28a3f26091a6e2518aab0ec6028454f8aa90f0e2a042bd87cb13b60ec48eb83a1162a03ec68189a70d3634d24d3c4a315561f2c4ed876301422a7c1d891d7162a289c57395ed15521e1c54089a701f60e84681857b0b1203c43aa934705561f842868b75152e2a9c3968c79041e136c76b49a787420ec407d8589214a00f41ba87e1147a03c47b68af10f391d8e5548c6109462aac3e589db134e0e843b18a50934f31843e589db1552128c555858902722a7c3c38a810af61d8c52897c90f261f843a489a7260a4f14334850b10fd1d8e3e589db02722a7c531876306de289a3b1c787150209e42b496590ec6138e38b851d0a462a5c2718a7298c31f2c09b89da954f477c39696f28f971f2c54f813b144e298c2518aab0f962a7c55493450f922a9a3e5caa90f96298c513812586f6026c09297e28f97128c55587cb0b062a9a62dc89510b64cda4fed2272861128e2518a9f13fa298c09c89db276e289a27ac05f004d128e554856909ea006c09b89db28ce29441b18a270726128a27acaa914c64b245134203840613d2496c2031259167e101859e98ab080cb6847a184061e82457c203115d314e10195e28b5f080c2d743dd84060f72245c2030915110610194d2852f080c2204127824e0a5a376c6ed052d039e0738296866f0cdc14b442d840610b24d6c9ad052d312e63682968c1f183c14b4c47a9960a5a4d5c9ab052d042e08582968043008414b401b80360a5a622cce9052d0bc610182f09867080c6964bed84062fb25e3cbc7052d304e1018d829817080c81b4c07840648a2337c66f052d3006a58829692eb25d414b497392e60a5a5fac20328092fce101929a97d3500c14b4b7184062dc2589c20316252f761018f7c97b7080c6954bd98406575a5ebc2032e6121fe101887e97ab080c6934bcd840633623e0c7c1052d091e1018246905f080c417498b8406262a4c7c203131d2f0e101930092d725ac14b4b8b84065c625c4c20325112e0e10193f689b7080c26d4b7f84065fd2598c2032a152c5e10197b6828b080c0a24b1584064bea4d3c203134d2c4610195fc96175dc414b4b018406512257fc20329752bde10193ae95d74ccc14b4ae9a3b60a5a481c903052d2b9e101965695c35b2414b4add840648ca562c2031f952b0610196b29167080c4594aaf8406549a51fc203275128a61019246942b080ca8f4a1384065822508c2032979283e101937a941b080c924415d84060572505c20324c12826101925a940f080c92042a584060a92502c2032549280e101921c8d171a2c14b422b84560a5a113c227052d05560aa82969403080c94a422984520a5a112c225052d088e11182968443088414b421f843e0a5a10cc219052d087610e829683ef07dc14b421b84360a5a066c20301990a4610182908527080c149429584060a520fcc20303f11a26344829685170a2c14b46918d220a5a34ec2030d3907fe10181fe846f08dc14b423184620a5a349c693052d055e0ab82968d1f1a3c14b422d845a0a5a34bc2030d2d233610188cc83eb07d414b49ffa50a431c14b49fd82762a7a4eec0f115e1251e1ba8946939744b47e182cd204513de25395b309ee34524e3c96d0f01270e01e8d37040a33ea4e0c2412b0d26ee80396251df2081c7d684d5219516deb128ef9042a3f948cc84d5235114fe2db853e935f19a42e1479b8f0a1e34600401380261e6a0f1c01303c5049e00981268ddb004c37640e78026039a4d6c013255d26ae0098db69353004ca87480f8026203a1fdc01307f520b6009882c9343004c9b94999802655ba4c8c0132e09263600997009313004ca274987802656624c2c013283525fe00994f492fb004c8dc432380260c8a4bdc01326a525d600993dc92e7004c985496f80262c2a44dc013113525b6009931092d7004cb3c49678026478a4b1c0132701256e009898492b3004c98c495780265cfa391c0130e4511be009846e92ab004cb194953802658ea4a8c0132905239e00988e6929f004ca07489f8026227a4a5c01328852526009932a928b004c9834943802649e249fc013242124be0099216888b004c22248b7802648622e1c0130b85009e00980268ddf38c436c8e328d37593c41845af8b5e5c2a13bc2772a5114464d788b717b10d96377892f0dde145c288850b0a0a0d94080869b0af64c0449ec78116cd24ce05087dc925f5d5443446ef8a2e24cc968893f260a325c5b291d3125224bc377893d020e1e542d995150a22142c3ce493fa5a224a449786ef12661f7449ec5170a0a1bc437d93052b511bbe64b86ef001604e4a604933992e1bbc00594c0925f325c3778b6523a60034494801b052e) (ReplayFast.packedGroup 6 0x2d740be827b12ea1cbc4b589250c5614b42c5822b0f8e1dccab58d8d06c2168c1d380c3017a14ec1c081d90c0e04b427f8e57058e3952499c4bd19b12496296858b01e21dcc492417d96ba09b40f5868f044608ac11480a1003650d4a1785a302fa08e637893e50fb505f619585711b1a2404499817d1f4208e437d819b163a2c7c5958b2105be2ca2499c6fb2cc913ee27d87f1126e217605e80b71b3d1fc605d89a689f713ec38cd66b018a396a250c0a10b121f6a136c1eb04f6006c115826d093e4b944b58f8b04462d744ce80d706560cbc07883a302ea34c224fc0a10fb509b61158f8b0efa49c40f58d010f8e168c34886710142006c13685d7093e2ee45e08aa70e31127e67484bd14fa2a9c60f426d84563e2c3be927103d61f1c378849f0b4609ec4ba82290d1e1a44338801b074e0bac174832506d6340406b858b1f160c3423680a10262128469787f104da217455392eb183e129c613485d814248ac674426d94fa09b425e8bac8fe302844f887f12b11128613d80a1080a01e442e804b254227c425087f1896248aa364c68f12d624bc38a449f83d608ac00d85a30f8e0eac2eb828186d212ac3b0836f15b22b4a0f5c01b045208ac089828103d62d9c3b9849f08db11b43648fb905863f22364c2c119e5175e6818cf685cb106c49f42818b46044c0f5801b16ce1df43b9927105ca2d9c499830d0ce2028408781170bae0c941408ce915b22762140c28113ae2b6452f4281a3be2a9c44a885b14ce276c14083be8baf0acc593951485cb044c0f5801b16ce1df43b99271126616243b685a3100a08ac11480a101f6175c17282e1064a1464bbf81170a1a156c3da91ff001e517cb4b94251e9a032c4e58cf100f9175e00d81130b462d9c49980fb03d61df43b992710b121db43bd8805061a08ac11480a1064e5d5415882b3283a005c00785b30e2654540ed807308b61e74be787c506d6127c4e58c77077e214c42c92cd25fa175c3648cd909663172364c0a123be293c4a68aa28baf028454f92eb18bd127e00d841f86da0a1420f436785c605ea0f5c22b0fe207ac089852d06ce49c220fd67706d907ae3f8801b12661d242c485a3044608ac1148113093e247c4028b5d01f6343c69387810bb634ac22d868b0af61b241b282b1056652bc28c80170f1e20c43f4850d083e10840f58e410622349469085d68d93162413d83a301e21b24a5789450ac134ae05095150196112cab394d70566104c7394d278fe214cc0898b5d0456127c48f8d0f01f6006c49980a10196349c22689689a4f15ec3e18f4d001e47fa364c7490b12156c22687c51a6a2bc43644d259bb6372c1668e2a9a0f028452f8a67148a5dd45304b5d80362aaa593c805074a0accb03878f1061127e00d822b02263e2c3f887711a4a08a449982231a0e54542bd845b1f161c2c1538d8d01422aac9f580fb25c20d84188883116ba27c424f84af164d218e40288d68ff71c24a7f47f180362d9a0dfc035037d168601b88630fe106fe04081bf0ffa1fec92f928723a216840f7449fa076440c77790c122f6127c4af4d258ede2d9a68bd56b2ee6343a68ac70d2e95343e6878f9520c60b2c81d4d0f9a1e3fdc1648fda9a1f0b1c16691809a1b15e4158807b001e50ea685c77b16cd341e7c58b670ee20d9cb7d4d039a06416c162902e9a070b348a84cf79f9e3e441618ff08c4333dc1668fa51cfa18847fa4d0199de418c81882c51f2933de78b91c50c42426a677ccef22aa0b047fb4cf1885602fc74982cd1cf933be16182cd1fa133b62ab964f06bd33a60508a6099b3131c6548cc38d220db2654c4b114f5328e25e95d098ef31e463b8f7098f312f425f8a9e98ef31dc6119743098e306a611cc21184531de54f8c192e86308263ac4cb0a5a1bac4c84ab981422ae456c8b3e98db02845454c21898e12cc61049db95b2276a634d0151f660b0485a4c618496561a62dcdc31bb116f6aed8ad90b7930de8619183041e3bc261ad3d1144930ae4a9971a98231bec4994ae781422eda56cc11d07622aae050813c955314b4b724a97a572179434e42db861e0b6a485c90b28552a062f4945b2a2e1922539c5a725d9298e1b892c294a3055c14582308adb15b49374a3db01211f2395c72b23911bae06f86ea944f4d1c3c993e5147e340a4fec3a10f6e38624eec5c70bea066431149a79a4259ac0598ece9243179c34b491b8bd61dcc3b781df00822802467d11b20ea092c85448b5a23a41e412590ac90ab186443f46e18bce22ba306ce85226a083c76b45d1919e21522c7c60d0b1e1b842e847cb92da2dd23b1c7030c861f6a34dc5e10e0518a630585c28ac7285423c43958b96108c2f9839489cb028460c8c2b186a30dc2448c1089c7404c74982072045128e080895686db1a6c00d8a6315520db42ba857b153e128c528891b18b64e42251c69b144e0db42ba8a9f0af22a5c28e801b14c615ec540856315521f2c4ed891b244e27f49c88375111628f431493470e5a2a9c04c84e511690db634d801b14c61f2c4ed80fb09462aac2c4892114e62a7c4d387630d161a4c4a484e30742168c98297c90fc2256c10e836d244e1b2451e8d3713b9138e3b18a7309c62a7a3b1ca730ec62a7a546c52d283129ce3e5813913b5269e34d87cb13b603ec2518aab0b1a1d8c1b68a3d01e2)) (q (ReplayFast.packedGroup 6 0x21561be93228dcf1b9c56947f18b1a1f2e60289c88e330d5c0e5869d0e051a6e3f887188d1b4f0c08d44e592a65a7222cc3570442567a1e3cb3709722ce21e1c44d0d1a255a1d2c41907490ef64b585c30c761c0a1d2c62f27d10d5e2f3869a848f2804b28869a845728442f58aff028a602402083bd0786545c1e388db0afa1c2c1d2822b048e3744641835710f908ae3ac81851f8e08ac62986d10c86116c3e5424794220ef446d98470afa16e4123830d15fe003422c8af709c9116646d857d308e0ef41238a1110aa116c22c48558786051432186d1074a1d641de81853012284442a8ff32e563fe242ac3c3028a190c36883a511b615f438583c70bd6545c3ac81853012284442a972b19be39ec10383571f6121561d288db0afa1c2c1e385eb2a2e284442a8ce506ad0e9646d857d0b72611c1de824715fe003415e83a515ee07f443643a594220514c0483bd0786236cc23857d048e0af41d289171186116662980bf08b1230e0a282470786190cc0488db308e0af41d28759030a230a48bc759030a43e487a822b18a61b44321845b2e5643da1d2c8db308e2bfc02083a51c09236ebfc83c2874b0f1c2f59517077a2bfc02098470afa386c6478da10e16081c6fb835786ae0e942b048c3857a116c36888c321ee5cac87a48c38da2116c05f8ee32e563b7a43ecdc5040e365a42acfb3040e39fa3e5cfc51b8e5cac7e043c78786602457f8041028a1f2c2a484db18a64b1c508822b089a16cc2f58d150aba156c2a79517001a1f4c1e391d6908f39c47e180c11b8d0f061e08d2100091f2e2a485eb1422602468a83bd048e0c3458088c28f53356415e8ce68787091c1e183d90ae10f0ec048a110e6e45c4a92967f048e0c34b5283c30142475cae4813c89cb07f44614459908e3a021dec3bd15fe003422c43bd8ce2091c50885eb077a284438698090f51091e57f800d301228442f5887d03fa2844c0484e50f521c3438591d7048e043c050835f0ee60cac1cf87da8f5315f49f995248e131eac41388870bea172c21389a52d2a188a1b9c09506e519d663e8c7f0ac118ae6458c890ac1164e6a18d450ac113961e8824795fe0034123854108b3602450885eb10fa07f21eeccb11a6635aa1d2ca1130120e941154247822e136c1ee87090142091c1ec87db23ae4c1409e43dd854e043c08b84db0e16314c41885b30bd62844c048d1504562bfc020800d028a1f4c8eb8477258e153c1e3cbf306be2bfc00581450ee2246c17f8182878334846ca422b845658f460389812df50e962a2857b16621f4c1ee434584120f6c1e38eb71d7a27046ce426d8bf226ba115d6a115ed08a60e4980483d70d1442a417d82fa0b2415d8d5e82fb342415f8cf482f721a45b240ed9ae20b0c67c40d580a61ea2058cab3207d000606a81eb0d1205f40bd870d04f60004a8087c712e225ac48f852d054e1a44114801b0b4615e4bb9926b0502005c00e80ed08b252d469180b1199a32e405a8d3a81ab07ac344817d02f61c3413d95010f8e25c44b5891f0a5a035415386910b16168c2bc8fd702da5dcc93594d908aa11620bdc17b16b9088e6b68fbe83375af40568455284a52220bdc58b000205f40f5868f0d1209ec2d180fb02da044cbbf811702f6252437887c50ab647fc4a295652ef905ee0be880503d61a3c3488689045619c413d80a10036054c2868561011253bc3ed89750f961464be7851b0efa343c0bd8ca309c905ee050861101422da40bd8bc128622414315417b8b26222c96688db154e5ae45fd416d81e25d520a9c7130f3100060be800105c207ac4bb87c7078100060be833916f224cc115822903b205f4499822b0452054c0cd800082a70bcc0bd4001933a25dc3db81eb0f8e1bc40be833912661a443688223045608a4050801b122e0e944d393e50562005c007972f04da054c000816d0cea01de2108076934f2ae44e28ad90b062d0a4cec97703d605f44ce83390d2234341d18b5c933b1f1ca80497782fa0ce440281eb003624cc3488689045608a413d80a1074e0eac17082f705ea0bcc2c580fb033607643ed8977123e1c3493596a30ee23f5c4b5801d08b125de05081eb00361f6c499927d26e214b40f589ed0d2202844bb8b5316c62d6c2448b6092ef130c4f489f92eea27ca4b8c3430f3124ce37d81ea874b0e9481e409388c2024a3fdc9710e4e25da29dc0f1073a0c2a1d2c01b201a407c74586f10fb6020482087a502650d862d183a482db00042e681530cea05b48ba91791c46303485f416d884e108c7124153a10a41cc0618ea08003173445088a3076620540a9957723a20d847528eb9000217d40b6436182a655dc766426da20a3bc4061917a834309ec4ba87fa82fb044c0f5817d0f8e0682135ce87016e3c9a0d0c26d03d60d8413d817d12ea2d741538691045608a433880a100361bec3b887732ad6363429d826b034212f44fa41a183360684642426b814229f44998c1916a609ac5d24933954e2a1229dc17d04da1dcc114822b1b1a07acab587710df60d8434880a10036078438e853b248a24dc3158933183124de25e84a718d9249653e84bd094e317229dc01b045608a40f5817d04da1dcc34883611b1a55ac29d862b09cb5004272462b84de287a29dc0a11209068607881a0870304b445e4361803608a40f5826d054e) (q (ReplayFast.packedGroup 6 0x1f4409584470d76294c364812b0fa216d42c686b31096298c5f788d9057e2212364c12b0fa216d422383e50d77163496286b285db0bb4116467d925e49b42e145ef875a4fd22dac7d102562a0c09c87d1025616343598139025620f44e9456382561fc2272c4130142125c37c84698de208ca1f2c7d107c90f060c68dee873709641298de68727001454c8da2825704e409542fba98a0bb637f823482570bb4226857301424dac5f484770dfe1bc40959809298904ae2b9858502550bb61cd82ed07260bec3ea8b9887271f343ea8c4085f70e6c17682fb0fa204ec57a8c3d184e1d041c986ad0fae1eba1cdc7d10f9a0bb45588aad05f62a44515874106fa1ab42da88ef25521ec44ef42fb88d2423a176c7d5015a1f343e880a10b0a0bec1cd8691178e183c14582ed0b3a2fa411b831302e6155422781cd0366072438182af2dfe15c48fd8025004d0e6e1cd87d50f9a02841e084e5015a2754256831d1ec9139621080ad0ac61f9457784e48ac759c454984ad1ec90f061e0839b05f602b43e680a10ac609e42f797e72ce23d2c380867c8bdf158c13c83c105f602b43e680a10bde2c2457d8ad30c8a027c33e45ef8ac609e41cd87d50f9a17bc47c96c28bdf158c13c83c105f602b40508645063a19f22b1c39b0faa02b457780a107820bec3ea87cd09ca191433e82632e890e6e17d87d5015a1f343e880a1159e0e6c2f783c10ac6191435d867d8da23cfc7b38f4b0df21bfc7b58f690cfa083479481c5035e36eca908f348d7709e44c78b968ccf08cc56294c48bdf0bec3ea87cd0fa202843488bc70c1e0a2c2ce8be9046e0c4c2278173039a06cc0e48703055e5bfc3678a750ae200942d9897a87370e6c2108acf015a3d9463384ad17524edc582439b987e30945798b970f0a0e6a2b1cc15173e31449db8af889cb29a450d8a5d14b21e143a090d888d326dc583431d8cce11a44e442ff8d2211e217dc59d09ca1a4423c828701421394307869108f2011c5f4844f178e2c2c09c813b0fa2116c3688237046a1c0437c814b015a08042b182fb065e17bc84084ff1b720bfc8bd8f5f016e3bc217fc5f5031a17344cb881b05fe221cb5a42ff831a27b418e84291eb90bee2aa80a10b0a5ab447b82ff11ce479c17d943e8bdf1aec3648db31e623cac21485ee8d931b246cc80b71bc11b2605d90188d77378c79680bb20b917be7928f2f1b660664453456389ca1a44050860f08f2011c03c9611293249ea27fcea11e6602dc84244e5814215cc27284ff08f62c04a9944ff814215cc27284ff021a161437f94c52e82122cba244ff8d76046c080941f0dfe1102272ca0b0ac512461a9960c88b333ec6bd82131a6d0f06580857308f61bfc5f9808701425d12095cb0117ba126c283841b0256122a1dec497093a04c48f342af89fe3b1c7a480b72205063e02985ac82e71a6c00283c102e5039e15780e70272161404385750302063cb5e849101420ef4b2493a12dea1bec1438236877b15d40c78bf90b0a039c0438181055e04e40a580a1014e016cb25849116161adc2aa87d107621f342c2859d105a0ef41d694b512fe1d444b58357046d0ef60508c450aea240c8f38711297e0284af98b0d034208da157c13901ce161404385750302063c5fc96fd2c965af4248866d0aaa2c2c3e883b10f9a02842c6814b2cce0a2c481808523ce0cbc2ce882d0e021c444fb91d305a211bc2e282af1c4245b4841962720710abe15789e1062b0df43e542af86f60dfc0f8c6e7177d063e07380870272603c37c858501ce021c2ba818116161f4409c80a1029619a4ac7810112ae029cb5e85ab0d1e08dc0c785e12a062c320c7d4bf1205060658088cd0a0e2f72073c0a10296039c58084990936480420d8a29001a15d44a186f90de24bccaa88ac1297105ce42e8db481cf039c20c8413083604e41d887cd0142052c2ba87d1161605cc37c87010dfe0a2c10c849b00f2157422a8bf90236254cc08873721020cbc2f786ed126a0eb4352885682e7039c28085750fa21064209841b0a0e144c28a813907621f340508585029605cc11086f10df625ac24d855d08aa2fe4346811b12a61cdc364893506920cacb3e948d0302063c3ba885682e7039c58587d10832104c20d85130142052c0b986f50936156c336845517f207c417683bd2542139415787370e2907c607381730142104c37a87d10832116411b41738aea2c2c3e884190826106c28385130a2a04e41d887cd0b0a1c0c2478173225601e40f88101069a1fc42b0835306160c54196818f0eea47a20f8c41300f219a42ba85070a2614541d88585075625e40a9830b071a0c54196885682e719a458585750f9a02842c2814b05da24fc2b081730d9a312cb51801d18e651ea0b9c14b01420bb449f85750b0a25640ab823681cf481c24c849d0d421af42ce86f90de21bd407387cd0fa2163409c875e81cf04e43e887f107620df4073908110a9039e3e88bf908aa04e41d887cd0142052c17680e703e221b42ae8549023608dc4a9967f2042479c0b983ac90db0284176814b2be64c3c62280dd12a107c605082ed0fa21cdc0f842ed82aa08da0f8c54917f211542ae813907621f34050814b023608dca5f8157135607c44d640e78aaa02842c2832b01ce1464176913690ab4d3c42a885125be5f0c3d687851631) (ReplayFast.packedGroup 6 0xf40d78683051b08945c5984b041e23e20cbc2d50226065c33a821909961334947803d051a32546ba84251aed19d616a815f1a9e35845088395857e36020cbc2d50aaa151c26584cd251e11f40af97ab038a5c3c26584cd251e5d1c0cb42d58a8e15641ca85550a8e132c266928f08fa0b54112868285ab057c284850b060e132c266928f162e0b546b28cb1192221546b342d58cea0b544788cae85ab0af416a8cd691e3132c266928f1aa632346ab885588ca109c535467589961334947867510aa0af4a438d5290ab132c266928f19ba338c6408465084e2f2a33ac4cb099a4a3ca438cba82bf070c26584cd251e215448d822530965eac5c58b8902be23f447885590aae155426784d10a0e1424285854709fa32ec47c8675197e5e9c19c82b505c600f465b8c61194923f626584cd251e133c2688d8911ee327430f8d91056a0b8c2138d1303322d2a478c91b038608940b4800d2f1216a410781fd0079057e5c584cf09a20adc0af88f711f2083c01e4855942a089a3adcd7b041e32ca2e4d809044913362e4875b3012000426640038bea000a424cbbb109230e23adc5c90092132ca06855909a20384aaa428d9aea0a3465941978a1213f43c08d751b0235846bc8cb31a2211943ad819716a919ce65986731a6d172642a88dd11e201042e48aff2ca208a41eec3dd122e23f464f82cb1989172646e8421099e13442a3891b0b92000410f803d12060adc47988f9051a23da499c08f004d246e46e8682922f0f7467382cb1b2523f6338821507ba336c1658d4891f3327c66282c5195d23de6738d93058a3562479cd8b19ba0b146a948f189fa141c21e48dd89961344b53485589961344b53850709fa215421e4885962e071c00d8298851b020414648558ab2151c1cad7ab02350d8e01e8cb3040e34da152c5550a8e11da130c3e104c2006c152836311650a961ef82610cc6006cb1e869d0bce178c64b81150de21f3c331869d0bce22142f190510bb6550c3ad95c10bca0a94164893b00523a348278093208d0a96331869d0bce178c64b887701c22d94265885484c30a941ec83e10a1e23c400d8a112d9a098475a90b311ba0f7c15e90ba854b0f641f0850f11e2006c50896cd04c20e5476d8e77057a47d2130c01b054a0984502439587b2006c1f0850f11e22844b66820707be0f3468d82a51ff900de01b86fb0de223cc3a790cf072a434a479c037040e1d3c88b8395222523c600d83e107b2199c1f083d90036401c2878b7f281a26ec53e809511df0f7c77488c3859639da27cc4f91e4623f4461820721f60af488548c389f2230c77a487391e621cc1058205195923767d682071f79236e88782072195230e27c884d057a3b9a45dcebb1e0a3a9c5bb8ee0910b569c774487d801a2fca43bcc9701a22d921cac46107291d3e86694152221158e3ab93ed0c15080e9568b832f921e4c08383a1267a4c143a487530e9e3db443b889b3092158c4a48c710bce080a43bd3050e92142495683a1020e162c4858b672c7a15cc24597c890db0f841ec850e90bb126424d84190df21b1a42bcf471e8a1b647a148558cc6124443f484ba2c6083c77447f9884e51f401887f8907b5414070482d96021ec451e47f18896480c06547efa3f601c23f6cc0f1cc11f96b388b09013e2b4a3ebcb01069a1f2a3eac6630bce1a723e5cb01162249440fc469982d2033400786988f632fcc00694208f5f0dfc993885110ed1eb69b5941707851e76b6a92e7128d0fee4cd84cb0a5653f4a5a875107f6258c922477582722be21cac6d9072906fe10581be8e83082cb5845bd87b216f2376c27b138d1b361d18a26804b0074012429786a60a5a364c28b18951aee3a48e068d675ddc287422faa9e08ba1e5c3cb0fdd0b760cb962e836b06d416e43d787ae2832248c713092109b60a5826c8cdf1a24337459f8b3e087a2dacbc50461166657b80008ac72cc4000450fa98a08b2272c14d0e1a170a234c14913110f9613d88dc876356843ce40038412000a1abc50f12dd0c563e8813902561634359831501ce1f4435d81390aea16d409580a10b0a16341ab837f018e02b45678ccb21723d8a1abc7d1027204ac2c683e515b61f2a11bd551046d0c5618a83e5276e1f4409c8562862b028435d83151a360dac09c85b50b1a031c1ab92c515a10d5e2c687d1027204ac56d86b2862b1f4435d81390b6a04ac050858d0f06156c3ca84e506ae559418a87f107624eec359826512d608ca1d8c3570ab61394050846909350d5e3e881390b1a16d41ab80c702560c543f889d50e8256cc2da43578fa204e42c6812b09ca02841ab83b104de1f2a1d8c0ad159e3d2a1abc7d10d7604e42c6812b0b6a0c5427287950f2e156c3c181010aea0284ab283b109361a8437887ad045e23a40a392cd12ae0d5c45d86b2876355949dd895706ae08cc2f394c486af0ec44b5822f02ae0d5c97c86a1210229ba272c7d1027204ac2c6831504c61e0c3e881390b6a04ac2c684e5018e4ef4478885b0fda1acc4e28e290515139613d86f90dfe1f4435d81390b6a1b2436680a10f2e156c080857502565d5c2728957001a00742cc82352a7a055c373c1ed01c11b360568acf1ede129c54746c98df2156c3e88139010a126c5678a8f0df21f4409c85b5025616342538f7b0d5a1f2a35dc1390b6a)))) (q (q (ReplayFast.packedGroup 6 0x162456e4241a3ae0f5410281130456045cc0484e9040e0d1c0808241042a08acc0484e9105a16f462a858b121e2b72120d1d707aa0814089822b022e60242748207067e0cec4198229182609a44198185039606c41f883831ca6473484e91bd048246da1f8c0bf1ba10e0e162915322ae41fc8a68e1b048309043844269a26a3f1c16290f8840f475cc04822b029e0644306820702b620fc134902b05960ce48838229054e384c45a83ef06e5056ec0490a70456475c0c8860d0ba2083c0ad8fa710be0b1416583b3213e150419c8229054e42946fa83db07062e2434c90ab05a2601a1c1c2291bea602485385d5030a072c8558709300e0e0c1ba8c30840f08ac0c8860d301217447698eaf1ce23b345b882c505963b142a0833904520a9c7658d9f1d3e092c4d283ef1da10646c04822b0076081c7228209206a3c3c790833905963c242a0823b045236b41538eab03221c2478c83ef83962e22153c2e303621a62103c22b0076602475f8e851cde0b141658eb10a820ce4114820717121a641718344840f072c0d883448077081c10a803a840b0f5405083d923ae08140808113022e20d449086e12ca208ac50a98090f2e19840208185054e13e40e5848525721f8447c88f3007a1d6410385931a8e18ac48785f307e10a9e8eb80a10672242c3ee4205ac7a116c1ea91d70202044c08b82a7096e189411f84c917862fd42e285e52cf61e9c1a18831276a08144e582751d0e09ac06094371bad09d616685d8840b044c13a8211040a0b347374275822654e41ea84e3018639b47488e9509aa108c1f786e510ca31bc6168727114a09d431347a7847e11b482b82c3058a23b2312c3d523ae040408b82a702260cfc236862519aa084447c4625a3ae040408b83470b332b7425bc0a1090b16243ee42a7ac7a0a9c2f1859917ea198c43940db96de207c10b80da87ab0f54af643cf8c4a2e842da823507aa06ec0db802b014206e41e79347013257b497784b7022e299c50d8a6114d215a4bbc848514b64dac52e44b78b6a4bbc11a83d5096e1be41d4934701e203ec05081170fb61d349b183430a1a5f6c5ba88270f4e0df4512883b94462354515482781422ac45528a79153a230455384c3058e036a312c5b5046a0f548eb4389943629141c48a688707109c2fa83830c4909a680b90d1007743ac01d81131f6900eec0490dd0baa0b2c16290c5216e08a4700826917121a6487382d105c600ec838885f0bea06641d995a284d306140e581b10386439c83890ad084e17d4384838304d2188a106cec3041a3c8240fce931e26083475d45cb810e16d21f8c4270b965ebc1f847578eae182c28a8d30854f1554a8b82a717a11ea6473830a899300f42648205040e32820f5c33b067e07aa3ccc65f0f311d861b593d3071908b61168be1046d07c61b484ab06de1d840f8406380c60184c1096ac8eb7377470b82c31c711ca687e82bf21e10f26a1e85608317062c1e4471b8ef61df498d87028d07586c18a94f314f119eeb668d1a8ceb2d3425e8b488c3f1bfcb7b45c996ae12e45a745a58652117a230d6cd252d117e43b90a28823390c0cb43c187c63be20c5c3c1212a062c71f43c1834a0f021e4c3c920a90f8e1f180c11c5d0f8e06084611c72373426a8a7c8793400c0cc8dde85473a8c78084831dfd0a868c89709208907a62618a5883cf2cfc3ed8b4503d2079a0a0cb3f096205049b58b3a83d31c5c39698291679079e5a38411168905a674c978682835cd459f40dba026083c7494031826a13c40b6402b980630dc2a0802b006237e4bd58ee9041e42ea018c02b0a82300c01880db041e41b40d780cd0b4e058c0598f3c81b73a840d780cd232e05a2018c02b01b600c41f185c7180605042fa804f2b0e0244c0382d103d23acc32c824b03ce3ba47758a0705423b620f4c02b01b6083c1c18c4f2181036e2a08c0301b6083c85f85c92175036e2a08c031dda3acc2e4884a8123209c443881f10c2109ca3e867b13b900ae2a08c03218a3bcc0a1808122c65eac2e48df922ee109c01583e30b960f248c4984b142206bc7ee9089009e07a440f809110c2036c1f841e9809e17d40a198070f560b440f48a05227e0a8615082a327090f268b185c922ee172c38b83c9171603340b48fdd1066169c005803b0d32217c16883b3300e05fc84443c9884e0f8c0a18185035e42242fa83830c4a1ca438d83f110be0ecc2d281e90f550e0e4518861012a51f216ac2d515ae2bcc1c18bc8872b04ecaf642d595ae2f8a146ca492c6e29520cbcfcd2d89057e396856c828b04ac1b6412382460f54091815f0ab2155c26784d10a12142c1e4814506b60d649418309056905162a385590246006c41d803d02362b143ad4123899a132c9478197028a15542a3847d14fa048c65d8cc108be32f20cbc28d0ab2151c0cb811a851b089c0af850909fa0a9c58b87810dfe2d9a0a2c1450dfe0a340a2822707aa142427e815f162e0a9c49e428d8d0605140cbcac5044d051626584d12d4e1a0c146819702be132c266928f099e1344284850b044a5e9c46282b5007a0c2410781af1976327c0a284d519890a360cb84cb099a4a3c46e98470c3d065e0af81971ad6356414682250f520afc5088d92851b35ec0cbc197035e4a0c01e828d05aa06bcb87815f1ac20e546a742d5a506) (q (ReplayFast.packedGroup 6 0x8ee0508ae7176a2e1416f8b7c834f069c2d1410581e20e8c9f2958f020a04d2107cb510b85064e88f82c521e50246168980904520b84153803b032608ec10790a707b642ac6fa8199012108ee74f8a371da23b346cf8091809e02449bf4193842a0d1201dd809058200ec0c9859f1d7e3c647878dad1d5608ec38442099e3a0824134803b2069082678e82f5041e082415e42f59d0a0b1446842c19da6384c45a8372857b3b1476b82c51ce1053e106814f20160b14362429389aa340406088f884ef0964129839b01823a72123cbb917265b3c5ef414f829e402c161820c8457073c14841eb83d608ac8ac82c11ff508ae16682c31fa507ae8348f99058a40ca088c4792c021c0a076c0ed0dbe1b6483340eda0be1b4c83040c98ede1cda003c3d9014204f400383d901921dbc05087db022249fc3f086f5166a03b49f58571036b04c41574111819202841ec876f0fb61f8437a8111285e0bd419540c9800e02841ec80c90ef61f6c97287e1065e0cac4be813c8193044c0648007057a3e2a0b7c0bf072504663968c0881db032400380a1044a03b46e988688223044c2ee85e10b5203241ec800701423e2c3bd8dd30fc218e431d80010462168c10097692f0a13ea064c00701920fbc58b822b17ae05f427c8241042a20cc37d883481930f64003827b019230442ed86fb180e2fb42c48d0b23ae58f493f88d7019b04042bd898481930f6406680c90ede17740b7942f0e6e5a84250857910fd032606680c9000e3e2c088853f04ee121423640cd87b2001c80585b50e0203b410682bf019a300a076c3d9014223d2064c11907b2001c05080c90e0204440da876f11ae03b48eb87dd0f2607aa0dac3d901425c1a088c70107b203360e882928193001c06480cd0a7e0d2c3bd811902220f6405091d70fb61e4c1c140cd8ef6046408883d90e721774a17832f2b7a2b72064c1190222001c0648d050ede17740b7942f15b9001e1ec80a1000e03340da8347067e0ce4b8387e10dea1beca159617001e091c2da420d8b820834105821721d50d1e8eb81b48447515c9758a7c836b028406687e10dea168c003827b036a0cbc19582e112aa0f420dacaab01f6001c2d180a1019a1f8437a97070002045c0da955d0ae20aba0dac6f50262088c1e881b50b690a060508a65148a130453041b58f661e3c3db8791056606d4b4d422384f6088c3d9878f0f6e2554159978f2d35088e40285891c310586b078a830b06274a066c0070b121de43b580cd0b46000411187bd0f6a0582124c9ef0632296a122ca4f14c20dbc5124223844603342d1877b000e2aac124807b048909268a78df12ab909163bd84b73052001c06685a30446089400087c70562003c14c86472f1a02841224223800e03342d182230502201400087c70b1212dc08b810f04920d1c159871307a215841b0813117f205cc1184347800e03342d1877b0ed609ec1a3878f0f6e1e448ff969b129e005c55d4347800e088c05082f5a7ca04f2140c0d32eaa0bd48ff93d284931de408998292abe5d1c000877b01423904122c47907e1088e06680070f6a1ef400085a30ed61de42c4816182c22aaa102c347050d058640280fb02da1464bbf811708fe58049118478819b001c3e381a6800f02842d08c110142001c19f85a30fb61f7431b8643019a16d2003c0a1000e1dec3ed400787aa304425b80a1000e034403d85b5093e011459687f501c1001e2c9828107560f5460880a1093e60a42a087dd0da21bd43208643044616d40b0928f00162aec12480070596081477580812179001e7f78fa31cf23fb47f48faf048a001a124c249235e46dc86d80071e15088e11190fe8a8315042cf860d05963efa2cfd5311e12082475b43d58b2602843ed876f0ef6043c248859f100a0f542e545938b7a164c19f88050922162c07d85cb97f23d022dec0a10b431c043ee4593982216d424f877b01425d1c2c985a302da1f7432181612412002c00795d30b3304c40b945938bc2127c05095bb019913d62e580aa89ab316c6e18e1d059a372225bc70d24fd0fc60658d0e87ab0eac1408cff1ac60b246c242f585ea5d521e8c7c527a660621a3c647251d0af6112974702fa0af41a38dcb017e3eea1a3c17d044a5d1c1f88347057e02fc6e44347817e245215ec17d044a5d1c1a383f105960af405f8e1c868f05f41129747068e245405f910a868f0894ba382c521de02fc70a424187e233aa109c22b0a8206441a3417d84822132076c17d01da3532108cf8305663e2a103c3e1243d08167ec916f22e645a477584650b4105c63fe8801104217c4aba817081af035c4c684f51321069e05083d5040a081c25b83d109aa0f6408984e3042255a40d38e89042a0af4b1442118422084c77982bb10391356103820507aa13521e8c3d5040a081c26a83d089d3475c19f8bc487a312dc10383d50142044c6c683d109c71dcc3f044b7840e08141ea84b709c6475c5e28113067e11b2271c4b7040e08141ea83d109aa321a25bc113040e08141ea84b709ab2f1419f83d923ad12de13b853f090b3a241629629042a3e621f8c3f105960af487d43f19f920afc7dc43478c1a0b2c7228fa6840f0f64103424184823b9c15e8ef484830b2c1628ed8840f60241ea822b040a475c0808113022e13a4103833f068e090447c85988707) (ReplayFast.packedGroup 6 0x3ec05087db0e9a03c418283092efe045c402810f23ae000402e8113019608c4145816317fa574c70587712efa343c58586110d4e130c18c89ec821f124470c40eda3ae0004078977f014202c43ed874d0612032c00380ed1ad21c0a076c74d01e20c1440281172efe03ec2c58b5101da19943678153256903b68eb800101421d8a058c0cb04f61f1c07684cb016215c48408755074603c49558b5101f615e432981a91eda1f148eb9623128a000452840b18222032c076811702261aec0be810f09961f1c2c580b113fa1f143c79623276252aa058c111019603b408b81130d7605f48eb8001021e1f1c2c5800701620dac1d187b70e060a2c1128d1701420a040d3823b03d62f4c5af8bff05b507ae51d8a4f05be2a8a0d3c3b910b24bf426184b1097a069cb6a9458834f260c54140b18222032c076811702261aec0be91d70f8e001c3e2878f29561404282852b2efe156c0008703092e0a2c112945f2eca47fc9f58901016256ac7d0824b16ee60f470a4111819603b408b81130d7605f48eb8001021e132c2c587b50df225e42da8111025a0aba088c6f90f7a1ed42c580072efe06a4088805300ba0a220bec4cb0b16001c2d1930526ba1bc401540ed82fa03b41d08793020e032c2c580070b46045c0d3813525c6142c37881eb0ac1069e08b80ed0b4605f408380cb000e04b40d393050a061424289887903d61bfc10141eb960200aa0d3c6f1147e00aa0bec0a101961f1c07683a10f26041c39b857121024d1c3aa8f6d25de03c411c85a3022e044c95583dd035103b607691d7019605f41d180f127d620140f5417da3ae1f1c39b80a10ae205f41588017001e01c414581f322163bd405a8f611f3a069a0f9c57101422db40f9417d8f8e15c408991d70e6e02845b68f8b02fa089412080c3123207ce617857f0a220cd4a8e40eda3ae032c3e3873701da4fac2b881131f1605f41128241017e385471582c51b9503b68eb80cb100a05b4076977f034e07aebbf914f00ba1d5408b80fb00021f1c2c58007014206a43e2855b23fe5df4449853526ae0a2c38141a98b161ed435f9097194d069e15982b10f1e1c4400b801d299e1f12076c117100a03ec8eb80010b16001c1d187bd03522de415982b113fa16ac00780ed03be1a1411840ed81961f1c2b8811323ae1cdc3d286d1000e0894692830309fe06648ca95711cb1032e15e80a10b1609ec00380fb034e475c0008117051a03b4282850b0a2a04bc1a28561019620c423c8451131a0fe44b440cb8896032c355843b00864b3a076c36d01421f7415e81a701f604d48eb8001022e0a343de87f108f62fe42aa847908b6194c08987e10e92162c003858f053208940c281f3305207ac3248211058203b436c85cd1e3e1d0487442c19e323dfc0598e4e84231b7c36a8f1b018239420f5c0070b1e08440e782c10816003c15881eb09aa1b548ca42c1830a16ac2e289bd03d61b7c36a8f1b20ca1d0463442119f16084415885ab001e102a0f9d1d7044a0a6400080a10fba1f843a4800709c61dc40f981dd0c9247ecba4428d81421f7415e81a723ae000407d8007069604d43de836d0b1e02843f087dd057a069c32980fb069604d41b587bd0f6e0d84089811723ae098c112837305665dcc15885ab0b7260a416086b51a2e0c3468383b7051a216497e82f515450b062c5800f23ae0004a6c97d306da5f641868d0701420edc42c92fd05ea0b0455142f5a7220bd21b9c11306e6044cab5434b8142044c0d391d70fc205b41a582252ad60dce3b98d00869702843ee82bd034e05b4077836102261f841a58773083e11b426c81728697069c0b681130e9255ac09781a702da145428585050ca6475c00080fb0b1609ec0aa821f12ce248c99d855b2a0e22ec1a5836d06e6299c52d86771ef202d48944373850a0c3c4678a1686c302843ee82bd0ca60a6415e831107a60d2e7ae8eef016a440a1a3cf131e221b4c78a42bd825a0af21a2c0a10fba156c3da8b15092e00043f1844a857b0d1415e80a1034e475c0008117068e0d2c63c936b1836131c60c434b834e0d1415e8d06868f02840d38345057a341c6118c21153d0d1605087dd034e475c00080fb0fc21d242c5827b000e132c2bc852d16ea0d14089927127e6004c27187310f8a156c4a284190c12382c2b1847b08964a4c68b43458f6e1432009c52d0c06004a15ec0a1057a2a8c0d382f581422a7c54a8a4f129a238c42d8c34858328ac54d8a41152209c428e8565061e12bc1db92e70b210af60898117034e475c00082bd26d6489c146cb6906da54649ff949d11162254966885b0582147417a828d27a2302451542f5861a1c5c1658d0f044a3f0a160ca4d27a2288a15ec0a11f3a044c08b87dd034e475c07d87e12efa0af491380010e92162c16082f50f8a4a342dd82b70e760d1423c847b0aaa14643be971f1f150d160508ca7089633846aa82c51b1d0bd60008749014247fc61487e30ee21df42258d01044a0902160c0990142103c28687830fc623542258a7d27222224438939315110af60508f9d022e475c00080990fba1f843a48849057a0b043e287e316d2112c2ca889510b60eeca6e8a54858314cc3a480070f6a4a342dd850d0e761e04be6871f00a61364037976b09e90af652a896915221cac51542a78ab233b2134c41b113d))) (q (ReplayFast.packedGroup 6 0xc197876d0efa032c3e38091000e5a1c019830d0162044c3ac982901e230a42c5855726fa475c00086d1014204145859369092a01e438182630262043c1238111097a1a9c6948a7c822301e43108de120c2401412c983c821f062c08889ec820b0004078977d04620214ab1830a8163156c06580130122000cb43832f0f8e1db401991d7000203c407d830d026a0dac1708113305208c437c849b0fc6340449b80a1012602c452d4033a3ae086c10f80332c4619ac2488113040211b4bc1810f09a900ce5fc91d7043e086c07880fb0b1600cc09a82e1022e044c2b0846d11f2335405a8cc7059a334a019cbf92ed216c40b1813101e2162c185811711f5000e04891d70026032c05083250fb6194c00196230209000e08981170ca60e8c3aa83250516061400080f101f609ec11881c90362055c18580030f6a47fc4a283a52ef9000e0008231074603c43aa830b2cfe201416886d104f6001c9f28009194e06a4382845b009a05f40198143000a10ac05f8f131d763a9c78885cf0005050e22d86d1018603146fe8d9d1b5a36bc6d58d9b028619640ac40338da231ec0d3803303c60304467912920ea05c485441e39bfa37d46f48e1302e305c493341a79da63abc74f8ed11dae050c32c824b02b317d43fd815882fb211c0be8dcf0186365a0bec0c5017e39f2048c0fb0026032c00380a10b464d1c089817d064a1f6c3c992ef1eda1b3411c8a3f09d259fc048417da68e168c0098007065e0a44b43876d0efa05f419f898b0a7505f608981170b46024450a84c90f4e0d0c5874091978a0244104415f84f233a45538a66821f02e405f80f79caa39ac1628e5c81db141c2678628816302c407b80ed1526295c54e95f7150d03de5118a19143e57dc51040ed8f0a03b4ab9846b11d229f4966815e81db2a244f883b502bd02c65588a5514562a14548878d2f39024e5518a61154a2a54512872d0ada09bc4724013814202c43ed80070196024c076810f00261d3407b927d26e2146c0d38aa3152a1cb40be41a7834e078c0f48d0683c70ee497588592a362a6a0d3c389178253ac44a885b077e09bc5169853144503de08b80a101621f6c00380cb01da043c009874d01e203ec2c587170ee257a40be80f706d60c14bbf8805245d05f68eb80a1154629845528a4f048a069a009d1d700021d3407880fb0b1609ec050852d16ea49f438b8113002605f409a836b01ee2a8c5308aa5149e069e0f18a2481ef475c07b8a6725a629a20becf9d0f460a2c3b1410f814202c43ed80ed0e9a03c404980fb0196162c00385a3073a4f8c08b8113021e069a076c093016203b40be41a7937e1bfc015417d814229845338a690f0a069c5348a6714621d140508a6103e6168c10184c30a4605f4403420381422984101838f10d5080e2b48bf12d721c5c33f955883e728c43a289390a4e2914a2288eb053e210a076c09301f6028405887db019603b45528a4303e62a7410185a314ae0cd48729406840702845528ab104f6475cb20878710b22a1c97e87232ece2a4a0f9c0a1263a2a92076c0fb04f602840768aa314820de495992d70a864bac42c853914aa2a6c97e8595096212f45488723150903b605080ed03cf1e2451d40ed8f0a03b446c92df25ba4e72076cbf102be1c5c55487891471024e05080b10fb6024c076830f253a29049ce8a4281db02845338a690f0a298407681a791aa297a076ca6914ce28c43a280a114c21e140be858111d24b340768bf082fb0e3c51840ed8e2e2aa2049c0a101621f6c06580070e9a024c1b5839d23ae03b4112817d03ce29a400380cb016202843ed809306d60e74076874d02fa475c112815503ce33a410f80f10b1609ec0f98a1b034e14b45ba840f03d6517452e41f397ce1e345f241eb8af203c458583fb2ac2106c61541e7a3ae028408c87f50e2e03dc5528a4f144a2a8c0f1c26f01422bb4b2c8a8b0ade2c2c53f40f783c62ac45168a570ad203da0f1d2d314562bb454881e316160506ad78a848233028408c8a9d152a2a6c9648a228233475c00080a102322a945278aa30f36050208cc51d03ce2ac408c8a5683cf614c51591df03c7225442d97e282fb475c10f8225000202840f181e7063205f20f3c1a714d1078e296857928da300434241a7948a1e3453391d70002297c0a0c94d10ea1c0a076c093073a475c000836b014202c43ed80cb01da0a2c08b811302820c645228a6114ce29a43c6886b0ad21e7c39687173052297a0a0c0a102fa05040f3417d93ea27e44f292c913f503b6049839d01da032c8eb84cb10c6545c4938961014202c43ed84fd15c61554283800104622b84bb4801509323b54367876281db024c1ce80b123ae00041188bf901d904464fc89f313de12244fd40ed81f6162c08b856109225b4c4344093814202c43ed874d01e203ec065858b04f6001c182830902265dfc02e811701da168c9f182a90686043c08885b509924ae42b08089004e00a4049815327e6012c48f937100f1054e3f48a9681271d3407893e30b6a1bc4264830506860aa4c16875904f6001c5a881e103c62c3c44d97ff0ee2343c11f82cb059239b47cb8f9b01263e4a088c0cb0dfe0f3c148410fb05a1d349f1830909b649f427e810f042606bc148410f84f64ae450a85e7041d03b68eb810f044a03b2087c58b0162) (q (ReplayFast.packedGroup 6 0x4029904d1baa0b1c7f2803f01a216b411a41db800246740608efe80d7093caca88250fee196c027806b095a131435141a9883601ca0d3c1d303270f8414c4191884257520c5c0011ed205f677f80b72339043e949940d021e2572065c001019646a20b8c7d5025620d20b4c0010e5a46820b1c0012a6902e60008a110a1e198c2f1869d2e8257042bd8b0102b22b7405c870b09c25bea0b0c001099e270c0a586630b85057e13d85c281db1424076414f84ae19d42618b5282870004aa8404b8002012c11a82371602042437c87cd0272050cb8a849b0fca0c5457741439602021c51f980e8213000411a804b0212053c1508143155e07e45098b1101161f6c9718760828700040a78143046a08dc580804b1afa04240af835306a21f6c62c8509022a15820afc00129361f6a0a7c001046a012c084814f03f20d240b0414f8002050c6be8235029e022c3d0414f8002053c11b804b02124bbc3ed414f8002007411a814f02be000411a81fb009604240b0c7db137204f20afc001046a00740a7817b009619a40008237052206dc11a80872e2a0614368861f02b702dc151414f86922b540fd4143800208d48a58c9702860d241708bd482870004084804b046a08dc6be81590fb65b345808fd718160004b668c590a26325c115829103a2452c580861f17ba043c49280012c2e003c20383c082131f4400082372dee35f411a87c70fa61be43808291028608ac192810922961d6c0ac814f0a96155c24580bb2e2905662a6855902021f2a0a7c0012dee1d6c11a8d7d022a2b740608cb282132c042488a0f2c9e2f540808fd70ac215ec0a7813d02b20074007945f03fa50942d4840900020f8c0848f0282b300045ea8a0f02960ad461985ab002a0034043840d101e0f9c1e08924829f000406894b91865050e0008235160235f464b8b650922043408a94c90f8649f208cc52d01c1045e0e496c6822715a49ff4111a222475488b410f8a06509a084ce8d059a39da082d04523260b248ad40f7803a2c043e58a0302121582075c6630d2d036e0008c9681af035c71e91ab084e46c206bc0d71c7610a48d640d7884a14f2065d119042a3c0a05cc57b08ed02c637d86f12db2226a01bc01b012209840589809158a28540c280b9180e1ec41f0801b0002401c477803711b502e6048801b2ca2003c5628001056e0ad41cb867b0f62006a058ca110e1a15f4c04890c814324140b0409190da006c050801b0096198c130857b07c2000404840a186a62c42048d5c12e8221fa025c3e1007708dc000c3d90001004e0209650800f14b42434003936a273a000caab0196004c001832b064e1dcc00091d7000e0ce419d803b0dfe070c089814e807700048eb800706760ce4009800306561dcc08987a7026208a40b940078002475c048801300060c9c0c2832b0ee61d64003811702260284058804b0b6a3c7411498090362064401d860d02b6367c7668e9f1e6e3b42025c0fb0006004c195876d0efa00048eb81170ee6044c05080b1054e162c065832701720d0c06d85b30b56024413d80070ce21bc495c815301ae012c8fd8c5306460f0c05580eb04ce09e40af8b9081d708fc4e5827504d5036e13d82b509e20074007850d1321012e13d81db258e012c06d82f118a6134c0c140db81f6162c95c83c3276a259ca1f40d784f608a4b2881730e32002c00683c3015502e61af87a70c32156c11498090362082442784770d3902c62c5833f26ba142c47c977f170623dc10a85208143044c08b800123ae004c001832b0ee60c9c2c581cf0386028419f829326b90286058801300060c9c0db81c3039e032c37c80010dfe044c08b91d701220cac3b9877d0eda03ec2c580a1054e08345d080db029e0ea41a18277017253c473a9464817324945d1872d097a2eda058c01300060c9c0db81c3039e032c37c80010dfe045c8eb809106561dcc3be87c701f609ec00380a108f61eb4580845128be08345d080db075260c40b4827714561cb45bd8bb081272c045ee8c6a8003004c001832b01961f1c19380010b460a2c1d380930efa1db42c584d101d6517c8f593690e35024e08980030196004c19587c70b460e9c3b983270562024c0e480330bad024e2d180030562044c065801306561f1c193828b01221dcc3be876d000e024c10f81b102aa02e40b985a30562044c1d380fb04f626a405885550112035a05cc3a71f3e00cc0c940b1822e168c1d3828b0162028449b80c52c7e37f45d140b18516168c68380330231024e2c581db08da135405c80bf01ee23e41c040918026000c1958773155100ce1c4932f1701000e05880cb002602440019687065e1f1c3b6877d01e203ec186858b00662aa4089811701260dacbbf850d0a32201447c830b00ba058c05585a7001a5e0c3428cd509aa030467740938126041468384b114b904169758a9d15122bb451140938142024a019c0cb002602440019687065e1f1c3b6877d0066475c18680a1021e0414049c2470125043e078858b04f660a406f81eb16e90416065809123ae2c2c058801300060cbc3b6877d01e203ec186858b020a0dacbbf81170a1a14642aa8805061655940b141058446341c25e8a5a816302c4065801300060cbc3e380912d6e1a1402091d7044a1db42c580f10efa155c9be800f2fda166418540b18026) (ReplayFast.packedGroup 6 0x5f221c7c00123c10e26000976287070004b9643818002570a1bcc0012d990dce000971086c30004ae741978002065a1afc00112c90d7600095c086b700046be43598002571a1aac0012a850d4e000954086a300049fa434b800253ea1a2c0011aa10d0e000949a867f00041eb433b8002250a19cc001116d0cd60008ea286530004800430b800233f2182c00119690c0e0008cb285fb000468842f980023bf217ac00123410bce000918e85e300048c942e980023bda171c00121150b6e000915c859700048c542c58002443a160c0011ec90afe0008d7e857b00048cf42b7800238da158c00123490a9e0008f00854700047c742a1800233ea14fc001201d0a660008e8c852f00048224235800208d2149c0011bb90a360008fac8513000468f42818002451213bc0011a6d09d6000910c84d700046bb42618002463212bc0012285092e0008fe2848f000464a4245800235ca08dc00102350906000835a847f00041ac423b800238b211bc001233508ce0008e32846300048b0422f8002459a115c001222108a6000908c844b000477d42238002369210fc0012091086e0008e30842b000483e4213800237b2108c00122bd083e0008ec8841b00047044209800239820ffc00106b907ee00090cc83f300048374143800237ea09bc0011b75032e00090fc8143000477440958002387a01bc00122b5006e000801b028600dc08081f907be0f348088095022a032c94b855103fe0114c04813723ce028407b80e08143045423e8a11128257ec05082028197011406880e1052e10b204ac0010202602408d84610af615e4c2385b714fa025400088c3019507e6000801b04c22b14aaa4037800208cc01b83cd1735050e000801b012260241ef83e10286098456283e88287000401c823303f207ec5ed8a0081230f7c1f0801b012202e40a14203807200047f58efa83ff000433941fb83f22bfc000901101961ca415f82151db507e6000800d001e0114119901103fe16e415b8ffd042a5cf205cc001032e02e45b241f383b61b2a032c41d00c9078e22896ca83b71134a7141c1800212d405d87ec8353000428741a581fe4cea0cfc41d0a32018430541998df25e420c4c00120920004bad416580020dac1aa838c82bb06643fc415b928a1f6a045c04d0d7e022a084c0010465022e0288001168201d6000805318d608ca028c0012e89013600087cd0f4a00e4045804d00a21f1c3e782370da25c1c37c81a9000201d40848dbb1c6202dc6d2410980020a440d289971036221c0848f6b1eca10a45de41098002042405d919e82130a444cb8813112e195c2f986b1013e1aba028c7c70116014402b81092b4a056a028c00100a2013479a8001211a02dc75141098b1256d4adb87550b4e16cc304815d18b2152c2ab810916660bbc17c817b24721cca084c00100ae5844bf58d1d02110576000805705fa0ba4179819702f6324c4ae873282b70004ada92571eda08ba028c00102ba08dc0008165009a1e9436880390df206240288f6b02b6467a028c0010cae01447b2954d1cc106260008f2900a2413a0aec03b00021c040268075031a412479480b71d1901d60008f67233602dc77e404d8002013437c8236809b000411b8001009a022c03a87c70e0208d404381590382000400d880d03125af49f28328809b022c368803b033e01d40268001007208d40ac815d038356ac9f296fc82bb00048009093211a078c75140758f9e0a42026c00100ea067c01d87a50da200e438081f303b601340ae90491bba412c21481c082bb07a400086570d02096416788ad1026225c0ae84a7010a46320f9c001209e467c8d292631c6d076e0008075033e1e943688039046a31ac24081a903b6204c44b81e902ba467c93191a482bb195c0ae41e9800238dc7188da503c7195caa641db8002174cbd295811b4906a60008c6480eb00040cf803b01161f3401c80530352412482780750e02108482581c189ae229a0d4c00100a6067c3d286d1007206a48cf86570bee08d477d8c6b2f4a120440988970d5d06a600080530036022c3e6823518d601d444985492c22571203ac07527aa053a0cfc6f9007505762fb86ae82b31e4cb114109a2960b8c64b405180a25cca083c1a90939022e0008237046a0a2c58086f90116126c24b8a13010e3934c07408b80021f3411b828b0f8e042411a8b010b12022c0568a1302ba041c3c98fd729c1022e00087cd046e0a2c3e38109046a2c040c2858902b207ec58881f929c2022c7eb415980025c5411b87cd0c3e1f1c37c8109046a2c042c486d10f264bbc0ac8fd729c234740fe80150306056a0c5c001291201e414581c5119a08d20c3c7bd02761f620bec035271d00e60008039030e445201cc3e10002076c71a800102fa3da40cf8039039e078a01cc0010072062c8d3419f800200e48d381c503171be414c417d800205f20c3d19d01863bfa01cc001233a00e477f818b0186030488a8e35038a0104b4b40398002062c82686a1233a076c71a805303d2061c01d83e12f52073c0f5822b1fca468c8f080390b9a17cc9c7881b110e188c210842300ea010c8cc4187800241340f99115033e061c8d181c1212107ce0008185209a07ac8d1818d212256ac92b82e905c608d403c9685236a5da20f5c3e10e020a620f4c0010316076c71a81e3a2c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4723412380e61f3409584a30316048c10c828b03da0404257890282471f34039818b0256128c94981230b0a2f6408084c915ba12beb9c81fe8317156c3cb885c80e704ac03984a32526048c02d81070b0a128c02687d10f9a04ac2c681390316035a251c6f9240901ce02d81070f9a1c0c35c86bd02125b74100841b0826003403981728703104c29782870875016e3e884e300b60e040e681c702e50e062f0864f2dda17f424e405b80b604ac35b86b90bc2051c1c084a32b1d0e06083805b0dee042202dc01b095e021c2f081470f9a161409c80a7301e106c02d85550ab615743368bf90b3a1464a57897f0b861c441c044af89c617843e881070212071c32795650aba12ba271c6f50826125c2ae8645095f220c08d41078df6041a0f8c6bd204d035e00d83ab03e2035a083c6ff020e006c09c858d0fa204ac0d480e71875041e09581072c920b96172804c8923006c61d42e5a52609420b8c7370b7d041e0b8868f02561bfc3788313020e01042ba82e52406525ca12805308aa254c19d42e580e64f7c20d849c820f1bfc0d486f102e21a24083800d007e13241004107820e014c09c8c56820f480c08341718dfe1bc42cd831302e2124417d4171862604ac2c285e7008205c434e8363279a0b9495c44918cc607f45c1800d003a4a821aac7c70e6d02e605c854d0ab2154c2af835d06aa1a1cc04887f03510f16c04803a86bb1bfc1aad41f017360242c086ff025615fc17d80b90a2222ca05cc58105f622cc09585810bca1a1c37f83130afe0bec3e3849101721df43b9896d0df60d54271816306ba1bc4239892f033e03dc00d857f09220f1402380e107ea013421484af09d11606c048235160237ca2bfc35d0076138c3f4457d89c21cea2b6c533170d159600d87da899b132c266928e8ac7006cadf435b86b62b7411a432b953628ac551832b1561150e00d86828a83006c14882188a7f10fc026453d91ce0eb227dc7670eda25b42f684f089e71134276d4250099119613789468723184c3a04317821206a42f38694824b1ef413a404d862e013427681250b1a29e41b687c902562afa18bc139024b0134276846514f20db418b87c714e901360268465024a28741ba813914e213ec53b412593a20494232804d072229c43e48a7509e628721c8c04d11561192026ca33009a04962768a78809b119402683910a7a29b42328a77024a01343ac8a471eda0a1404e8adf0d42123229ec125009a160c5388575023a1d645238abf12261e4c7b68101073e090422686690a7d013653b8465009a049209ec67700710496092853d027a274229ec7c90ee9049609287c914e9049653b8a7108ca049450e413d94ee287453884c708ca0a1432986d127222254447885b117e4f445238f6d0d421ba491d813d0ce229ac2498df289db287423284ed0a7214f2276c46509da04e486f89d089db11942768a708a730c541b644ed86fa49dc98f827109da14e4a18453f8d8658e2195c565065514f65388a7725922872195c37d0a3a09bca18431794ee0c5c026432184de1e7218bc58314e10b6600d948b0fc104f609e801b02721f741d1826106de28720f2c01b2bd904f6523801b01e2162c09c839d04d61f743f083931eda2bc4910408b8036241a026c01b0a7a04f429e8a71009a0b6453c404d8a7a1d640268a330746022c117831b0e4e4d0c5ce801b0eb25e6c137836f10a200dcb2c8275108a0cbc0f2828a845f006c3f0408b8eb21c9c04587830f264b045f5408b80364f943f082390df2022a026c01b062e0b443ac832105be2fac1cb832b0e4e08bc3f095012cfe013229ec13913a114ee07d858b27ca580c32945278036299a290c01b065e48da162c22b041a1094162451180361e4c3ed432d803605dc0bc832c832f006c1e28196823313c406d81190dd90ce627283388a1f03ec4c6450d803615ec2204509803604f227fc01b14c1119600d8a5882bb11940ae431180360c4227dc5692ddd0c9e00d832687c3076c95b875c82bb013c0ae42d384f6005400694b9067508562ae811a8277488411a409185ae0b4c10a401b80360242088c5a92f15006e09d83e100350006000811084a3000412843e980020fa2082c001020913e60008f4a89eb0004aec422d800208b222fc00108bd13c6000887689d300043ad44e380025d0222cc00108b1136e000861e89b30004af744d780021d3a1b1c00106c50f2600083c88823000420844d580021692269c0011a71132600096e888c3000423044c180024a5a25bc0012e6d12d60009714877b00041de44af80021a32250c0010969127e0008666891700042f742fb80020bea176c00105d9121e0009554890b00045754481800224b223fc001102111f600096f688db0004494446b80021bba220c0012b890f1600083c488570004760441f800224ea189c00106251026000844087f700045b5433780020cda1f8c001230d0fbe00089ac87cf000436443e38002183a1efc001188d0f760009672821700040854021800200821edc00129cd0f660008c4c833b00040ce424d800209321ebc00117290f56000974e87a700044d043d180024c0a1e7c0012d810f3600091e68787000486a43c1800227fa1dcc00115690ede0008bcc876b000435943a980024bd21d3c0010f810e960008dea872f00044dc43938002) (q (ReplayFast.packedGroup 6 0x449a035c52d1052254a014c209012600a43808250805300a40359809046901ae0498291030a00a401c82090da22c0407e86f909b6044410b806b03d1044614c80c1052503f60c281af038e00aa035c7010df200ac17c82250852120c02694252d0900b610d820f058100a607e8029099607042f280932c7a2fb4603869708e60fd4201865f009a00b4aea806b022208f45b981d10426054c08083fa847b08f4035402d80520704b1e84030bca03f4016806b94021282016c029038258f41fa804d080611cc2f28c1717da03f4049823d16e601ac016802f054508f6500823c822301345058111047b0d4c21484b681fb17940e080ea805307042f280fd251e102c202800d0052011c239847117e601aa105c20f03f31314160406b809a024c1a984a108522fb441788af096e5f1c08884f510ce13640c2823d00d607e4105833480d701ac163828c847b0a7c035832884270c14144820b0615083e05d80b3044908260f2809281fb17940e0820908e6083c07580fc841f155c2a8855f17e903f60e08209012603f42cf820e81fb0fe407f80fd0b5e08f41ca822f2fb60a52107d80907b21fa2104d63d03831bfc049414f898a08aa062c285050502fe143803a805700ac049c093017e08ac060820e817f031405f82248127083410d80c3044500ae37c86ff007200ac3e68314805700ac1488039012610841ee802b052200e40a780c1066a030415380c105f2229c10484bd04b22c920a7c2910da208a415e82370b8e2ef4a9088a303f620542a082cf043d024e01582d704c601340a7821b04520af4c1e85c513ea0964b90402b84a21b44145835d005601349498093001a1bfc01c847d09020f0c214860e81274a4ca209397009500ae128828b06ba0b5c0e080850126232c29583fd015a5df495f812d101e1bfc11a81c30055024ea068213001600341ff80ab0826266c049869d0469084ea06972f081a17a402541c184a20a2c1ae8213281a070416e847d096a02ec05b822285bb21f4b9741c183820d4a109c421119614ac95f86ff00721be4368821309060b7218ac6f906290b5e186870104a20b5c148980903b90b7610d8229057a08dc5de85c7114254841d981fb2b3631ac16042d78e02184437f80390df20944368828b05ba053c15e8237079e171c114821b044a02cc160808507b60b5c3bb8287043d053e210814f098612b42bd936b16b10b7616e83dd84660adc10d88a708c6088a16ec2dd0452030419a42dd85ba08dc06082f885bb013c4ee88a111460ecc40a87ab05ba0b3c10483dd0a82087a104c0bb01820ba404282088c231f3437c86ff00720c5602d86d1027202b4109831509060b0218ac05b0b7a0c543f2448381760304104421384260adc10d8483026d183e0f482928c1b5c3c2f8c03b0bc6172a2f7d0ed094506362fa818d29c917662c484a28baf08bc3a484a28bab25242b242db8aba19dc293423185b6084421182308ba71f2429e410f821e094621f825100991746213804c8b9f132c99a45cb80765abc0d4406d80da0132297c22708f111be268899088831a8455e42e581722c2a0fec4e10f01066e209804c82b70b3417a412381721a42083c6790071039e297804c81af07dc0fa846e80eb2c2c039828b0c86042406b968500ea077a06bc08705160c4c585876d0af602ac056844100be31d4a5f407382724bcc056405b8fa2016c073812b0b1a04e4248405b80b6041c11a405b8aea041c02d80730272035cb2480530336315c0ad40d780e604e4b2593df02564a4c0268123027201cc02d87d1028e041c3e685850b1a20dcb2580d702021324337859d03fa1c0c35e86b712b217ac41e41fd82560a2c373415b8df20422091c07300b6041c0918291038a5924083805b00e604ac0918291038a0b92091c703147e0422039c07300b6041c09187030d7204240b98b1303fa104ca444073827201ca00dc01b02b5059600d81648007006c0014033803600ca124c01b04910a0e00d82828b93006c3b042d580360b5226ac01b09a908e600d82388b8b006cb0d45c180364202245c01b091516fe00d87628957006c255436580360d921b4c01b06d1110600d84408ae3006c2b8429b80360a6a2dec01b15dd16e600d87f48b6f006c948438d80360e321d2c01b074916d600d98008b53006cb8345a5803630ba2d1c01b2b59168600d95b88b3f006c64d435980360d62148c01b0521166e00d8c188b33006c5c74595803629722c9c01b14bd160600d8c268aff006c60f455d8036296a2a6c01b14c9150e00d8a308a7b006c53444e9803627aa271c01b14890cbe00d832e895f006c3ec44a380361f721e3c01b0fbd0eae00d83aa875b006c5cc438180362e42134c01b143507b600d8ac28317006c4e7407980360eb2039c05b020e048c38186b900e6051c03c815702aa062c24c826912ad062e00d818b00e6016c08381230e061af40a380791356133c0ab892f02aa1ae43e887cd025616142ae8455091e07b439b8935075a08fc1f787110702167428c438180360154030880883db006c0a38c7320421394912853d0799062e03c815700b601cc0a3812b24ba2544a4b80dd099101e602d838100360134091805b0fa21f340958079031607b430e9761183a0c5454341ed80361f340958543000a172418a83c683171f342a18e111b82) (ReplayFast.packedGroup 6 0xb5c380847901720f8c19483a505ae11e40d1823501720a2ca0f85b30b62169c1f282010afa169c023856d0e9616c413d811900ae009c26880d1019e0d1428c80618526254c1fe40578b4e15b43a585b3083a182c02b836700c20d640f783fd00990f9623c8015003a114439f83e4874b0b5c23c81a3046a02e414587e3025616cc2d885a7286a159426a92ef0ea61f141008485074a005400e857707c90ca637c82d7825616cc2d3827b05ae116400486010c06159423c803b017e02e4b8f804905320ca41fe857708f612142a784510a322644473807915960f32194c253009a0fd40e483dd14e50b5e31780bf817e11e2161d17d05861b5c88142a79ef63ddc3698f7884bf38940598f5c849f1a4c1fe422393521262061c6d1032502f614282730b3102de1b684c5096612fc2638483026e030c05e80b704461b5436c824f1e32069c769424f8842093c0c98ed1195632b42ed864b04be2e9c09c831c849f06141538ed1060a0ca40e68ecd0352093c74342a7830a07940dc821d03a63aa475e85f72479088e05b82a681870db42418137097e088c73480c31eae064c0f281c5030a074c7988f810dbe17347c28741043a215a111c36d090604dc36e86d50db2088c7bf8f5503a607aa111c36d0db21b742628483026e12fc111819309f1088e0c282231ea60c140e683291e9e06a4793824f81d6040a111c18506da07940dc81c5043a074c42b8f2d1cce3cec12781be826f088c05b8136859f0b5c16744b58516267c379924c895b0ff4255c29300991286262826a89371b440f243df86620f7a246c253045d1206282851507e911f61f880d888eb0bc48fd804c88e708840e6845888d33db406c4463ab1e125a03bd1fb00ed11662c7870306d90ab62a282ac853b0c9414e444786e60db2221c315084510fe32a819b2d2e01c424c855523f508562a48214887b066ca2a41c18fc60704348443b850e45c4b879504887334fc65580b7199110de178806d07dd10be1fe80e686ff1134205414f96160db2089c36d06e6109a06cc4e30226293c06c836d029e294c3e38a5510de295a0a7c113149e2954b6a889510b6138c18d92a7077d044e06c836d09c6163409c85390256273452b8a490f92147a06cca5501b2053c3e48112829f10e4271843714920a142178a5706fe1e14af58a4b304a1134350849b092e02140a7819a886f138c1428a5706fe24c2217ca57027227341bf84e3050a57ac44c8a4b159a1a8425f84c509e629221bfc4e306fe10e206cc4e3149e10bc2b48a2f2dde03649d18a5681b3138c08987c901b2293c01c8569227210da21cc1391399044e2718a530636044c5278a5309c604e4a6640d98cee292427187550f92293c2b496ef27fe0dac186831913d24aac28687c9149e162448480d91182293426580dd12a614240f191ff27d510de3e48a4f0ad21d542c484e312121b443388439099614b42bc970d29ae1bac9ff949d061a0c6444589e9259a4aac927893f0676502c21b44398ce21f245278aa7149910de01388e72b2d10d62f483fc8867151c2ac811a8863064c0d4442f949e10bc1b6830f27fe15a452a442f94aa10bc52987c70f12295a217ca4f06422862214c7c706d9109e0cd83f4884b0a2c1b6442385260fd2210c19b0939105e265806a882b094c209c19b009910461298518881b0134b1083ee85ef0bdc38882b4813f09bc04f848c8817066c24c40d78692035a058c019016108e611c822e88133dd429f44078b0a173a011c02309f51016095850c830f061c2db40db8822036a1b2c36508d905860b0845883c715ec0f140f789a203da003c74d000d0bee07f808e804b008c01242998a8e0a62176c2fb05d9100e210853487ff108420243fd8842102a1fcc421080d0fde2108650809b110c02643f5887601321f7c43d00990f761fa804c87b30fe402643cf886a01321e1c43100990ece217804c872b191402643738c820132037c06f00990da631a804c86bb18b4026435387ee013219bc3ff00990cd631c804c865318fc02643158c620132185c43300990c1621c804c860310dc02642f98a560132178c41700990a4e20a804c84a714cc02642338b1227f20f7c52d08d10676ad093868287102419b4133846600a41118133043a08841068293033a257c2e6881b110e208c3ac822e8267088c1198029028602040f78227041a04cc3d284a283df08cc14981a90286064c11180350cb602040148185271e204c9438dff03de04dc129808504750b9e01c82350da6071c119420987e208241cf91d285bb1b44117417f8c8e0132031c06302fd04ee4cf813a85af0b5c6d380b71b790b5e05d80c11cc50b3e7b78f05016638f2079c0f306750b1e1809085218244f45bb916a85871b8c36a9108855b154c08d42a38b121d4c28c41898312092a14fc2e72df10a662aa84cd08e90a567778eed084a368a07ec43f009a0a5414c80fd1c1d0a6621184291c190a5621f804d224e38442129122851b142c9ed428981660d1a141c1c50051096e7868da91e2210fc2e8425985e20a5c1618256847b06c4114c773065d08963a88041003a0ab408b899883fb15b40fe965e842f17240a942138f0208ba107c37307dd082608081fe83d30b0415e825b0451054e0a984ab06d1070605c91be82a7111c9b64111928a128a07ed121084e))) (q (ReplayFast.packedGroup 6 0x454bbf80fb0b1602c405f80ab01220f6c05085011cea10640cd812304a21e040238434824737c40f5863d061224bc4a28032814300a405082510e0207ac0bf877906da128428c40a1808e0384268851904a615b41fc869326d502463a4874b0e8e1d348e9818307b602840488543265e290a05fc0b10ef61db43be802900ba52fca5c977f0b16094402380e109a21464055819b017e053c1fc40bf892a066c1c7824f07f102c602e94bf297204e4bbf807b045d028605080c1042101ee014827b0e020a2c12880ab050e0cbc0238b0b135222c4278407786da31e426389a280eb31c42b8921a80d70a2c0ab803a80bb0374bbf827b01be03ec26581150b1601d403587c701621d241b6801501120d7c5ba8fd723fe05ac03b8993128a0a4cbf7805c80ef01d4035858b01f65dfc05880891fae1e443a48b75010e00543e3836d0a5a09ec08a9419062e08d40f2819302ae07144a28077052501d609c822f01ba5dfc13d80df135203ec26581150272162c03a807b05da021c46682ff017d01ee03a80dd2efe037c08a813900f6159205fc0870ffe14441e4407b84f626a426580fb0b1601ec04388cd0ffe0bfc1e8407b87e201ec97f842d0876549414580bf166901ee28182f900f61f1462c80bf8de2042203dc0d923fe01ec2f080bf0b820cbc11840bf8bce042414183e680f71ed43c785030a0209ec3428a0100360a2c4c393e9204e15c463881b3052a05bca96407581ba5dfc13d80df135203ec26581150272162c26e807505da602414381a302ae0424348856500f65aec7eb88790526006a03ac0870ffe16b42888829047e585c2b2406b84f603ec265811502725dfc2c5852d09460554afd80bf1326048c05c807508760bb404387ff06ae01aa0aad77f0272037413d80fb01be128c29684cb0b161cc439787730ece20a420b880f01120bb47eb8a110d0a0a2c084879912d62d441a840bfaefe04e408a80dd04f603ec06f84a31352132c2c588b100f602fc17680870ffe4f24035810b8eda05ea05fc8b12efe04e406e827b01be128c29689a90996162c14398090346055c12193e12d7622f405f8087021225d40fe81c9012502fe13d84cb12a601ac036876d03bd01ee4ca808905da53bc0d1810880bb01ec086977f0b1613142bc84cb00ee005402e87ff016215c463882c6816309ec265874900d501de13d8953098a1b4409c858b021a037c265977f0112028c7eb87b3045e2dd429681670b4e01dca5796bb04a101de02b80b10246019425181190bb213743a583dd01be0374265827b00d620a42d681e32fde1e4c3db91ff01b2086c1ed81fb06660a02032c0bf0b4e015c0588123023213742d881550dda1a5c06f81390f9204342038ae5000e089c110870703920a74245400780ae02c409181190f9202fc086840715ca16142d885a70d2e1374238827b00ca001c03b81f5021606a404282fa80ef1d2c2658953082e07cc0cf406580ae02c409181190f9202fc086840715ca16142d384dd0b621bb43a5869707ba037c265827b064e01dc0ba8953082e239c032415580ae02c409181190e9616c42d38697017e037c2d9827b0bfa253c3bd870702aa1f24912810d080e2b941b288e702eb07d4218415580ae037c2d980b10246046413d85b1129e1c1c3bd8471017e176425181550f260fea0aac10d1fad046605884dd07ba02fc06f80dd0996015c13d836d0b6a08bc25781390ea6043420384c50f6a1e4c3db91ff02320fdca578155039607541038c710352086c34d808711cd0556a7685712c1647c42334119898a067cbf781190eae15c4638917b22d6185c16a41198c12181c39e80f502ea0bbc2e08eef015a097a058c0bf01be15dc02b827b1a3257cc9da92ff12a6140c08c822f0162015a08cc5b302ee0cb40bc870708bd02c62d980b0817f015c2d994ff0ede13849da827b0aee11dc2a780570b6653fc4a984cb0e96137c8fd825080af16cc2d380570e7615dca0f847909c2046a02bc05708f1018620f918080af046403085fd0b6602fc13d85b1129e17ec1b4805706da169c2bd803b03a2074c014941f046a37cc08d8bf9098a07d42aa854f008e0ff44a984dd10522e342b88466823301842fc85b3017e09ec2d8894f06d2015c1b685a730120a640e381cb02aa0b0c1fe941f1be615c4243854f08a2137447394ae80c30464c0480bf02aa0a642bd847b26d6153c16b806082cb264428440618af6602423d84510a9e507c24380bf02aa0a6402b85a704f608bc25781990ea6059422c81af00c105962bd941f00ae08bc09c84af08f6114424380bf02aa0a642d9827b0c06061c151807311ce582c0b982cf23a608640b242d78b62169c3a5856d0dda070c0e4810902e65df441485ac856b11bc013419981ce14a41fe41198af602fc02b85a704f60ad408c874b033216143e48531283e11ec9b5811b07ca15543658060833302fc08c82b50e9615ec02b85a704f6507c23d936b02360f942aa854f0a12011c4b3856d1eb2018208cc057045e161405f82b50af6015c2d985a704f6507c01d823508f64dac08d855508a22fe402382d7095e1d4c030819902323d6216bc42f0a5a14a411742b58b6605d43028459036e117a05fc057032602fa0f7c04707ee0f3ca5783dd2f29018602385a70c16067c030411991ce033c15a83cc80af) (q (ReplayFast.packedGroup 6 0x4341eb805900aa0324284851901ee012c2278166809714642b0834d0f7e012a03ac0490bda0ebc0a3833b00ea0ff44a997ef07ca089c04940a9825a05c2011c0230466128a03ac0490bda0ebc0a3833b07ba5e540b78075044e1a2c07082d30151057e3878972815301242f683af028e0cec1ee979502e605c40af80a9040a10520b8c1310045057e4d8822e81c317b4266814706020f0c07080c902661462064c58b019103864b685a30a3101d602485ed075e051c19d83dd2f2a05bc1b680e105a60a1c2668df300ae057c9b587e30a9e113c0b881c5039a06cc1e1822500ea25b4180851882e30db40708177038e05fc0ca810902e248842b882c282ef0db4946977d016e00140bac289054d05be1ee97390bda01241d78287028e0a2c095869116160e5408484591be6057c3f186690a9e059c38a91ed06aa15b43b9958b1502077a0afc05708f6113c0af416d874203620b5c39701b1059e4b685d482b30424043817282ab131430d9126829f14640a6c96d026725242574115873e0362088c6f506d903262c2850880971c3cb0640318f6a2b94804401d803a1454025812301b201ec01883cd093100c607d807b022a03240a5804b003a03c406785150a16162ca5482b9292a48d44b38047008a00fc01885ab029a0444285835b0265053628a850506da172c1f784c500fa0d94103825b01661022099c03b08da0a2c1934123803a04b4198804b003a14540648bf909310446378849c8193044406c81390191044600e80f101f60d42064c3310096007407780f104f65d54ab0896712a6011c022803f05da06a411a819304a209ec2ed81110cba17e440b815f01924b92088c5db045e18cc08881228097012c09982ed022a04cc0a6801d0a0a053c21d842d0515053e022979482670074096814d032603dc025801d01de1454285850501f6162c08a8133007e069c0e297ef046a0fd42f292ba826703dc09c8132829b00740968050809700740778c6b0067007428580fb01ee26542c581150ac203bc28a85050096053c01988b10e1605540b9803b0df6178c0a687350ee607820aac03f00e25fbc1ca83f48067053c025801d019e03c428580fb01ee26542c581150ac20ae40a580ef0a2e14542828155007e264403897ef072a12040ac803b02f61bc454b85e5037a182c0fa8945006609620acc1c9055e1e042b8415580960f5a0a7c04b003a142c07d80f7132a162c08a8561027203bc225869b029e055434f8e0e82ab0454282803f00e2055401d94192f29055628b850503920734109414f8cd6128c2f8860d0f6a0edc23981728097007428580fb01ee26542c581150ac219ac0a5813901de012c1b6844b0326053c458870b045e128c4a7838909021ffc105800d2fde086a0a7c1930272145c282822f271604ce225802c8097007407780f701f6142c4ca858b022a158409980cf01e20ae437f870100960a2c0a6832702f5053600e88b109021954128404b8a162334025800d116200a4bf7848082671414022821930122844a82979481ef007407880cf0a1603ec2c580f7029a04e4096813312ce011c0b6803106a215ec46682ff2c0e128a099c1e30572069207bc07b00a2007403d80fb017e04e42bd85170a2a142c282858b01ee064c099821d25724cec251814f0f6a02dc016803f04f626420a7c22f0a16162c3f4812323fa4a344b3894f007e0942099c57b003a145c28a850b0a0a03ec2c584790fc6011c0f1823f13221ffc0a3823481ef15ec00e85170a2a142c28280fb0b161bfc0e0847903c608fc02387ff1322051c17640bf83ca1bfc05c84788123051c2d7823480f704b400ed77f004600fc02996972fde00740e497a9035200ec03d85ad0de20344048819b077a028203dd77f004600fcb4b801d039202fc02997ef027203ec2c581a90b5a1344068807b04a61db428c83c3029d02ae00082370db60af203dc087078e31c405597ba803b02fc03d801c817f5dfc0118053007e5fbcb4b8139072a05fc117407baefe008c029803f2fde5a5c02e8115027203ec2c58149036606e40d4803b010e16b407b96a901a208fc2888795017e094c571896a803b5dfc0118053007e5fbcb4b805d0272162c03d81472e72071400e80910146066c9e6813302ae2c2ca0683f503e2094c2e189110ac904ce08a8181093d007602e807b00465dfc01f80532fde04e4c09801d09a21234099819b2ef904ce0a385d7132101ee2c5977f022a008c01f80532d2e076409997ef00ba04e407d827b3026053c03d977c829f5dfc0118053007e5fbc09c977d033612341fa407b807e26a41e184d101a2053c11a871d08e201ea0a7c0bf047e0282099c2ed0516021c2d681812ef9042e3b3810a824717bc11740b186e61052055c511047d02865fc846281230174a5f94b9292101ee11784a304a621e2011c05d297e52e413d811502725dfc07d858b0122091c11d8093015602c42b08e75292a124c22982b70436008c1b68c790daa11ac26380391be22e94abd839a804752fca5c80ab0b161c0403d82510142011c01180e0816300a42ad80b10df21c04585849704a2066c02383f88163156c2c5836d032602fc09180b109461ed415b412385ce08d415b81c7092a37cc08740bf82b2128a058c247026608bc2518779295e176c4a2409181260174a5f94b904f6) (ReplayFast.packedGroup 6 0x25e2100c6d1182d07fe1988bf883fb1b44b2e41fb8da254520fcc6d12d3107deab2836c83eb0d2c06c41f3868603620f8c7d106d907b69a380d883d70cfc06c41e5a60a03620f0c3310fd5077e1988a0883b31e5406c41cd869e03620e0c79301b106fe344836c837b1f341b641b18e020db20d2c6f106d9068e321836c83430cc4100419f8da21b1a0cec68f06d9065637e836c83271bec1b6418f848203620c1c1ff01b1040608080d883030d2406c417b855603620bcc331056505de15480d882eb1b4425741718da2128a0b7c3310755059e198834082cb0e7406c415f8b1257fa0acd27528a5006600c814d23f5053e1938311012a01a4a7984e913f21e244f3414ba95e19320a4c255037d04ce1c3837104d1035e06b89988257040411641298d22012208bc0050a5d03de0fb80d881db17e44cf40dd8b764a342fc826d133e037423c40e582c620d426b40e181ce0fba024c04908f103760028234819f0f1423c40bd84a6110a012c6fb004a4b6a05ac1f501b102ae1ec853e810734fc6a186d91a8d01ce2bd8be10769009605c8048802304e400880990eba0c72008c36d004a131409c800500e6020c00c8149003e00440a580a72fde3d0c7328f2b1ef63ce46248dbe80e717942ef8073054d020e1b68025098a04e42c280b30156017e2bd875d0e7a1134283805f0832029c2e180ff03c624ac3c7808302a60982059c57b0d1612a2055c139015a0db40fc8024812f47ecbf74025827216141b6845b000a0f64073835309e602b405b802503520c4c01d869b0cc6053404b8f511ef636fc36d83051eed025e05680310d3600140448e0f1d9e408c18291fb00fe00d48938071012e17340c2968a811309cc05e8285011100c669f8ccf016a32f2012c27b000a00c411a868b08e204e427980ad016e064c1a983d9004a00b2041c56112b21edc1d5402581ce073c0dc81d300da0f0c07680248063064c1a9857b01ce0f642c2814b043a11ec2aa8451089e0854018806d0786009c067814e806304e427980ad016e15ec10e847b042a113c228855502960d4c1ee80e707b216141b694bf004e033c0a6851907660a9c1a380b31c92391c3698e4a804b04e42c28031029a023c01287e68103465472c80ab1756020c0408e6481573ce40598ea68143177c026409d86ba0db2047c3af067502362948508811302740f64087853e4ddc28c876918e101ee098807a80eb14242bc80fb0152046a032c4cb296e10ca02ec28d0a3204a42b0405b800a0ffc347803a80af15e44818055803a1422024c005007500ae043943680472fdc0e7821a800302ac00086e50dba0ac200dc75518e100162f6804900965aec1438023000a4f841ca822e800b008c002804b028e01242f683af281a5aec14384cd003600aa018c93f126500ae015893f0ac64aea015c2f90061006e002804b281a17b402496bb05f20ebc26681470192006c939833b034211d200dc10d009622c400286890046089c0a380490bda0ebca0680572d760be41438185099a015400d86ed036200aa00dc0490bda13340a3804d095605cc17880270112006c2b04055ad760f0c284801d025e059c28c4023800a089c0258147009217b41d7940d2d760a1c26685850272008c02a805b015a014202ac58505f24aec49f803185e201b402640238bda0124b5d940d075e0a1c26693e1072a5a6495d810d2cc100160188147009217b41d7804b281a015cb5d82f9050e133401181a30432071c0d7805500ba0014b15819b004e03940b2400586da051c225804d09560014178893f033a05d202ec2f900ba02b402680fb0a2a05c408d405d80ae26a42844055850e008c0e38031009650342f680492d760be409c8055082602b202ac04b009217b41d78147050e5034b5d8031004608640e381a300ae015407f84cd011e58ac22b814d05f201342c2836d0a2a3d641c74057802e037419d405585f2009c178804c804700c4025940d0bda0124b5d82f9075e0a1c2668147021201541788057004604e40b98585009650342f680492d760be42668147105202b417880a103ee0532011c2f100ae142400a896701f6008c08d4057872a013202ac031009650342f68049075e051c19d815912a500c6025940d0bda0124b5d83af050e13340a381c5039a01b41e1810908b20cec4a980c9011a07d40439235093200c2025c287009217b403a8057090e03ec025806d00b2015428483fd244a4c3c3b390208097012c02e822702e5017602b941f090d012e02b848701f60ab402580750bda012426681470a120664414941f0d16053202bc10d00ea52fc00a8049028e0324032813912ce0174098804b06da01d4a5f83dd098a137427085ed00920ebc14384cd028e0384226844f08e2015c0b391fb000a05cc0ce81c702e903860a38df3044e1a2c0b981cd022e47ec376811901c10196025836d00ea52fc1ee84c50192043426e84e10bda01241d78287099a051c284806501ee04ac6f980e1044e20a40b9412b80960db403a85ed00920ebc14384cd028e11342278471029a20a40b9819d063a071c15340f7828e073408b840101c2113c376813281c337cc0af8560809701d420294bf07ba17b402483fd0d220a1c1458109025601d400b804b031e02a4284404b8d220a1c1458b0b00ea1374084812b0bda01241d784cd028e)))) (q (q (ReplayFast.packedGroup 6 0x56140cf87c9010208740c3847d0272561400992f30d16067c04080c3030a087402681330005023601280e7082501360098573089a11dc0028025059e023424a80e700990236012845b098a46c478290d70722414a040c0130ae6113423b800525e61a4c1898973128a133c095883080971ef40b84013817e012c05c93b500262fcc0674013809602e423c804b0172009404080fd0026012c176408184f2099c134404b804a033c02581a906460002025c0cf0af6198c5808288804b0094025808101520344046820281530204025802501520122068c1d10521012e0c9804b004a1dec0ba404b804a012c3bd8c7081530744061404b832602a4012877b004a034402582eb0bb622a4a9f82c305ba4f4c00891be81a300943bf80a906ae039c16e40a9804a07540e8809280971d542c485db004a012c26280a904d61462054c5070bfa052c19283588097176c012804b0bfa066c1d993b501521dec45440a9804a072c0e880ed028611a2025c7550b12176c0128519099e012c0e881cb06d2058413d8972809700943bd925505ba54fc1618011054901160168483026d009601280450096030a03ec0fb00f6121a025c025008a012c054811880970344012836902fe0b7409c804b00fa02b406e80b680fb009416e80e702ea03642bd844d09e60dfc9b584770f721ed41ec827b027e01f2068c0450936009203ec2d5105224fa030c03f07d1012e02280a900c10116025802501a2176c02282ef016e0392025c02501b20344022807d06c6012a06cc5850b1205c2025c0d1004a176c02282ef0af6096c07d80ad09e61314072404581a2176c2bd802501660c4c0a680450352012c8fc93b5054a46fc23b83e91062153c07580d902e601ec0d54045812615ec022847701a20884012830502331314030404583fe0112075c59d0ef20b7206cc03f029a025c00c830b12a65d62068c049008a04240ef8df2804b01140128195015208d40ff8df2819b051428440a9838e0a4408b4045808a02060d88024808b011404085f90af602cc08080dd033e113417d8236808b020402284c509e602dc056807b04610246002822108f10206022808100fa0236262847907ba557c0144081812202042ed82b90586126c1b184d30199020611a8b1702110116022827d093608aa03ec5db01d50186108821f083e0aec2ee876f25460a02022c0d90102087402280610af604040548241031e060c04291d9011a11dc226807c811b176c345821d030611c404685b30e1a1684116408d8d160232054c68b03b209ec046c94f0185020606c80450af608bc2ed81a9010246fc0ec81cd04da0074008850881030364080857b045e0c4c028857b00f602b422688311cea310a022c57b045e04040a38221044e012c0228477054a46fc9da854f031e060cba380d102e6009c17b80a910520234b9c40618af6040406c811908ee46fc2268061043a48540c78183010a01f606181a701ba0614040807c80c315ec08c84770a9e0a9406c85db00c203141ab82c7303e040a030c1a9023246fc120857b08ee11349da822f01b2176c03083590bf617fc0eb9437007e0abc06b857080c306149da810300c2254c17c84368207116c81181032241018639b82850b4a018208cc57b045e036434585db08e2046413d8191040e07ba08cc04706b204641fe4207820215ec1b48305045a35046688c9883df176c06288a91a8234fc0f74191818604042bd80d90bb6074c0c884b5047e205a0c8c0110b5103663f1941f08f201241038005046a030c2bd811b26d6036400885a9008e03dc2ef817f129e25b40c883fd0e2a060402b433181ce0fd200cc6d10031052e368814a81b31b449fc40d781ae0362076c6d101d904a6094836c82771b4409d40dd8da20372072c6d101c90096012836c80e70cc403940118da2004202dc05b06d9015e02b80d8829b1b440a6435d8da22212058c0b106d90246368809086b710f41b641ef8da207ba03bc6d100ed02de36880b68413082406c43598da255121abc6d107ed04663688118866b0cd41b6406b80d60db20d3c6d1034d0b96172836c86ab1b442f841538662054a1a9c3312d51033606680d8862f1b4418b4339867203621a8c52101b10d3e1988ae4817302e41b642d985b203621a6c6d107c10d2e19887fe830f1b440c340038662000a075c6d101d5085e19882168693136c1b6434786621e621a2c6d10b750d0e26480d88683118406c433f8982036219dc6d123f90cce33e80d8865b122c06c42ed85da0db2194c6d115190c8e36886e0863b16fc1b643118da2267a184c97506d90bfe368963c85f711fc06c42ef8da222ba173c42b01b1049e09380d882870cc40a1420f841e036216bc3e306d9008601080d885ab1b441d842c78da2192a161c6d117d90af6368965a85731b4460342b786622f82004c00906d90ace4bf836c85630c8c06c42ad8da25062155d2ad01b10aa636883c0854f0cc41dc429f8da22f3a14ecc5906d90a663688e82852b1b4441c429386620e32145c6d1074d0a26368882e85071b4495d425f926a036212dc6d1178509664b5836c84ab0e4c06c424f8da25efa121c6d12f2109061c180d8847f256c06c4237ac720362118cae901b108be48180d8845b256406c4225a79a0db2109c6d12d7d082e36896aa840f0d8406c42058662) (q (ReplayFast.packedGroup 6 0x402e8a870852000413f801915065b5418f935480bb0064ad7805b912a216c9d3404d803212f41154019805a00640268429154901360168aa309fe079c000802d00322a8c53f84ff08522a943c2804d151628941be84f6809b000401880f101f6017c09a802d00ba2a5400c8429154a1d3453f84ff123a028c0528a2506fa013425c83ed23560fe4000802d14fe247400c874d006203c407d805f026a028c052804d097210a455284ff144a0df4551878504ca017402d80431c7a109403489f4809b066c12980b10022010c026405f800200b402e8a9500322a8c0188429154a1e14078874d14fe24742c5836b144a13dc54584890336094c05880110a32010c268855504450176000802d00322a8c0188429154a03c43a68a7f0ade13fc2c584cb0a5a2dd400f836b02620594512826f15da59640a88a8b0e2e1a84a5a819b0b72018c25c81e8803f15e40304019803e017400c802d154200c4551806b00be2a92035c001074614ec00e878f2955007e000803100ba03c400c802d154229fc27f891d152a2a8c392806b2c2a5c0c55288d911c21d541d1865310e2220404c934b13660fac00f8a8b094e4d34a19840f0d423f7a035c001005a2a8c54a805d14fe01ac55282d90e6e2a2c253816880d700040168b6d15462a8453f845d09fd01760168aa3005a00c4035807302da01745524073805a2a8451d82df09fd01ae0168aa100e615e454a8b6d00d501ce0188061803a03ec08d405d805a2a84aa584ff04ba289200cc03101f6018400e811b000200c407d850500c204d40168a7f00ba0be454a856b0a36140c2808aa109fe162c2a4854b154601ac1478aa504720d6c14e8019021200ec015810e80d700b4551872509fe28ec5d988d310b611945124061805a017417c8a951542018401684ff00620e8c0b29325154901860168aa12a960dac02e82f9152a00c4030816d154a231c5514061805a2a8451d87432a96017417c8a9511922a8a02fc02d09fe2b6c512405d806203ec01684030af2046c01684030af213f427f80310b16007426e805d00be0184512826f05890186018858b005a13f42018579003a017402f80df2fde0054029802d154213fc18d803101f628941378061039206d2030c58b019606a4638834b03d9017e21280290fae600c176405d805a2a8427f831b13ea195419780690129007e2c3842703360cd404e82250566007a024c0010ad2159c2bf403580024e440a04033b0a628e2018c509005b00040f881390b1a124429c81bd0ebd009609c818a803f4d442e1401982224f4a009c80313920df44f0400985ce05ac1a8846903d605ec0d2806b001100461298112800f000426b81632afa080a001c65500e20bc41fa4001800600040664003802600046618129022e08d423c8425283e05142c5857b05ca01f416b8df30066011c2aa81ff046606042b2810b008a195418087ee8003000c00084c5016e13cc03040018002031406180190d36383c01280031a82004c0248083002204e40b880070a1a0aac3db803f00e5004600080c501863b3c00c8f5100fe000c3ae8025224e004c22d801f00ba1854b2985090022448200fcab71645006600080c3018a000c6a0801300921a2c349831300c201f402f40018006004c012801f00c202dc018801108f2000410e80191ef63d4436d8f768033004c0018031002211e4000821d01220fa400f8061016e1614016803f0d260a9409c80b3030a0224081859d00325fba018c003003e0184009802502e21424155803108b237cc08b81ff046900c6001801f00c202dc0b880130a12001c3db82ab01b215ec000821d00620ada000c0130006009401a8117000100d6001801f00c202dc0c2802508b600d48e18f1120ba43840a48f76806b06a40018185003e018405b8081006a087a040c18500263aec78a8e650cb617cc01683f303723a9a01ac5cd0026009422d803502fa1d0440c815910ad018603e80ac803f004c059857b0006161c3ae84f30e7a4dac03e84c508361a4c053801f00bd000e001804b000d01760128154800f015428640038102000c030805d0006009429f83dd000d0176001802500ba02aa030c4c5005901762628081005a000e001804300c1000e00195832b0a009402e84cb0a521ee404683dd08f2108c188405d804a017400184790622180c198958306760d14009868b12920a94ac2808d8b3a025a02ec08100060d1419d95830ae65614009800503320ff409d83c30b62180412187b500ba023405482a30032239cb0583d281531344013806d018a030c21c408d810215ccac2801308a211ec0f1855926760874028405d851a017422889908103000cb0e400780060d140098005027600940cc84ac800715cc009844d08ee00140018007011a0f7c0428080811b15cc226847700860354bf7837e810315cc22684770006004c979869301aa001cac28139014e007c07f80810f6a252c26787e88103561414a8153068e09143f440078ae6113423b92f30006010c06a800702725fbc05383dd05a5013615a80a6800f004c34586932b0a076c1a682b10f7a083a001c08d000601340098573089a11dc00292f30d2600941188047000e0ff2026c57300061b0c009844d08ee001404684c5004a181427581db25e60f7c390834f010a0134135984102a5000e00992f30d16) (ReplayFast.packedGroup 6 0x1be00081fb000501b6001800103f101ae00180012b2501a6b09800280cb00044584063ab06000a030c2850005017e354800280bb19dc001405b800220ac001405980022c0a029c00114fd01460008a7c809b000451a4049894a000a021c4bb0005010625f80028077131c00140358dd2000a019c8a9000500c6000855c805b0004543402b80022a12013c00113a5007e1388002803309cc001401782ea000a00ac171000500460008a1e800f001c00c800b8002000c17f8106800f000c00084c7097e29fc00180010016001c25f87c91505002e0018001098e12fc53f8003098a001c09c801f0336039c00587b909da10842298455014e54ec02980a101c1002e00180070eb21314073801f0336005c2c480110016102c2aa91fb0ae231c404a80c10176397a005c001001620a402980148023000c2ba84c501ce001c3ac8139003e009c00887b50336005c2c4802b0816029c07f80210ac20a4c122402b800600049c48589097e155435b851901c603d406981f3052607fc015824d158d00ae0008003097e03e409080af10a215749e88a1e802300443e240278006162426281870f7600aa00bc003000e12fc00b87c9004e00a2015c4ed067a1082014c0011505009e0018001002e04e425f89d30006000400c84bf277e157200fc003000212cc25f8a7a8033000c00084bf1509005e0078006802b132c206400f8002000c26384bf098a13bc5d2819b0b3601dc3aa8589001e005400b965515fa03c41d1824508220b7200bc19b0eaa070423482d9022a0cfc01086c30d82094c192817f02f605dc2e192ab07ea0cdc013401580022e940cd859b0eaa16241b7837b03820b6457e8253064a05fc078853b24fa105454083f4801f000c00084c7097e13142778ba50b360a140cd800d001e030c129837b15fa03c413b815e8023156c276400f8006000425f84c70b360a145d280c3001e0494234400f8006000425f84c70b360a14b2a827507462bf2006c2dd0005001e0038003000212fc2638a7e800f000c00084bf0aba000c00084bf150e000c00082850aea131407381750272161413d84b3097e29ec4e997e5000e27bc3d78a3506860004001874d020213140cd80e70aea161400680e1082a177c02388b100ca0c5414f825f0666239a006c03f087d001e0018001098a12fc2598a7b033605fc20a83f500de001c51a80e9143d001e000874d064a49f4458800701e6202a004c19f0005001e00094788007000c00487a5005a1592001c007003e195412980310b160034008804300e2000c3a6843e801b00c4003801f005200b400487a500320034019801500e2003c0208197002e0c9c06d4017808203ec078818905c25a3c09a401584f6007c00480190062162c005801501de0164029850f00061d340b28b750f1a20ea001c00b0062007c00b8007005219542238253064e036c143800280531954129858b003a00fc0389317002e0164a5f843b16ea0bdc085401f806a001c00c802b0052130c00f89f904fe01a4707401f8052001c00487a5029e006401493f1112a216c0158035000e0024018803b009204c400f985313e501260f691c913c900ee13f8069041900ae01d80b10b2a00ac134403b8002001c27480690032157425e821a806b001c00c82630052130c01a830d009200649aa93f0806b006401484c304c6001c01a803b009313a4034821a8077006400493f106fa5a4a01ac9e504d201a418c80948053001c0048019016200a4006803304d2016c01a403380120064015859525922a42015c0010012006429b86ad0aba1124293402989d2279429b89f0801b000425e8ca8800f001c0068029084900360498007800e1094015804d0062001c212805f035200ec015858b001a010c01f835300ba0de410a8051084a0c4c01680090f4a0064018968f026207dc19f825902f600cc024405f800e00ac2128041009b5fbc02980508057017c0168007084a0c4c0d180090f4a00c4129806d00de0134015800502ae07240d9848107ea02f4289878100c204248a3831c80c3000400487a5006203ec0df957d09ca0ce4183838502ce0982015c031000e1094036806f009a06a40158050809b0004189858b0022066c002803b033a0c2438e808f009a2dd202fc0010012018400c40078002002400c805f000e018625e855d150a4b2450f405f838a0bb458083490002006425e84c3096229ec0cd8bdc80bb132c2bc852d2bf648fc3b38096809b04bc00e403386561e2401940498002006429184c3005a00243d280310092157429385911112222c96f83990b26013438b98290b7200742a1836b28210136966852700320124004803125ee09a443d854302ca007a004c001009a14f429380190aba12f42b380310852153429287270b22222c44692cd113a4bdcb0f80090a850136026805d000200645428a2b2b5e225442d91c880bb00040268019006200b402e81ed0132017c21482d908d22a142208a9080bf0134558405d809a000400c8a851456290494f95af04de0dd4994404d8002017402f89fb00322a1c3c38425145a09bc026405f8852006402f95af00c2018c25e857118e20842031c0090061018644a885b11164b3400c8569239260da02fc0010852287c000801915065b5444a885b006200b48e48321038228d49f282d90d420c6c04f8a7a80bb))) (q (ReplayFast.packedGroup 6 0x4b400a800d04a6057a005c0090016277a008c0090016277c09c800f802a0044003800100120104030822b0152003c1b78261003604c4001929f03d206dc10840118012001c00080190082018409c822b002205b412a801d04322a8c2918189061a02fa008c1390029002e005800f801228aa005c007000201041bd800b001e001c000804100c208aa007c08504c1002e003809b00820b02004c001000e005c00480410016007c47f400b800e017401c801700220d0c00080a9002e002c0078012804301940c440118002001c004878b06de027a004c0070082001c02e803900fa0084035865d0012178c2f280170f9257cc0b48007002e16340088ac9018e2eba010c0210bc617942ed85e7004a02a4128801700ce107c01140258002005c03088fe8043016c32f80170b0a15d4010810104d64ae2010c007000201840088069042e5932007c1c1001d005e28480118272001c000800d002a01740308041002201a446f88e3117e216c01a83bb0d420dac876854b00950046003800100820184013801504aa01fc11540018022005c2e980070a4e13fcad7800111164b340344019800e02f40144001802214f400080170f9213fa000c58d0056000400c811500a90066010802b000201bc8e9816b01150006010802b002e1d24000865d03ca022a000c0070ace0004448888f117e008401580170e9219c402180373052022c0f286a1006a00641d683990701000601080250112005c129802b0e9200dc3c08001000e008402d85e50112005c1298671075a01dc2138580804b1634010802b002e1d2432e80248057004429e4029819e02ca013c0d3000d00960f285088043032c01c40178a9a00842c180168043005c08e80ae802f009400640118022001c293826909fe017c00c80b901760ddc45c4011800e09a40658041027202840c54007805600c400380110ad20204187804c8023004402940078022014c00b80310016009c0b28101003a046c0fa80f706f200840088057016e0d0400380010102030c0938188804f1424008c03100521f24013802d276e0042014c007006600a418d8030804f04e4013403380022fda00dc3a304c1005e00b8031004e04e40298569013a0dbc008401780625954008400f80de08741044001802e00040058033007a006c3be95fb000a013c0078015002602a2007c017007a006c3be8033001657ec002804f0f92003c19381cf00ea0112027c5790131003e00d87c900020c940058061001e02a4115401b8066005c01e8579019200349878529021a001c05282f500721c9c02e8028802f1db400d8016807b0004019830d009e0cbc0308007007a08ac0e881cf04a1013e000877b009e001c3be800b019200cc128816905ea09ac02891fb00ba00e4030822b044e5dac10f803f059a092a027c00100660c3401ec3eb00c2001c1df816910a6014402e81ac8003000427f8001001a0324018803d0af2013a01ec001001a00543b680310076164c28e97750a12079413486a1003202ea000c0310066032401e87c90efa1dec2ba805d008204e402780590002109c2c9872d0b2d016605685bd0162018c7bd4001807217940008072809f01740199829021a030401c4047808e00fc29f403d8b1a04e40574033807a17743b9804f03a250d4019404f807a17743b994350066072c066403d807a15d42c282290ee6005c02781470bd6070c810967f047a545ca1787372d4231c40628529246a54343d481a10229013e3b9806d007a08d404180cd0ee6005c2ba858507961ed42ce8737286a132c06a8205020207cc2b0848f010d00f63b9800c806f178c02d402f838a02a2009c02f00c200f401b804f00b204e4041867100e2001c03c8013005a029c008407993be1d9455840138ade2fdc0098acd077603640428853145a4b341ea82c9012d016609c810106860164196404f812a01ac11a8005038a094201bc03d005e087410c83430272020c04a8091015618040278093006d013e0038139009e09843528059864a005a027c1cf00b100de05a827b03ba00fc06b86a500f2474c14b80370576095a01ec02f04f6074c0e880d1007a03dc027894f002d013e09c81d9009e0cfc02cc0850089013e0c0817b0e1a1a94082403d81a206ec0e981010aea161411a85db102e023c12382fd060600f41508c49057d00be09c816f02a600bc153800501a207140d7822705960bcc11d82e305d2057401c402f839e070c0e881b704760a5c17982e3005e17342fa804f0eee063416883a92dae028c0bc8059163601bc06940738bca01cc03584ec81b35e4c1dd404b81f6048c08d40038096000a06ac13b0005034e09e800281a30d74001400180020ffa067c49b00050336001800106a9032e00082db0005031600083170005030e00082488183000c0008328817f210400140bd80020bfc00140bb89ce000a05cc38b000502de000811e81675a5400140b18536000a057c001092102ae15e80028153030c00140a7a642000a052c00300020ab2051d24b000502865978002813f278c001409dadde000a04cc00300020aa204bd6370005025614c800281270a5400140918516000a047c00300020a0a046d5eb00050226000824f0005020e1c7800281034ffc001407f80060004109407d8006000410540778fe6000a039c201000501c6001800103f9) (q (ReplayFast.packedGroup 3 0x2413d801f00421dbc3b984810a7e0fd40c482f1002a078410f821105760a0200ac03f002a142403d816d0889008600f80030012107c0108015001a1d2412980c900060074004826b0422374c1288047039e1fba00fc00d00060074004801f083e008410880a9039e142403d80448043087c0ad824a803f1dcc010401d8006002400f822a801300ec00e8008800302340004007818e001a00fc06100010076024800680130024631401b80122ac200bc0091521004e00489de802300245564003801600440cd8003084201ec0094003801604e4008819b002e102c0018214802f04e4009800380060072009c1390866) (ReplayFast.packedGroup 1 0xb0272003c0028139000a16340018013002e001c00080110f92006a002c019003a0024002800d01a214fa006c01d005e002600682530006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39007 : (runProg 6 (evenMask 217) (s39007,get4 s39007 0) p39007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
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
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h64 h70 h76 h78 h80 h87 h90 h104 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R Z7402 u30 30),(R u1 Z3 1)⟩,⟨(R Z1094 u87 87),(R (R Z4955 u12 12) u76 76),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1774,(R Z5745 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2612 113),Z6814,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3713,(R Z7522 u30 30),(R u1 Z200 1)⟩,⟨Z1219,(R (R Z5032 u12 12) u76 76),Z1219,Z1219⟩,⟨Z1996,Z5962,Z1996,Z1996⟩,⟨Z2756,(R Z6913 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4074 u12 12) u76 76),Z7645,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1407,(R Z5290 u126 126),Z1407,Z1407⟩,⟨(R u107 Z2228 107),Z6332,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z2884 128),(R (R Z7006 u30 30) u70 70),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z986,(R Z4508 u126 126),(R Z7757 u104 104),Z986⟩,⟨Z1583,(R Z5531 u87 87),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6594 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3102,Z7164,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R Z7425 u30 30),(R u65 Z30 65)⟩,⟨Z1128,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1128,Z1128⟩,⟨Z1837,Z5769,Z1837,Z1837⟩,⟨Z2650,Z6840,Z2650,Z2650⟩⟩,⟨⟨Z320,Z3793,Z7568,Z320⟩,⟨(R u26 Z1257 26),(R (R Z5048 u12 12) u76 76),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2050,(R Z6042 u70 70),Z2050,Z2050⟩,⟨Z2787,(R Z6949 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4106 u12 12) u76 76),(R Z7667 u104 104),(R Z747 u16 16)⟩,⟨Z1444,(R Z5330 u87 87),Z1444,Z1444⟩,⟨(R u43 Z2245 43),Z6422,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u26 Z2956 26),(R Z7032 u70 70),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z1003,(R Z4616 u126 126),(R (R Z7785 u30 30) u104 104),Z1003⟩,⟨Z1614,(R Z5558 u87 87),Z1614,Z1614⟩,⟨(R u49 Z2491 49),(R Z6720 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7205,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z7450,(R u65 Z64 65)⟩,⟨Z1153,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1153,Z1153⟩,⟨Z1887,(R Z5788 u126 126),Z1887,Z1887⟩,⟨Z2671,Z6859,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z366 8),Z3830,(R Z7591 u104 104),(R u8 Z366 8)⟩,⟨(R u26 Z1315 26),(R Z5224 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2066,(R Z6086 u70 70),Z2066,Z2066⟩,⟨Z2827,(R Z6968 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4232,Z7695,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1498,Z5378,Z1498,Z1498⟩,⟨(R u45 Z2311 45),(R Z6472 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3005 43),Z7099,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1025,(R Z4730 u126 126),(R Z7833 u104 104),Z1025⟩,⟨Z1652,(R (R Z5586 u87 87) u126 126),Z1652,Z1652⟩,⟨(R u113 Z2519 113),Z6743,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3252,Z7231,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R Z7476 u104 104),(R u65 Z128 65)⟩,⟨Z1173,(R (R Z5016 u12 12) u76 76),Z1173,Z1173⟩,⟨Z1956,Z5843,Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R (R Z6892 u30 30) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3878,(R Z7618 u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨Z1387,Z5258,Z1387,Z1387⟩,⟨Z2201,(R Z6210 u104 104),Z2201,Z2201⟩,⟨Z2853,(R (R Z6986 u70 70) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z933 u90 90),Z4368,(R Z7736 u30 30),(R Z933 u90 90)⟩,⟨Z1547,(R Z5410 u126 126),Z1547,Z1547⟩,⟨(R u109 Z2328 109),(R Z6534 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),Z7135,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1041,(R (R Z4936 u12 12) u76 76),Z1041,Z1041⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5713,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2552 113),(R Z6787 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u128 (R Z3316 u126 126) 128),(R Z7257 u30 30),(R u128 (R Z3316 u126 126) 128),(R u128 (R Z3316 u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z7411,(R u1 Z18 1)⟩,⟨Z1099,(R (R Z4959 u12 12) u76 76),Z1099,Z1099⟩,⟨Z1780,Z5751,Z1780,Z1780⟩,⟨(R u113 Z2617 113),(R Z6820 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7527,(R u65 Z233 65)⟩,⟨Z1238,(R (R Z5036 u12 12) u76 76),Z1238,Z1238⟩,⟨Z2020,Z5982,Z2020,Z2020⟩,⟨Z2764,(R Z6935 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4078 u12 12) u76 76),Z7649,(R u109 Z663 109)⟩,⟨Z1411,Z5297,Z1411,Z1411⟩,⟨(R u107 Z2233 107),Z6344,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2921 113),(R Z7012 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z991,(R Z4546 u126 126),Z7764,Z991⟩,⟨Z1587,(R (R Z5540 u87 87) u126 126),Z1587,Z1587⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6638,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3113 45),Z7190,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z35,Z3517,Z7432,Z35⟩,⟨Z1136,(R (R (R Z4976 u12 12) u76 76) u87 87),Z1136,Z1136⟩,⟨Z1856,Z5773,Z1856,Z1856⟩,⟨Z2654,Z6844,Z2654,Z2654⟩⟩,⟨⟨(R Z348 u72 72),Z3810,(R Z7572 u104 104),(R Z348 u72 72)⟩,⟨Z1292,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1292,Z1292⟩,⟨Z2054,(R Z6052 u70 70),Z2054,Z2054⟩,⟨Z2796,(R Z6954 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u80 Z751 80),(R (R (R Z4114 u12 12) u76 76) u126 126),(R Z7674 u104 104),(R u80 Z751 80)⟩,⟨(R Z1461 u90 90),(R Z5337 u87 87),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2269 107),Z6436,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u26 Z2962 26),(R Z7073 u30 30),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z1007,Z4640,(R Z7792 u30 30),Z1007⟩,⟨Z1621,(R Z5569 u87 87),Z1621,Z1621⟩,⟨(R u113 Z2507 113),(R (R Z6725 u70 70) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3232 u64 64),Z7216,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R (R Z7455 u30 30) u104 104),(R u65 Z71 65)⟩,⟨Z1157,(R (R Z5004 u12 12) u76 76),Z1157,Z1157⟩,⟨(R u45 Z1892 45),(R Z5794 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,(R Z6870 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3859,(R Z7597 u30 30),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1322 26),(R Z5229 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6122,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2836 u87 87),(R (R Z6973 u30 30) u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4246 u126 126),(R Z7702 u30 30),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1503,Z5382,Z1503,Z1503⟩,⟨(R u109 Z2315 109),Z6486,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3031 107),Z7108,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1029,(R (R (R Z4923 u12 12) u76 76) u87 87),(R Z7838 u104 104),Z1029⟩,⟨(R u80 Z1659 80),Z5669,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2524 49),Z6753,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3296 128),Z7236,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3654,Z7484,(R u8 Z160 8)⟩,⟨Z1205,(R (R Z5020 u12 12) u76 76),Z1205,Z1205⟩,⟨Z1965,Z5854,Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z6898 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3882,Z7627,(R u43 Z531 43)⟩,⟨Z1391,Z5267,Z1391,Z1391⟩,⟨Z2206,Z6296,Z2206,Z2206⟩,⟨(R Z2864 u64 64),(R (R Z6992 u30 30) u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z957,(R Z4380 u87 87),Z7741,Z957⟩,⟨(R (R Z1567 u90 90) u126 126),Z5460,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2332 45),Z6552,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3082,(R Z7141 u30 30),Z3082,Z3082⟩⟩,⟨⟨Z1046,(R (R Z4941 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5718,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),Z6794,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3322,Z7265,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7415,(R u65 Z22 65)⟩,⟨Z1107,(R (R Z4963 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u43 Z1789 43),Z5756,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2639,Z6824,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z251 8),Z3762,(R Z7535 u30 30),(R u8 Z251 8)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R (R Z5040 u12 12) u76 76) u126 126),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2035,Z5990,Z2035,Z2035⟩,⟨Z2776,(R Z6939 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4084 u12 12) u76 76),(R (R Z7654 u30 30) u104 104),(R u78 Z703 78)⟩,⟨(R u26 Z1415 26),Z5304,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2237 107),(R Z6366 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2934 113),(R (R Z7022 u70 70) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z995,Z4560,(R Z7772 u30 30),Z995⟩,⟨Z1591,(R Z5545 u87 87),Z1591,Z1591⟩,⟨(R Z2457 u16 16),Z6674,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3145 109),Z7194,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R Z7438 u104 104),(R u1 Z39 1)⟩,⟨(R Z1144 u70 70),(R (R Z4992 u12 12) u76 76),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1867,(R Z5777 u126 126),Z1867,Z1867⟩,⟨Z2662,(R (R Z6850 u30 30) u104 104),Z2662,Z2662⟩⟩,⟨⟨(R Z352 u87 87),Z3817,Z7578,(R Z352 u87 87)⟩,⟨(R Z1301 u90 90),(R (R (R Z5056 u12 12) u76 76) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2058 8),(R Z6062 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2809,(R Z6960 u70 70),Z2809,Z2809⟩⟩,⟨⟨(R u80 Z758 80),Z4196,Z7679,(R u80 Z758 80)⟩,⟨Z1466,Z5356,Z1466,Z1466⟩,⟨(R u107 Z2274 107),Z6452,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2986,Z7079,Z2986,Z2986⟩⟩,⟨⟨Z1017,Z4680,(R Z7803 u104 104),Z1017⟩,⟨Z1625,(R Z5576 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2511 113),Z6731,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,Z7220,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R Z7459 u30 30),(R u1 Z100 1)⟩,⟨Z1162,(R (R Z5008 u12 12) u76 76),Z1162,Z1162⟩,⟨(R u109 Z1925 109),Z5815,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2679,Z6875,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R Z7601 u30 30),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5233 u87 87) u126 126),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6148 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,(R Z6977 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u26 Z894 26),Z4270,Z7710,(R u26 Z894 26)⟩,⟨Z1509,Z5391,Z1509,Z1509⟩,⟨(R u109 Z2320 109),(R Z6500 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3041 107),(R Z7112 u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1033,(R (R Z4928 u12 12) u76 76),Z1033,Z1033⟩,⟨(R u80 Z1663 80),(R Z5696 u126 126),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u49 Z2528 49),Z6760,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3307 128),(R Z7242 u104 104),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3680,Z7497,(R (R Z188 u72 72) u76 76)⟩,⟨Z1210,(R (R Z5024 u12 12) u76 76),Z1210,Z1210⟩,⟨Z1975,(R Z5860 u126 126),Z1975,Z1975⟩,⟨Z2734,(R Z6905 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z557 107),Z3886,(R Z7634 u30 30),(R u107 Z557 107)⟩,⟨Z1395,Z5273,Z1395,Z1395⟩,⟨(R u43 Z2216 43),Z6304,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 Z2868 128),(R Z6996 u70 70),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z962,(R Z4411 u87 87),Z7745,Z962⟩,⟨Z1575,Z5495,Z1575,Z1575⟩,⟨(R u109 Z2356 109),Z6564,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3090 128),Z7148,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z1067,(R (R Z4945 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1755,Z5728,Z1755,Z1755⟩,⟨Z2575,(R Z6800 u104 104),Z2575,Z2575⟩,⟨Z3328,Z7270,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z7420,(R u65 Z26 65)⟩,⟨Z1122,(R (R (R Z4968 u12 12) u76 76) u87 87),Z1122,Z1122⟩,⟨(R u107 Z1827 107),Z5763,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2646,(R Z6833 u104 104),Z2646,Z2646⟩⟩,⟨⟨Z300,Z3767,(R Z7552 u104 104),Z300⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5044 u12 12) u76 76),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2044 u104 104),(R Z6008 u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2783,(R Z6943 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4096 u12 12) u76 76),(R Z7658 u30 30),(R u78 Z716 78)⟩,⟨(R u26 Z1424 26),(R Z5310 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2241 107),Z6406,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2947,(R Z7027 u70 70),Z2947,Z2947⟩⟩,⟨⟨Z999,(R Z4584 u126 126),(R Z7778 u30 30),Z999⟩,⟨Z1602,(R (R Z5549 u87 87) u126 126),Z1602,Z1602⟩,⟨(R u80 Z2474 80),(R Z6716 u70 70),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3153 u126 126),Z7198,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,Z7445,(R u1 Z43 1)⟩,⟨Z1149,(R (R Z4996 u12 12) u76 76),Z1149,Z1149⟩,⟨Z1879,(R Z5784 u126 126),Z1879,Z1879⟩,⟨Z2666,(R Z6854 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z359 8),Z3826,Z7586,(R u8 Z359 8)⟩,⟨Z1306,Z5203,Z1306,Z1306⟩,⟨(R u8 Z2062 8),(R Z6072 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2816,(R Z6964 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4208,(R Z7688 u30 30),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1493,Z5374,Z1493,Z1493⟩,⟨(R u45 Z2300 45),(R Z6460 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2996 u90 90),(R Z7089 u104 104),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z1021,Z4708,Z7815,Z1021⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5580 u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),Z6738,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3242 128),Z7227,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7465,(R u65 Z118 65)⟩,⟨Z1166,(R (R Z5012 u12 12) u76 76),Z1166,Z1166⟩,⟨Z1939,Z5827,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z6888 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,Z3873,Z7608,Z459⟩,⟨Z1371,Z5250,Z1371,Z1371⟩,⟨Z2178,Z6182,Z2178,Z2178⟩,⟨Z2846,(R Z6982 u70 70),Z2846,Z2846⟩⟩,⟨⟨Z925,(R Z4316 u87 87),Z7728,Z925⟩,⟨Z1515,Z5398,Z1515,Z1515⟩,⟨(R u109 Z2324 109),Z6518,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,Z7116,Z3052,Z3052⟩⟩,⟨⟨Z1037,(R (R Z4932 u12 12) u76 76),Z1037,Z1037⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5705 u126 126),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u49 Z2532 49),Z6782,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u128 (R Z3312 u126 126) 128),Z7249,(R u128 (R Z3312 u126 126) 128),(R u128 (R Z3312 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3686,Z7508,(R (R Z192 u72 72) u76 76)⟩,⟨(R u8 Z1215 8),(R (R Z5028 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z1992 u70 70) u104 104),(R Z5869 u126 126),(R (R Z1992 u70 70) u104 104),(R (R Z1992 u70 70) u104 104)⟩,⟨Z2749,(R Z6909 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4064 u12 12) u76 76),Z7639,(R u45 Z634 45)⟩,⟨Z1400,Z5282,Z1400,Z1400⟩,⟨(R u43 Z2223 43),Z6312,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z2875 128),(R (R Z7002 u30 30) u70 70),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z982,(R (R Z4416 u87 87) u126 126),Z7751,Z982⟩,⟨Z1579,(R Z5522 u87 87),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6582 u30 30),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u128 Z3095 128),(R Z7159 u104 104),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z4950 u12 12) u76 76) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1770,Z5735,Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z6808,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3359,Z7283,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3393,Z7403,(R u1 Z8 1)⟩,⟨Z1095,(R (R Z4956 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1775,Z5746,Z1775,Z1775⟩,⟨(R u113 Z2613 113),Z6816,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,Z7523,(R u1 Z206 1)⟩,⟨(R u8 Z1220 8),(R (R Z5033 u12 12) u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2006,Z5964,Z2006,Z2006⟩,⟨Z2757,(R Z6915 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4075 u12 12) u76 76),(R Z7646 u104 104),(R u109 Z657 109)⟩,⟨Z1408,Z5291,Z1408,Z1408⟩,⟨(R u107 Z2229 107),Z6334,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2889 u104 104),(R (R Z7007 u30 30) u70 70),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z988 u87 87),Z4524,Z7759,(R Z988 u87 87)⟩,⟨Z1584,(R Z5532 u87 87),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6596 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3105,Z7165,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R Z7428 u104 104),(R u65 Z31 65)⟩,⟨Z1130,(R (R (R Z4973 u12 12) u76 76) u87 87),Z1130,Z1130⟩,⟨Z1849,Z5770,Z1849,Z1849⟩,⟨Z2651,Z6841,Z2651,Z2651⟩⟩,⟨⟨Z341,Z3794,(R Z7569 u30 30),Z341⟩,⟨(R u26 Z1258 26),(R (R (R Z5049 u12 12) u76 76) u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2051,(R Z6044 u70 70),Z2051,Z2051⟩,⟨Z2791,(R (R Z6950 u30 30) u70 70),Z2791,Z2791⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4108 u12 12) u76 76),Z7668,(R Z748 u16 16)⟩,⟨Z1446,(R Z5333 u87 87),Z1446,Z1446⟩,⟨(R u43 Z2247 43),(R Z6426 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2957,(R Z7034 u70 70),Z2957,Z2957⟩⟩,⟨⟨Z1004,Z4630,(R Z7787 u30 30),Z1004⟩,⟨Z1617,(R Z5559 u87 87),Z1617,Z1617⟩,⟨(R u49 Z2495 49),(R Z6721 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7207,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7451,(R u65 Z65 65)⟩,⟨Z1154,(R (R Z5001 u12 12) u76 76),Z1154,Z1154⟩,⟨(R Z1888 u104 104),Z5790,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2672,(R Z6863 u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u8 Z369 8),Z3831,Z7592,(R u8 Z369 8)⟩,⟨(R u26 Z1316 26),(R Z5225 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2067 8),(R Z6088 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2830,(R Z6969 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4240,(R Z7697 u30 30),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1499,Z5379,Z1499,Z1499⟩,⟨(R u45 Z2312 45),Z6474,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3009 43),(R Z7101 u104 104),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1026,(R Z4732 u126 126),(R Z7834 u104 104),Z1026⟩,⟨(R u80 Z1654 80),Z5653,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2521 113),Z6749,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,(R Z7232 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R Z7477 u104 104),(R u65 Z130 65)⟩,⟨Z1201,(R (R Z5017 u12 12) u76 76),Z1201,Z1201⟩,⟨Z1959,(R Z5845 u126 126),Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R Z6893 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3879,(R Z7619 u104 104),Z512⟩,⟨Z1388,Z5263,Z1388,Z1388⟩,⟨Z2202,Z6214,Z2202,Z2202⟩,⟨Z2856,(R Z6987 u70 70),Z2856,Z2856⟩⟩,⟨⟨(R Z934 u90 90),(R Z4374 u87 87),(R Z7737 u30 30),(R Z934 u90 90)⟩,⟨(R u78 Z1548 78),Z5411,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2329,Z6540,Z2329,Z2329⟩,⟨(R Z3077 u64 64),(R Z7137 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1042,(R (R Z4937 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5714,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z6788,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,(R (R Z7259 u30 30) u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,Z7412,(R u65 Z19 65)⟩,⟨Z1101,(R (R Z4960 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1781,(R Z5752 u126 126),Z1781,Z1781⟩,⟨Z2626,Z6821,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R Z7531 u30 30),(R u65 Z237 65)⟩,⟨Z1240,(R (R Z5037 u12 12) u76 76),Z1240,Z1240⟩,⟨Z2021,Z5984,Z2021,Z2021⟩,⟨Z2770,(R Z6936 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4079 u12 12) u76 76),Z7650,(R u109 Z664 109)⟩,⟨Z1412,Z5299,Z1412,Z1412⟩,⟨(R u107 Z2234 107),Z6350,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2924 113),(R Z7014 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z992,(R Z4548 u126 126),(R Z7769 u30 30),Z992⟩,⟨Z1588,(R Z5541 u87 87),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6646,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3115 45),Z7191,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,Z7434,(R u1 Z36 1)⟩,⟨Z1139,(R (R (R (R Z4977 u12 12) u76 76) u87 87) u126 126),Z1139,Z1139⟩,⟨Z1858,Z5774,Z1858,Z1858⟩,⟨Z2659,Z6846,Z2659,Z2659⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3811,Z7573,(R (R Z349 u72 72) u87 87)⟩,⟨Z1293,(R (R Z5053 u12 12) u76 76),Z1293,Z1293⟩,⟨Z2055,(R Z6054 u70 70),Z2055,Z2055⟩,⟨Z2797,(R Z6955 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u80 Z752 80),(R (R (R Z4116 u12 12) u76 76) u126 126),(R Z7675 u104 104),(R u80 Z752 80)⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R Z5338 u87 87) u126 126),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u107 Z2270 107),Z6438,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2963,(R Z7076 u104 104),Z2963,Z2963⟩⟩,⟨⟨Z1008,(R Z4642 u126 126),(R Z7797 u104 104),Z1008⟩,⟨(R Z1622 u87 87),(R (R Z5570 u87 87) u126 126),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2508 113),(R Z6726 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3234 u64 64),Z7217,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3595,(R Z7456 u30 30),(R Z87 u70 70)⟩,⟨Z1159,(R (R Z5005 u12 12) u76 76),Z1159,Z1159⟩,⟨(R u45 Z1904 45),Z5807,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2676,(R Z6871 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3860,(R Z7598 u30 30),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1323 26),(R Z5230 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6134 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2837 u87 87),(R Z6974 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4248 u126 126),(R Z7703 u30 30),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1505,Z5384,Z1505,Z1505⟩,⟨(R u109 Z2316 109),Z6494,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3033 107),(R Z7109 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1030,(R (R Z4925 u12 12) u76 76),Z7843,Z1030⟩,⟨(R u128 Z1660 128),Z5672,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2525 49),Z6754,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3297 128),Z7238,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3656,Z7489,(R Z165 u12 12)⟩,⟨Z1206,(R (R Z5021 u12 12) u76 76),Z1206,Z1206⟩,⟨Z1966,(R Z5855 u126 126),Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z6899 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3883,Z7628,(R u107 Z551 107)⟩,⟨Z1392,Z5268,Z1392,Z1392⟩,⟨(R u43 Z2212 43),Z6298,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2865 u64 64),(R Z6993 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z958,(R Z4384 u87 87),(R Z7742 u104 104),Z958⟩,⟨Z1572,Z5473,Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z6554,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3083 128),(R Z7142 u30 30),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z1063,(R (R Z4942 u12 12) u76 76),Z1063,Z1063⟩,⟨Z1731,Z5720,Z1731,Z1731⟩,⟨(R u113 Z2557 113),Z6796,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3324,(R Z7266 u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R Z7417 u104 104),(R u65 Z23 65)⟩,⟨Z1108,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1108,Z1108⟩,⟨(R u107 Z1815 107),Z5757,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2640,Z6825,Z2640,Z2640⟩⟩,⟨⟨(R u8 Z260 8),Z3763,(R Z7536 u30 30),(R u8 Z260 8)⟩,⟨(R Z1249 u87 87),(R (R Z5041 u12 12) u76 76),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2038,Z5992,Z2038,Z2038⟩,⟨Z2779,(R (R Z6940 u70 70) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4086 u12 12) u76 76),(R Z7655 u30 30),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u26 Z1417 26),Z5306,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2238 107),Z6386,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R (R Z7023 u70 70) u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z996,Z4568,(R Z7774 u30 30),Z996⟩,⟨Z1592,(R Z5546 u87 87),Z1592,Z1592⟩,⟨(R (R Z2458 u16 16) u64 64),Z6694,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3147 109),Z7195,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7440,(R u1 Z40 1)⟩,⟨(R Z1145 u70 70),(R (R Z4993 u12 12) u76 76),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1873,Z5779,Z1873,Z1873⟩,⟨Z2663,(R Z6851 u30 30),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z354 8),Z3818,(R Z7579 u30 30),(R u8 Z354 8)⟩,⟨(R Z1302 u90 90),(R Z5194 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2059 8),(R (R Z6066 u30 30) u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2810,(R Z6961 u70 70),Z2810,Z2810⟩⟩,⟨⟨Z764,(R Z4198 u87 87),Z7682,Z764⟩,⟨Z1477,Z5362,Z1477,Z1477⟩,⟨(R u107 Z2276 107),Z6454,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2993 u126 126),Z7085,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z1018,Z4692,(R Z7804 u104 104),Z1018⟩,⟨Z1630,(R Z5577 u87 87),Z1630,Z1630⟩,⟨(R u113 Z2512 113),Z6733,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3238 128),Z7222,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7462 u104 104),(R u65 Z115 65)⟩,⟨Z1163,(R (R Z5009 u12 12) u76 76),Z1163,Z1163⟩,⟨(R u109 Z1930 109),Z5818,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2680,Z6879,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R Z7602 u30 30),(R u65 Z446 65)⟩,⟨Z1361,(R Z5234 u87 87),Z1361,Z1361⟩,⟨Z2155,Z6162,Z2155,Z2155⟩,⟨Z2841,(R Z6978 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z906,Z4302,Z7714,Z906⟩,⟨Z1510,Z5392,Z1510,Z1510⟩,⟨(R u109 Z2321 109),Z6506,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3042 107),Z7113,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1034,(R (R Z4929 u12 12) u76 76),Z1034,Z1034⟩,⟨(R u128 Z1664 128),Z5699,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2529 49),Z6762,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3308 128),Z7244,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3682,Z7502,(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1211 8),(R (R Z5025 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1986,Z5861,Z1986,Z1986⟩,⟨Z2736,(R Z6906 u70 70),Z2736,Z2736⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4054 u12 12) u76 76),Z7635,(R u107 Z558 107)⟩,⟨Z1397,Z5274,Z1397,Z1397⟩,⟨(R u43 Z2218 43),Z6306,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2870,(R Z6997 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z970,(R Z4412 u87 87),Z7746,Z970⟩,⟨Z1576,Z5496,Z1576,Z1576⟩,⟨(R u109 Z2357 109),(R Z6570 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3091 128),Z7149,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z1068,(R (R Z4946 u12 12) u76 76),Z1068,Z1068⟩,⟨Z1756,(R Z5730 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6801,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3337,Z7274,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,Z7421,(R u65 Z27 65)⟩,⟨Z1123,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1123,Z1123⟩,⟨(R u107 Z1828 107),Z5764,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,Z6835,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z308 8),Z3769,(R Z7555 u104 104),(R u8 Z308 8)⟩,⟨(R Z1253 u72 72),(R (R (R Z5045 u12 12) u76 76) u126 126),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2046 u104 104),Z6012,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2784 u126 126),(R Z6944 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4100 u12 12) u76 76),(R Z7661 u104 104),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1426 26),(R Z5312 u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2242,Z6410,Z2242,Z2242⟩,⟨(R u26 Z2950 26),(R Z7028 u70 70),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z1000,Z4588,(R (R Z7782 u30 30) u104 104),Z1000⟩,⟨Z1605,(R Z5550 u87 87),Z1605,Z1605⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6717 u70 70),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R Z3179 u64 64),Z7199,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,(R Z7447 u104 104),(R u1 Z44 1)⟩,⟨Z1150,(R (R Z4997 u12 12) u76 76),Z1150,Z1150⟩,⟨(R Z1884 u104 104),Z5785,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2667,Z6856,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z360 8),Z3827,(R Z7588 u30 30),(R u8 Z360 8)⟩,⟨(R u26 Z1309 26),Z5207,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2063,(R Z6074 u70 70),Z2063,Z2063⟩,⟨Z2818,(R (R Z6965 u70 70) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4210,Z7689,(R u80 (R u78 Z819 78) 80)⟩,⟨Z1494,Z5375,Z1494,Z1494⟩,⟨(R u45 Z2301 45),Z6464,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7090,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1022,(R Z4714 u126 126),(R Z7821 u104 104),Z1022⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5582 u87 87) u126 126),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6739 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3244 128),Z7228,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,Z7466,(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5013 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1943,Z5828,Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z6889 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u26 Z469 26),Z3874,Z7610,(R u26 Z469 26)⟩,⟨Z1381,Z5255,Z1381,Z1381⟩,⟨Z2195,Z6186,Z2195,Z2195⟩,⟨Z2847,(R (R Z6983 u30 30) u70 70),Z2847,Z2847⟩⟩,⟨⟨(R Z930 u90 90),Z4324,(R Z7733 u30 30),(R Z930 u90 90)⟩,⟨Z1516,Z5403,Z1516,Z1516⟩,⟨(R u109 Z2325 109),Z6520,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,(R Z7128 u30 30),Z3067,Z3067⟩⟩,⟨⟨Z1038,(R (R Z4933 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u80 Z1668 80),Z5706,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2549 113),Z6783,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u128 (R Z3313 u126 126) 128),(R Z7251 u104 104),(R u128 (R Z3313 u126 126) 128),(R u128 (R Z3313 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3688,Z7512,(R (R Z193 u72 72) u76 76)⟩,⟨Z1216,(R (R Z5029 u12 12) u76 76),Z1216,Z1216⟩,⟨(R (R Z1993 u70 70) u104 104),(R Z5872 u126 126),(R (R Z1993 u70 70) u104 104),(R (R Z1993 u70 70) u104 104)⟩,⟨Z2750,(R Z6910 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4066 u12 12) u76 76) u87 87),Z7641,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1401,Z5284,Z1401,Z1401⟩,⟨(R u43 Z2224 43),(R Z6314 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z2877 128),(R (R (R Z7003 u30 30) u70 70) u104 104),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4420 u87 87),(R Z7754 u104 104),(R Z983 u87 87)⟩,⟨Z1580,(R Z5526 u87 87),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6586 u30 30),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u128 Z3096 128),(R Z7160 u104 104),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z1090 u87 87),(R (R Z4951 u12 12) u76 76),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1771,Z5742,Z1771,Z1771⟩,⟨(R u113 Z2603 113),(R Z6809 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3372,Z7288,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3395,(R Z7405 u104 104),(R u1 Z9 1)⟩,⟨Z1096,(R (R Z4957 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1778,Z5749,Z1778,Z1778⟩,⟨(R u113 Z2614 113),Z6818,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3735,(R Z7525 u104 104),(R u65 Z231 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z5034 u12 12) u76 76) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2017,Z5972,Z2017,Z2017⟩,⟨Z2759,(R Z6933 u70 70),Z2759,Z2759⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4076 u12 12) u76 76),Z7647,(R u109 Z659 109)⟩,⟨Z1409,Z5295,Z1409,Z1409⟩,⟨(R u107 Z2230 107),Z6336,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2893,(R (R Z7010 u70 70) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z989,Z4540,Z7760,Z989⟩,⟨Z1585,(R Z5537 u87 87),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6624,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3108 45),Z7167,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,Z7429,(R u65 Z32 65)⟩,⟨Z1132,(R (R (R Z4974 u12 12) u76 76) u87 87),Z1132,Z1132⟩,⟨Z1850,Z5771,Z1850,Z1850⟩,⟨Z2652,(R Z6842 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z344,Z3799,Z7570,Z344⟩,⟨(R u26 Z1261 26),(R (R Z5050 u12 12) u76 76),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2052,(R Z6046 u70 70),Z2052,Z2052⟩,⟨Z2793,(R Z6952 u70 70),Z2793,Z2793⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4110 u12 12) u76 76),Z7669,(R Z749 u16 16)⟩,⟨Z1448,(R Z5335 u87 87),Z1448,Z1448⟩,⟨(R u43 Z2248 43),Z6430,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2958,Z7068,Z2958,Z2958⟩⟩,⟨⟨Z1005,Z4632,(R Z7788 u30 30),Z1005⟩,⟨(R Z1619 u87 87),(R Z5561 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2505 49),(R (R Z6722 u30 30) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3211,(R Z7209 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R Z7453 u30 30),(R u65 Z69 65)⟩,⟨Z1155,(R (R Z5002 u12 12) u76 76),Z1155,Z1155⟩,⟨(R Z1889 u104 104),Z5791,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2673,Z6867,Z2673,Z2673⟩⟩,⟨⟨(R u8 Z372 8),Z3854,Z7593,(R u8 Z372 8)⟩,⟨(R u26 Z1317 26),(R Z5226 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u8 Z2068 8),(R Z6094 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2834,(R Z6971 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4242,(R (R Z7699 u30 30) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,(R Z5380 u126 126),Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6476,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3018 43),Z7102,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1027,(R (R Z4921 u12 12) u76 76),(R Z7835 u104 104),Z1027⟩,⟨(R u128 Z1655 128),Z5660,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨Z2522,Z6751,Z2522,Z2522⟩,⟨Z3263,Z7233,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z139,Z3639,Z7480,Z139⟩,⟨Z1203,(R (R Z5018 u12 12) u76 76),Z1203,Z1203⟩,⟨Z1962,(R Z5850 u126 126),Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R (R Z6895 u70 70) u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3880,(R Z7621 u104 104),(R u43 Z525 43)⟩,⟨Z1389,Z5264,Z1389,Z1389⟩,⟨Z2203,Z6216,Z2203,Z2203⟩,⟨Z2859,(R Z6988 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z936,(R Z4376 u87 87),(R Z7738 u30 30),Z936⟩,⟨(R u78 Z1553 78),(R Z5423 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2330 45),Z6542,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3078 u64 64),(R (R Z7139 u30 30) u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1044,(R (R (R Z4938 u12 12) u76 76) u87 87),Z1044,Z1044⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5715 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z6791,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3319,(R Z7261 u30 30),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,Z7413,(R u65 Z20 65)⟩,⟨Z1102,(R (R Z4961 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1782,Z5753,Z1782,Z1782⟩,⟨Z2628,Z6822,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R (R Z7533 u30 30) u104 104),(R u65 Z239 65)⟩,⟨Z1242,(R (R Z5038 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2022,Z5986,Z2022,Z2022⟩,⟨Z2772,(R (R Z6937 u30 30) u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4080 u12 12) u76 76),(R Z7652 u30 30),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1413,Z5300,Z1413,Z1413⟩,⟨(R u107 Z2235 107),Z6356,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2928 113),(R (R Z7016 u70 70) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z993,Z4550,(R (R Z7770 u30 30) u104 104),Z993⟩,⟨Z1589,(R Z5542 u87 87),Z1589,Z1589⟩,⟨Z2435,(R Z6658 u104 104),Z2435,Z2435⟩,⟨(R u45 Z3121 45),Z7192,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R Z7435 u30 30),(R u1 Z37 1)⟩,⟨(R Z1142 u70 70),(R (R (R Z4978 u12 12) u76 76) u87 87),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1862,Z5775,Z1862,Z1862⟩,⟨Z2660,(R Z6848 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3813,Z7574,(R (R Z350 u72 72) u87 87)⟩,⟨Z1296,(R (R (R Z5054 u12 12) u76 76) u126 126),Z1296,Z1296⟩,⟨(R u8 Z2056 8),(R Z6056 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2807,(R Z6957 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4118 u12 12) u76 76),(R Z7676 u104 104),(R u80 Z755 80)⟩,⟨(R Z1464 u76 76),(R Z5339 u87 87),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u107 Z2271 107),Z6442,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u26 Z2965 26),Z7077,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z1009,(R Z4644 u126 126),Z7798,Z1009⟩,⟨(R Z1623 u87 87),(R Z5572 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2509 113),(R Z6727 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3235 u64 64),(R Z7218 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3609,(R Z7457 u30 30),Z88⟩,⟨Z1160,(R (R Z5006 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u109 Z1918 109),(R Z5809 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2677,(R Z6872 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R (R Z7599 u30 30) u104 104),(R u1 Z414 1)⟩,⟨(R u26 Z1327 26),(R Z5231 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6140,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2838 u87 87),(R Z6975 u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4252,Z7708,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1506,Z5385,Z1506,Z1506⟩,⟨(R u109 Z2317 109),Z6496,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3035 107),Z7110,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1031,(R (R Z4926 u12 12) u76 76),Z7844,Z1031⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5685 u126 126),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2526 49),(R Z6755 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3298 128),(R Z7239 u30 30),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨Z177,Z3672,Z7491,Z177⟩,⟨(R u8 Z1207 8),(R (R Z5022 u12 12) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1967,Z5857,Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6902 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3884,Z7630,(R u107 Z554 107)⟩,⟨Z1393,Z5269,Z1393,Z1393⟩,⟨(R u43 Z2213 43),Z6300,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2866 u64 64),(R Z6994 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z959,(R Z4406 u87 87),Z7743,Z959⟩,⟨Z1573,Z5475,Z1573,Z1573⟩,⟨(R u45 Z2335 45),Z6556,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3085 128),(R Z7143 u30 30),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z1064,(R (R Z4943 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1742,Z5721,Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R Z6797 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,Z7268,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7418,(R u65 Z24 65)⟩,⟨Z1111,(R (R Z4965 u12 12) u76 76),Z1111,Z1111⟩,⟨(R u107 Z1818 107),Z5758,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2641,Z6829,Z2641,Z2641⟩⟩,⟨⟨(R u8 Z263 8),Z3764,Z7541,(R u8 Z263 8)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5042 u12 12) u76 76),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2041,(R Z5994 u30 30),Z2041,Z2041⟩,⟨(R Z2781 u126 126),(R Z6941 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4088 u12 12) u76 76),(R Z7656 u30 30),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1418,(R Z5308 u126 126),Z1418,Z1418⟩,⟨(R u107 Z2239 107),Z6402,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R (R Z7024 u70 70) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z997,Z4572,(R (R Z7776 u30 30) u104 104),Z997⟩,⟨Z1594,(R Z5547 u87 87),Z1594,Z1594⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6713 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3150 109),(R Z7196 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,Z7442,(R u1 Z41 1)⟩,⟨(R Z1146 u70 70),(R (R Z4994 u12 12) u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1877,(R Z5781 u126 126),Z1877,Z1877⟩,⟨Z2664,(R Z6852 u30 30),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z356 8),Z3821,Z7583,(R u8 Z356 8)⟩,⟨(R Z1304 u90 90),Z5196,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2060,(R (R Z6068 u30 30) u70 70),Z2060,Z2060⟩,⟨Z2813,(R (R Z6962 u30 30) u70 70),Z2813,Z2813⟩⟩,⟨⟨Z776,(R Z4200 u87 87),Z7683,Z776⟩,⟨(R Z1489 u30 30),Z5372,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R Z2294 u76 76),Z6456,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7086 u30 30),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z1019,(R Z4703 u126 126),(R Z7806 u104 104),Z1019⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5578 u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2513 113),Z6736,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3239 128),Z7223,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7463,(R u65 Z116 65)⟩,⟨Z1164,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1164,Z1164⟩,⟨(R u109 Z1931 109),Z5819,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z6884 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R Z7603 u30 30),(R u65 Z449 65)⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨Z2175,Z6174,Z2175,Z2175⟩,⟨Z2843,(R Z6979 u70 70),Z2843,Z2843⟩⟩,⟨⟨Z921,Z4310,(R Z7721 u104 104),Z921⟩,⟨Z1513,Z5394,Z1513,Z1513⟩,⟨(R u109 Z2322 109),(R Z6510 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3044 107),Z7114,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1035,(R (R Z4930 u12 12) u76 76),Z1035,Z1035⟩,⟨(R u80 Z1665 80),(R Z5700 u126 126),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u49 Z2530 49),Z6779,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3310 128),Z7246,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3683,(R Z7506 u104 104),(R Z190 u72 72)⟩,⟨Z1212,(R (R Z5026 u12 12) u76 76),Z1212,Z1212⟩,⟨(R Z1990 u104 104),(R Z5866 u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2743,(R Z6907 u70 70),Z2743,Z2743⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4056 u12 12) u76 76),Z7636,(R Z559 u76 76)⟩,⟨Z1398,(R Z5275 u126 126),Z1398,Z1398⟩,⟨(R u43 Z2221 43),Z6308,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2871 128),(R Z6999 u70 70),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z971,(R (R Z4414 u87 87) u126 126),(R Z7748 u104 104),Z971⟩,⟨Z1577,Z5499,Z1577,Z1577⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6574 u30 30),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3093,(R Z7152 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z1076,(R (R Z4947 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1768,Z5733,Z1768,Z1768⟩,⟨(R u49 Z2579 49),Z6806,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3351,(R Z7278 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,Z7423,(R u65 Z28 65)⟩,⟨Z1125,(R (R (R Z4970 u12 12) u76 76) u87 87),Z1125,Z1125⟩,⟨(R u107 Z1830 107),Z5765,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2648,Z6837,Z2648,Z2648⟩⟩,⟨⟨(R u8 Z309 8),Z3773,Z7562,(R u8 Z309 8)⟩,⟨Z1254,(R (R Z5046 u12 12) u76 76),Z1254,Z1254⟩,⟨(R Z2047 u104 104),Z6014,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2785 u126 126),(R Z6946 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z724,(R (R Z4102 u12 12) u76 76),Z7663,Z724⟩,⟨(R u26 Z1428 26),(R Z5328 u87 87),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2243 43),(R Z6414 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,(R Z7029 u70 70),Z2952,Z2952⟩⟩,⟨⟨Z1001,Z4604,(R (R Z7783 u30 30) u104 104),Z1001⟩,⟨Z1610,(R Z5554 u87 87),Z1610,Z1610⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6718 u70 70),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7200,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,Z7448,(R u1 Z45 1)⟩,⟨Z1151,(R (R Z4998 u12 12) u76 76),Z1151,Z1151⟩,⟨(R Z1885 u104 104),(R Z5786 u126 126),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2669,(R Z6857 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u8 Z363 8),Z3828,Z7589,(R u8 Z363 8)⟩,⟨(R u26 Z1310 26),Z5210,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u8 Z2064 8),(R (R Z6078 u70 70) u104 104),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2819,(R Z6966 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4212,(R Z7691 u104 104),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1496,Z5376,Z1496,Z1496⟩,⟨(R u45 Z2309 45),Z6466,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7097,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z1023,Z4720,Z7828,Z1023⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5584 u87 87) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6740,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3246 128),(R Z7229 u30 30),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R Z7474 u104 104),(R u65 Z126 65)⟩,⟨Z1169,(R (R Z5014 u12 12) u76 76),Z1169,Z1169⟩,⟨Z1949,Z5838,Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z6890 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3875,Z7614,(R u78 Z492 78)⟩,⟨Z1382,(R Z5256 u126 126),Z1382,Z1382⟩,⟨Z2196,Z6206,Z2196,Z2196⟩,⟨Z2850,(R Z6984 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R Z931 u90 90),Z4338,(R Z7734 u30 30),(R Z931 u90 90)⟩,⟨Z1517,Z5408,Z1517,Z1517⟩,⟨(R u109 Z2326 109),Z6526,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3073 u64 64),(R Z7131 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1039,(R (R Z4934 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u128 Z1669 128),(R Z5707 u126 126),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2550 113),(R Z6784 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u128 (R Z3314 u126 126) 128),Z7253,(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨Z194,Z3708,(R Z7513 u30 30),Z194⟩,⟨(R u8 Z1217 8),(R (R Z5030 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1994 u70 70),(R Z5954 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2752,(R (R Z6911 u70 70) u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4068 u12 12) u76 76) u87 87),(R Z7643 u30 30),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1403,Z5287,Z1403,Z1403⟩,⟨(R u107 Z2226 107),(R Z6316 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2879,(R (R Z7004 u30 30) u70 70),Z2879,Z2879⟩⟩,⟨⟨(R Z984 u87 87),Z4470,(R Z7755 u104 104),(R Z984 u87 87)⟩,⟨Z1581,(R Z5527 u87 87),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6588 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3097 128),(R Z7161 u104 104),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z4952 u12 12) u76 76) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1772,Z5743,Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z6810,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3375,Z7399,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3399,Z7406,(R u1 Z11 1)⟩,⟨Z1098,(R (R Z4958 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1779,(R Z5750 u126 126),Z1779,Z1779⟩,⟨(R u113 Z2616 113),Z6819,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7526,(R u65 Z232 65)⟩,⟨Z1223,(R (R Z5035 u12 12) u76 76),Z1223,Z1223⟩,⟨Z2018,Z5978,Z2018,Z2018⟩,⟨Z2763,(R Z6934 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4077 u12 12) u76 76),Z7648,(R u109 Z660 109)⟩,⟨Z1410,(R Z5296 u126 126),Z1410,Z1410⟩,⟨(R u107 Z2232 107),Z6342,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),(R Z7011 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z990,Z4542,Z7763,Z990⟩,⟨Z1586,(R Z5539 u87 87),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6630 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3111 45),Z7189,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,Z7430,(R u65 Z34 65)⟩,⟨Z1134,(R (R (R Z4975 u12 12) u76 76) u87 87),Z1134,Z1134⟩,⟨Z1853,(R Z5772 u126 126),Z1853,Z1853⟩,⟨Z2653,Z6843,Z2653,Z2653⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3800,Z7571,(R (R Z347 u72 72) u87 87)⟩,⟨Z1280,(R (R Z5051 u12 12) u76 76),Z1280,Z1280⟩,⟨(R u8 Z2053 8),(R Z6050 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2795,(R (R Z6953 u70 70) u104 104),Z2795,Z2795⟩⟩,⟨⟨Z750,(R (R Z4112 u12 12) u76 76),(R Z7673 u104 104),Z750⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5336 u87 87),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2250 43),Z6434,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2959 26),Z7070,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z1006,Z4636,(R Z7791 u30 30),Z1006⟩,⟨(R Z1620 u87 87),(R Z5567 u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2506 113),(R Z6723 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3226,Z7215,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R Z7454 u30 30),(R u65 Z70 65)⟩,⟨Z1156,(R (R Z5003 u12 12) u76 76),Z1156,Z1156⟩,⟨Z1890,Z5792,Z1890,Z1890⟩,⟨Z2674,(R Z6869 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z376 8),Z3858,Z7595,(R u8 Z376 8)⟩,⟨(R u26 Z1321 26),(R Z5227 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2069 8),Z6102,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2835 u87 87),(R Z6972 u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4244,(R Z7701 u30 30),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1501,Z5381,Z1501,Z1501⟩,⟨(R u109 Z2314 109),Z6482,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3028 107),Z7104,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1028,(R (R Z4922 u12 12) u76 76),(R Z7837 u104 104),Z1028⟩,⟨(R u128 Z1658 128),Z5662,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2523 49),Z6752,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3295 128),Z7234,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7483,Z141⟩,⟨(R u8 Z1204 8),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1964,Z5851,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z6896 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3881,Z7623,(R u43 Z530 43)⟩,⟨Z1390,Z5265,Z1390,Z1390⟩,⟨Z2204,Z6218,Z2204,Z2204⟩,⟨(R Z2862 u64 64),(R Z6990 u70 70),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z941,(R Z4378 u87 87),(R Z7739 u30 30),Z941⟩,⟨(R u78 Z1559 78),Z5448,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2331 45),Z6550,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3079 128),(R Z7140 u30 30),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z1045,(R (R Z4940 u12 12) u76 76),Z1045,Z1045⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5716,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z6793,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3320,(R Z7263 u30 30),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z7414 u30 30),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z4962 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1784,Z5754,Z1784,Z1784⟩,⟨Z2633,(R Z6823 u104 104),Z2633,Z2633⟩⟩,⟨⟨(R Z244 u70 70),Z3761,(R Z7534 u30 30),(R Z244 u70 70)⟩,⟨Z1245,(R (R Z5039 u12 12) u76 76),Z1245,Z1245⟩,⟨Z2034,Z5988,Z2034,Z2034⟩,⟨Z2773,(R Z6938 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z4082 u12 12) u76 76),(R Z7653 u30 30),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u26 Z1414 26),(R Z5301 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2236 107),Z6364,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2930 113),(R Z7018 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z994,Z4556,(R Z7771 u30 30),Z994⟩,⟨Z1590,(R Z5544 u87 87),Z1590,Z1590⟩,⟨(R Z2456 u64 64),(R Z6666 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3143 109),(R Z7193 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,Z7436,(R u1 Z38 1)⟩,⟨Z1143,(R (R Z4991 u12 12) u76 76),Z1143,Z1143⟩,⟨Z1866,Z5776,Z1866,Z1866⟩,⟨Z2661,(R Z6849 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3816,Z7576,(R (R Z351 u72 72) u87 87)⟩,⟨Z1299,(R (R Z5055 u12 12) u76 76),Z1299,Z1299⟩,⟨Z2057,(R Z6058 u70 70),Z2057,Z2057⟩,⟨Z2808,(R Z6959 u70 70),Z2808,Z2808⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4120 u12 12) u76 76),Z7678,(R u80 Z756 80)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5352,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u107 Z2273 107),Z6450,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2975,Z7078,Z2975,Z2975⟩⟩,⟨⟨Z1016,Z4675,Z7801,Z1016⟩,⟨(R Z1624 u87 87),(R Z5574 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2510 113),(R Z6729 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3236 u64 64),Z7219,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z7458 u30 30),(R u1 Z91 1)⟩,⟨Z1161,(R (R Z5007 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u109 Z1924 109),(R Z5814 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2678,Z6874,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z434 65),Z3862,(R Z7600 u30 30),(R u65 Z434 65)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5232 u87 87),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6146 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2839 u87 87),(R (R Z6976 u70 70) u104 104),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z883,Z4266,Z7709,Z883⟩,⟨Z1507,Z5389,Z1507,Z1507⟩,⟨(R u109 Z2319 109),(R Z6498 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3037 107),Z7111,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1032,(R (R Z4927 u12 12) u76 76),Z7849,Z1032⟩,⟨Z1662,Z5695,Z1662,Z1662⟩,⟨(R u49 Z2527 49),(R Z6758 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3299 128),Z7240,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨Z183,Z3675,(R Z7492 u30 30),Z183⟩,⟨(R u8 Z1209 8),(R (R Z5023 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1969,(R Z5858 u126 126),Z1969,Z1969⟩,⟨Z2731,(R Z6904 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z556 107),Z3885,Z7633,(R u107 Z556 107)⟩,⟨Z1394,Z5270,Z1394,Z1394⟩,⟨(R u43 Z2214 43),Z6302,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R (R Z6995 u70 70) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z960,(R Z4408 u87 87),Z7744,Z960⟩,⟨Z1574,Z5485,Z1574,Z1574⟩,⟨(R u45 Z2337 45),Z6562,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3089 128),(R Z7146 u104 104),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z1065,(R (R Z4944 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1754,Z5722,Z1754,Z1754⟩,⟨Z2574,Z6798,Z2574,Z2574⟩,⟨Z3326,Z7269,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7419,(R u65 Z25 65)⟩,⟨Z1114,(R (R (R Z4967 u12 12) u76 76) u87 87),Z1114,Z1114⟩,⟨(R u107 Z1819 107),Z5760,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,(R Z6830 u30 30),Z2645,Z2645⟩⟩,⟨⟨(R Z272 u14 14),Z3765,Z7550,(R Z272 u14 14)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5043 u12 12) u76 76),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2043 u104 104),(R Z6006 u104 104),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2782 u126 126),(R Z6942 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z4092 u12 12) u76 76),(R Z7657 u30 30),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1420,Z5309,Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z6404,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R (R Z7025 u70 70) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z998,Z4576,(R Z7777 u30 30),Z998⟩,⟨Z1599,(R Z5548 u87 87),Z1599,Z1599⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6714 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3151 109),Z7197,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,(R Z7444 u30 30),(R u1 Z42 1)⟩,⟨(R Z1147 u70 70),(R (R Z4995 u12 12) u76 76),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1878,Z5782,Z1878,Z1878⟩,⟨Z2665,(R Z6853 u30 30),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z357 8),Z3825,Z7584,(R u8 Z357 8)⟩,⟨(R Z1305 u90 90),Z5201,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2061,(R Z6070 u70 70),Z2061,Z2061⟩,⟨Z2815,(R Z6963 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4206,Z7685,(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1490 u30 30),Z5373,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2299 45),(R Z6458 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2995 u90 90) u126 126),Z7087,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z1020,(R Z4704 u126 126),Z7813,Z1020⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5579 u87 87) u126 126),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2514 113),Z6737,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3241 128),Z7225,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7464,(R u65 Z117 65)⟩,⟨Z1165,(R (R Z5011 u12 12) u76 76),Z1165,Z1165⟩,⟨(R u109 Z1936 109),(R Z5826 u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),(R Z6886 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3868,(R Z7606 u104 104),Z455⟩,⟨Z1365,Z5248,Z1365,Z1365⟩,⟨Z2176,Z6178,Z2176,Z2176⟩,⟨Z2844,(R Z6980 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z922,Z4312,Z7723,Z922⟩,⟨Z1514,Z5396,Z1514,Z1514⟩,⟨(R u109 Z2323 109),Z6514,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3045 107),Z7115,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1036,(R (R Z4931 u12 12) u76 76),Z1036,Z1036⟩,⟨(R u128 Z1666 128),Z5701,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u49 Z2531 49),Z6781,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7248 u30 30),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3684,Z7507,(R Z191 u76 76)⟩,⟨Z1214,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1214,Z1214⟩,⟨(R (R Z1991 u70 70) u104 104),Z5867,(R (R Z1991 u70 70) u104 104),(R (R Z1991 u70 70) u104 104)⟩,⟨Z2748,(R (R Z6908 u30 30) u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4062 u12 12) u76 76),Z7638,(R u45 Z633 45)⟩,⟨Z1399,Z5276,Z1399,Z1399⟩,⟨(R u43 Z2222 43),Z6310,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,(R (R Z7001 u30 30) u70 70),Z2873,Z2873⟩⟩,⟨⟨Z972,(R (R Z4415 u87 87) u126 126),Z7750,Z972⟩,⟨Z1578,(R Z5521 u87 87),Z1578,Z1578⟩,⟨(R u109 Z2360 109),(R (R Z6578 u30 30) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3094,(R Z7158 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z1077,(R (R Z4949 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1769,Z5734,Z1769,Z1769⟩,⟨(R u49 Z2588 49),Z6807,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3357,(R Z7281 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3500,Z7424,(R u65 Z29 65)⟩,⟨Z1126,(R (R (R Z4971 u12 12) u76 76) u87 87),Z1126,Z1126⟩,⟨Z1833,(R Z5766 u126 126),Z1833,Z1833⟩,⟨Z2649,(R Z6839 u30 30),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z310 8),Z3774,Z7567,(R u8 Z310 8)⟩,⟨(R u26 Z1255 26),(R (R Z5047 u12 12) u76 76),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2048,(R Z6034 u70 70),Z2048,Z2048⟩,⟨(R Z2786 u126 126),(R Z6947 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4104 u12 12) u76 76),Z7665,(R Z746 u16 16)⟩,⟨Z1431,(R Z5329 u87 87),Z1431,Z1431⟩,⟨(R u43 Z2244 43),(R Z6416 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u26 Z2953 26),(R Z7031 u70 70),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z1002,Z4612,(R (R Z7784 u30 30) u104 104),Z1002⟩,⟨Z1611,(R Z5556 u87 87),Z1611,Z1611⟩,⟨(R u49 Z2490 49),(R Z6719 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7203,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z7449,(R u65 Z63 65)⟩,⟨Z1152,(R (R Z4999 u12 12) u76 76),Z1152,Z1152⟩,⟨(R Z1886 u104 104),Z5787,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2670,Z6858,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z365 8),Z3829,Z7590,(R u8 Z365 8)⟩,⟨(R u26 Z1311 26),(R Z5223 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2065 8),(R Z6082 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2821,(R Z6967 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4224,Z7693,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1497,Z5377,Z1497,Z1497⟩,⟨(R u45 Z2310 45),(R Z6470 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,(R Z7098 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z1024,(R Z4724 u126 126),Z7830,Z1024⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5585 u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6742 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3250,Z7230,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R Z7475 u104 104),(R u65 Z127 65)⟩,⟨Z1171,(R (R Z5015 u12 12) u76 76),Z1171,Z1171⟩,⟨Z1955,Z5839,Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R Z6891 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3877,Z7616,(R u78 Z503 78)⟩,⟨Z1383,Z5257,Z1383,Z1383⟩,⟨Z2197,Z6208,Z2197,Z2197⟩,⟨Z2852,(R Z6985 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z932,Z4360,(R (R Z7735 u30 30) u104 104),Z932⟩,⟨Z1518,Z5409,Z1518,Z1518⟩,⟨(R u109 Z2327 109),Z6528,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3074 u64 64),Z7132,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1040,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1040,Z1040⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5712,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u113 Z2551 113),Z6785,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u128 Z3315 128),Z7255,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3712,Z7518,(R u1 Z195 1)⟩,⟨(R u8 Z1218 8),(R (R Z5031 u12 12) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z1995 u70 70) u104 104),(R Z5956 u70 70),(R (R Z1995 u70 70) u104 104),(R (R Z1995 u70 70) u104 104)⟩,⟨Z2754,(R Z6912 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4073 u12 12) u76 76),Z7644,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1404,Z5288,Z1404,Z1404⟩,⟨(R u107 Z2227 107),Z6320,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z2881 128),(R (R Z7005 u30 30) u70 70),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4506 u126 126),(R Z7756 u104 104),(R Z985 u87 87)⟩,⟨Z1582,(R (R Z5530 u87 87) u126 126),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6590 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3098,Z7163,Z3098,Z3098⟩⟩,⟨⟨Z1093,(R (R Z4954 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1773,Z5744,Z1773,Z1773⟩,⟨(R u113 Z2605 113),(R Z6812 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3378,Z7401,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39007 ok39007)
