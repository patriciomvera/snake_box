import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 8707908129171172032550) (lf 57349)) (node (lf 1400875) (lf 17046831230) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 1080987067414872160) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 7674701293364533772296) (lf 1892547) (lf 1892547))) (node (node (lf 756683911430455428) (lf 3424585) (lf 114361021104176) (lf 756683911430455428)) (node (lf 132504104607913) (lf 100066161770526) (lf 132504104607913) (lf 132504104607913)) (node (lf 130306155323595) (lf 8855337980866691924032) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835899561) (lf 1062957271447273484) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546515) (lf 13086605347) (lf 8560226102284798001212) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 109964048269376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8265082710607389065360) (lf 950360687451242532) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144046262788341966) (lf 7231862348601457147924) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1026915284114751620) (lf 112163272884270) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244511) (lf 9150422816960100646942) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 16376389748) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 7674674287159932289060) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1597579) (lf 3326223) (lf 7231970447087142141994) (lf 1597579)) (node (lf 130304007577771) (lf 918826692624613416) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 1080969471201902638) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1071934784021839884) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820593553129611) (lf 3490139) (lf 8707709977384637136946) (lf 909820593553129611)) (node (lf 1089973376418857106) (lf 109962437656616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644900102929465358) (lf 9371954901322555981888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 8781388847497343172622) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671579283) (lf 13087522846) (lf 8781713133058793504830) (lf 10671579283)) (node (lf 105565532897448) (lf 116561923440716) (lf 105565532897448) (lf 105565532897448)) (node (lf 134705007239381) (lf 14966669354) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192107241) (lf 6936777493816350752788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1035927981061849222) (lf 900827140743299136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216672799) (lf 9371864810638310735902) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 81372987424776) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 8707745998485074772004) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 7674647272159237783600) (lf 11074084997)) (node (lf 26941189349391) (lf 1008906381753581622) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595131529) (lf 1144037459110920238) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 11006148620) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124972175) (lf 3309929) (lf 8707709980683172020280) (lf 113810124972175)) (node (lf 7852204053) (lf 16107536496) (lf 7852204053) (lf 7852204053)) (node (lf 8781650092016033906830) (lf 8855446074954330406990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144652) (lf 8707655914397899292686) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10551960982613777399822) (lf 15033720928) (lf 8781713142954398154832) (lf 10551960982613777399822)) (node (lf 94905178124558541550600218) (lf 139653010145376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038938879508502) (lf 1004407182856798264) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1990771) (lf 8781713109969049321492) (lf 1990771) (lf 1990771))) (node (node (lf 57728185999397) (lf 1144024269602144328) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356260921) (lf 1080956277062221864) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810637) (lf 8781397851398063046664) (lf 1810637) (lf 1810637)) (node (lf 8523833403) (lf 6567806593440074252326) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 8781496952580097933360) (lf 13355835527)) (node (lf 61026049777679) (lf 1144024266179592264) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 7527136375461634375738) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 1098976173398310924) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 936845489248256136) (lf 3424633) (lf 8707908139066776682552) (lf 936845489248256136)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595533) (lf 122608297689100) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574767) (lf 9002893891570336563214) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 303139) (lf 954870333990141982) (lf 303139) (lf 303139)) (node (lf 9224227824150619963546) (lf 819741997224280094) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 1098994320709419076) (lf 1777753) (lf 1777753)) (node (lf 8121131093) (lf 93469494558756) (lf 8121131093) (lf 8121131093))) (node (node (lf 101716705222821) (lf 1144046259834699888) (lf 101716705222821) (lf 101716705222821)) (node (lf 1597507) (lf 8855337967672552390696) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 6789203534629336137736) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544902398014) (lf 6936804525309719674918) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 9003074048749571244070) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 837756401773658142) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8412670170696942895236) (lf 1144014369366392878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 107761266884616) (lf 1925283) (lf 1925283))) (node (node (lf 900812294115631238) (lf 3359055) (lf 8781713125362212110384) (lf 900812294115631238)) (node (lf 1080969475564863632) (lf 112160789856286) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 130306960662733) (lf 9150503900445091135552) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789159081) (lf 13959299084) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282159239) (lf 13087637648) (lf 127555966140476) (lf 12282159239)) (node (lf 3825655849) (lf 123158187999296) (lf 3825655849) (lf 3825655849)) (node (lf 8855446076609772716176) (lf 14161313828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946257) (lf 6494001592850987663380) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88858040197222780681601030) (lf 139651063988270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956087) (lf 7600923336363444011038) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 882780298318807048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 9002839860469435924516) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 3473695) (lf 103365502009386) (lf 1089541)) (node (lf 103915728511141) (lf 112161729937484) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754527527676485877828) (lf 1008916274136809518) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 882786895388639244) (lf 16443580645) (lf 16443580645))) (node (node (lf 147339658502154) (lf 3440993) (lf 104465550524466) (lf 147339658502154)) (node (lf 7852204083) (lf 131952670539816) (lf 7852204083) (lf 7852204083)) (node (lf 131405666967755) (lf 7600977402648716738632) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 7674593210272011567118) (lf 16846282987) (lf 16846282987))) (node (node (lf 12550627467) (lf 12215148598) (lf 9002947964452679057476) (lf 12550627467)) (node (lf 1116998273120780456) (lf 139651667968076) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 134704470204565) (lf 1004407182319927344) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 6936804515414115024916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 22542605918217) (lf 1008913531800387648) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200686117047) (lf 9150539910550412492830) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 6936714436824497684488) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 8707800041680603316260) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 6936804530807277813808) (lf 13221798021)) (node (lf 61026184060967) (lf 1116994971833925690) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 9150422830154240180278) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 11140382732) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394321764486) (lf 3309933) (lf 7231979461982978293816) (lf 927828394321764486)) (node (lf 7852040213) (lf 12482723886) (lf 7852040213) (lf 7852040213)) (node (lf 62127843434573) (lf 9372026969911710318676) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 7010591488410552565774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12819095703) (lf 16644333688) (lf 8781713156148537688168) (lf 12819095703)) (node (lf 103916399648923) (lf 756691601904173086) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023641) (lf 14966784056) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 6272640672762163413028) (lf 16846332147) (lf 16846332147))) (node (node (lf 57727649128457) (lf 1080976073842098252) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 9371765736944066543656) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778271) (lf 7674611221371986198536) (lf 778271) (lf 778271)) (node (lf 16846315707) (lf 6789194543922755797030) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122313) (lf 3350935) (lf 8560145030894435418160) (lf 1122313)) (node (lf 62126769446959) (lf 1117004867438575692) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 9150449853951027707962) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 936849882931986444) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10134659219) (lf 3219847) (lf 129754720993336) (lf 10134659219)) (node (lf 135802505339063) (lf 131953610063926) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858284177) (lf 778252) (lf 114912858284177) (lf 114912858284177)) (node (lf 110621361578709332567834670) (lf 8781695092272004923406) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1351843) (lf 1116999920575774750) (lf 1351843) (lf 1351843)) (node (lf 4362575931) (lf 1008893184392413214) (lf 4362575931) (lf 4362575931)) (node (lf 6510288969) (lf 14966980688) (lf 6510288969) (lf 6510288969)) (node (lf 1117027414004498644) (lf 7674638258362913259556) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 128105521160357) (lf 1409168) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 8855364989270316662824) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 6936804508817045258248) (lf 876645) (lf 876645)) (node (lf 140204578889967) (lf 9002839861568947552294) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 6936768498711723900970) (lf 1335429)) (node (lf 129204227498123) (lf 927828394321231902) (lf 129204227498123) (lf 129204227498123)) (node (lf 15503794375) (lf 1008908577555300398) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 8781695088973470040072) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 3342673) (lf 130853695766576) (lf 1812045835)) (node (lf 92487031319406406267060242) (lf 131951999451166) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1062963875027697860) (lf 8855365002464456196160) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8855486620552901755048) (lf 16375513100) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2080595979) (lf 107215269789760) (lf 7674728344649111994430) (lf 2080595979)) (node (lf 4362543145) (lf 112163608428616) (lf 4362543145) (lf 4362543145)) (node (lf 1728707) (lf 1098994318696153126) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 6936741465019331723284) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100616656707719) (lf 954870335600754742) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638576148527) (lf 9150449838557864919070) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056413) (lf 6493893499862860808200) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 8560136017098110894116) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 107763548586026) (lf 4630585349)) (node (lf 846773498580123812) (lf 102264245534766) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 110514274869385) (lf 1080976068271767598) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 9932275724) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794827) (lf 3539297) (lf 127555295051826) (lf 43432789794827)) (node (lf 3422855189) (lf 12215222326) (lf 3422855189) (lf 3422855189)) (node (lf 131405666967695) (lf 8265069198701746569292) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 7010528438015769264142) (lf 15772246187) (lf 15772246187))) (node (node (lf 1548437) (lf 12886237248) (lf 8781713136357328388164) (lf 1548437)) (node (lf 34638710399019) (lf 136353267253326) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002017000365523092) (lf 14966718512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 9002857866071852417044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 57727649128487) (lf 1116999922857476160) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551833759) (lf 9150666011339979096094) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 8781388844198808289288) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933496) (lf 8707908128071660404772) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 8707691961886615994416) (lf 2617319431)) (node (lf 34637770743847) (lf 1080969473349779520) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262138234951729288) (lf 7822284278442500816950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 882802288551657484) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 3375473) (lf 7674728341350577111096) (lf 114908697059465)) (node (lf 34638441930791) (lf 14227767342) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 1004399483054063624) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 7674692289463813898254) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 8191210140077751713934) (lf 89620801241118) (lf 9003083094431732973676) (lf 8191210140077751713934)) (node (lf 138001528610995) (lf 7379454321087469649950) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728663) (lf 12617146428) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 7231871364596804927524) (lf 16846315699) (lf 16846315699))) (node (node (lf 92919941079177) (lf 1080980471888609364) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047669808) (lf 7379562412976084877352) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 6789194527430081380360) (lf 1826975) (lf 1826975)) (node (lf 1711434936395595868) (lf 8707655927592038826022) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1188989886728839174) (lf 3506497) (lf 7674728336952530599984) (lf 1188989886728839174)) (node (lf 1369155862660497448) (lf 1080987065535823968) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 59928820162629) (lf 8855446063959214129210) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 12348489740) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7674701321951836094524) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 109963645616186) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912724066449) (lf 14966439950) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192058063) (lf 129751902421006) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1351717) (lf 131954482970736) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 7084369466302363254814) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564368585) (lf 1099008065611399276) (lf 14564368585) (lf 14564368585)) (node (lf 134706416615636) (lf 6936777502612443775012) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128104984289417) (lf 12886081600) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 9150593959243499175976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876611) (lf 101164197019656) (lf 876611) (lf 876611)) (node (lf 1148555360443678942) (lf 8781496947082539794470) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 97867943788586) (lf 1335431)) (node (lf 8633913990596238000266) (lf 1144001176435408926) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777927) (lf 918839882200645678) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3490133) (lf 8781478939281100046386) (lf 11476787339)) (node (lf 133603213598867) (lf 11274666024) (lf 133603213598867) (lf 133603213598867)) (node (lf 1695823) (lf 9150539929242110165056) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 6789140487533087719438) (lf 1925227) (lf 1925227))) (node (node (lf 1302683) (lf 131954482741360) (lf 114361960628286) (lf 1302683)) (node (lf 106115288719529) (lf 131954818023496) (lf 106115288719529) (lf 106115288719529)) (node (lf 64327135043605) (lf 14966636582) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 8560081965106489327636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819747502366670982) (lf 954870335869190202) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216705583) (lf 8855337962174994251806) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826971) (lf 9002650693891923230728) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 9002866882067200196644) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 129753781469226) (lf 2483200005)) (node (lf 1062952877763674276) (lf 131951059927086) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035269) (lf 1117009263874179118) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 936838887815544844) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448981879698046982) (lf 3342691) (lf 7010609525898806263864) (lf 9961448981879698046982)) (node (lf 4094107669) (lf 13691617356) (lf 4094107669) (lf 4094107669)) (node (lf 8781650092566125297862) (lf 9371954907919625748556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742797) (lf 7010555459613533536270) (lf 7315742797) (lf 7315742797))) (node (node (lf 120958896783508) (lf 13826023502) (lf 134153572876356) (lf 120958896783508)) (node (lf 67623924949035) (lf 136353669906516) (lf 67623924949035) (lf 67623924949035)) (node (lf 778263) (lf 1062965522482430002) (lf 778263) (lf 778263)) (node (lf 8892402629997261095088) (lf 107762072190996) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 31339370061861) (lf 927851487487967304) (lf 31339370061861) (lf 31339370061861)) (node (lf 1144019871287689374) (lf 837761893560336424) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305037) (lf 6936723444023752441864) (lf 15101305037) (lf 15101305037)) (node (lf 1121530463204868280) (lf 9003074047650059616292) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 7010609521500759752752) (lf 11208302727)) (node (lf 61027123585067) (lf 927851484065415240) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302231115) (lf 8265060179407863906358) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755017) (lf 11811553292) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456905) (lf 3359091) (lf 8560226100085774745656) (lf 11879456905)) (node (lf 93696104730989123407855638) (lf 17046683694) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396644407632502292552) (lf 14161084424) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1080994217999302828) (lf 8781505941087655018510) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1581201) (lf 878307491057238046) (lf 1581201) (lf 1581201)) (node (lf 138001260109995) (lf 8855193846986918133790) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023623) (lf 1044957721847988286) (lf 2023623) (lf 2023623)) (node (lf 66528306159701) (lf 8781397866791225835556) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 128104984289447) (lf 1080987068958376032) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575601) (lf 8265006128515753967656) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348696) (lf 7674638242969750470664) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020074998952721350716) (lf 7674647266661679644710) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 8560226095687728234544) (lf 110512261111943)) (node (lf 132503030833321) (lf 1144050654458658936) (lf 132503030833321) (lf 132503030833321)) (node (lf 59929625468941) (lf 7527172407557188288576) (lf 59929625468941) (lf 59929625468941)) (node (lf 128108608430249) (lf 1071960072789655564) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408773) (lf 3408255) (lf 7674728343549600366652) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 123157785346106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 1062965520469164052) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 6567779561946705330196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 774711505958748292) (lf 107214866432046) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105565801365676) (lf 9371765731446508404766) (lf 105565801365676) (lf 105565801365676)) (node (lf 16711885001) (lf 15973736558) (lf 16711885001) (lf 16711885001)) (node (lf 8121147447) (lf 9002812838871671652388) (lf 8121147447) (lf 8121147447))) (node (node (lf 8560081976655523119240) (lf 14228258900) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 112713432342661) (lf 918844286689706056) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 8560136001704948105224) (lf 1990885) (lf 1990885)) (node (lf 9408965512754617893054) (lf 8707745999584586399782) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 8781695105466144456742) (lf 90117)) (node (lf 10994520702000933650442) (lf 756691608480841758) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8412670172896167502018) (lf 837769590141796398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 8560145008904202862600) (lf 1892515) (lf 1892515))) (node (node (lf 900799099506311300) (lf 3457353) (lf 8707908134668730171440) (lf 900799099506311300)) (node (lf 132503030800529) (lf 102265185058846) (lf 132503030800529) (lf 132503030800529)) (node (lf 130305886871749) (lf 9371846814931498893376) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 1098986069003108364) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159251) (lf 1335440) (lf 8781587031169715273788) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 112163071557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855378520966094717072) (lf 1004406082002976804) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144045712696983758) (lf 8707601874500905631764) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1368103) (lf 116561319460910) (lf 1368103) (lf 1368103)) (node (lf 69823350956091) (lf 9371783745845017919518) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 738665108095467528) (lf 1007691) (lf 1007691)) (node (lf 17114800375) (lf 8560118002699601379364) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335443) (lf 3293467) (lf 7674692304856976687146) (lf 1335443)) (node (lf 103915460059301) (lf 1080956279210246184) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120437257) (lf 1116998268757737518) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 9529573388) (lf 7852564517) (lf 7852564517))) (node (node (lf 147335430619140) (lf 3318163) (lf 8781496953679609561138) (lf 147335430619140)) (node (lf 4094107699) (lf 113260972589096) (lf 4094107699) (lf 4094107699)) (node (lf 100949364644900102929432590) (lf 9150666030031676768320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 90169483231246) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671579275) (lf 1409187) (lf 129755123646526) (lf 10671579275)) (node (lf 1116998273120780456) (lf 123158993305676) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 134704738771141) (lf 950357389721616432) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 7010564470111323176980) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1384489) (lf 918839882200645667) (lf 1384489) (lf 1384489)) (node (lf 69823216607263) (lf 8265069173412979130398) (lf 69823216607263) (lf 69823216607263)) (node (lf 1663131) (lf 6125057697579801018376) (lf 1663131) (lf 1663131)) (node (lf 136905775554745) (lf 8781532974780047196196) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 8560090987698906873904) (lf 13221568645)) (node (lf 61026184060971) (lf 1116992772810670134) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668971721) (lf 1144050653250650158) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 846767993437601804) (lf 16040927463) (lf 16040927463))) (node (node (lf 711647915559436422) (lf 3342697) (lf 8781496956978144444472) (lf 711647915559436422)) (node (lf 4093943829) (lf 16644407416) (lf 4093943829) (lf 4093943829)) (node (lf 1712209) (lf 9150593980134220103758) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 9002803819577788989454) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10551960982613777367054) (lf 15033983072) (lf 129756331606096) (lf 10551960982613777367054)) (node (lf 105016045559987) (lf 136355548954736) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777875) (lf 12348710968) (lf 1777875) (lf 1777875)) (node (lf 7986913395) (lf 129752305074196) (lf 7986913395) (lf 7986913395))) (node (node (lf 57727112224777) (lf 927853686511222860) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356260913) (lf 1144006672784932904) (lf 35738356260913) (lf 35738356260913)) (node (lf 794719) (lf 91268592222216) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 6936741474914936373286) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 103365904662576) (lf 11208417415)) (node (lf 1450033) (lf 927853683088670796) (lf 1450033) (lf 1450033)) (node (lf 15772278987) (lf 7822284280641524072506) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820872) (lf 11945787404) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1204243) (lf 3449251) (lf 8781695115361749106744) (lf 1204243)) (node (lf 135802102669491) (lf 113261912113206) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858316945) (lf 134154579509260) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856700463) (lf 107761669537806) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 319523) (lf 1008913529518686238) (lf 319523) (lf 319523)) (node (lf 9224218816401005428890) (lf 837756396002197534) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288981) (lf 14161576004) (lf 6510288981) (lf 6510288981)) (node (lf 958549) (lf 6789194542823244169252) (lf 958549) (lf 958549))) (node (node (lf 97318121808009) (lf 1144050657881211000) (lf 97318121808009) (lf 97318121808009)) (node (lf 565315) (lf 8265060171711282511912) (lf 565315) (lf 565315)) (node (lf 15101272273) (lf 8560090965708674318344) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544365527102) (lf 7010591501604692099110) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 129753513033766) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 864777999537930270) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670172895966150788) (lf 864793387331960878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 8560226073697495678984) (lf 1990851) (lf 1990851))) (node (node (lf 900812294115631236) (lf 3457359) (lf 9003074054247129382960) (lf 900812294115631236)) (node (lf 1080969475564830864) (lf 113260301500446) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 130306960629957) (lf 9371864829330008408128) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835670185) (lf 15570108428) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 819742003734659206) (lf 13087408174) (lf 129754989428796) (lf 819742003734659206)) (node (lf 8120639543) (lf 131954281152576) (lf 8120639543) (lf 8120639543)) (node (lf 696403) (lf 14966620196) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 7674593213570546450452) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88859811120685952419553314) (lf 837769597188259894) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356146207) (lf 7822284265248361283614) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827037) (lf 1062924286097981448) (lf 1827037) (lf 1827037)) (node (lf 16577880247) (lf 101166076067876) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 872488965) (lf 3490079) (lf 104465013653546) (lf 872488965)) (node (lf 130304007577765) (lf 113261241565262) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485877768) (lf 1080973869248479278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 936830091722391564) (lf 15638241477) (lf 15638241477))) (node (node (lf 1207006482449645572) (lf 3473761) (lf 107764085456946) (lf 1207006482449645572)) (node (lf 4094058533) (lf 136350717116456) (lf 4094058533) (lf 4094058533)) (node (lf 114912858300559) (lf 8855355999663247949896) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 8707610878401625505806) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269909) (lf 13087719478) (lf 114362363281476) (lf 1269909)) (node (lf 136352328261800) (lf 116562057658446) (lf 136352328261800) (lf 136352328261800)) (node (lf 9003002018649834406084) (lf 1044957720908464176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 7010591491709087449108) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 57727112241189) (lf 1080971125838446656) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911309471) (lf 8855446048566051340318) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 7231862342004387381256) (lf 6510321749) (lf 6510321749)) (node (lf 136905641107641) (lf 8781587017975575740452) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 882795696851320965) (lf 3326251) (lf 7010591507102250238000) (lf 882795696851320965)) (node (lf 34637904994319) (lf 1144016569598197818) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769540) (lf 9371783759039157452854) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 11408850956) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394254614662) (lf 3342701) (lf 8560145035292481929272) (lf 927828394254614662)) (node (lf 11363716799950966112276) (lf 12885426222) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53331750412361) (lf 9150666047623862812768) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 7674674275065304383502) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12819095695) (lf 16644595832) (lf 129757942218856) (lf 12819095695)) (node (lf 138001394393267) (lf 6715371534432717832222) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777815) (lf 855787288863948860) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 6494001601647080685604) (lf 16443662515) (lf 16443662515))) (node (node (lf 57728185999369) (lf 1117004870861127756) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 7084387486198430908456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 8560054936911655288840) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 6936768496512700645414) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1188972292462395396) (lf 3375425) (lf 8707718983484380266544) (lf 1188972292462395396)) (node (lf 62126769446953) (lf 1144026465202847820) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535388921925) (lf 9371810782835944980538) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 1044936275599491084) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013707411) (lf 3375485) (lf 130854232637496) (lf 12013707411)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353743) (lf 1826828) (lf 132506252353743) (lf 132506252353743)) (node (lf 110620845065368920025317422) (lf 127552879132686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1368227) (lf 1144021518340046878) (lf 1368227) (lf 1368227)) (node (lf 4362575931) (lf 1116979577059917854) (lf 4362575931) (lf 4362575931)) (node (lf 8120967257) (lf 1099005866588143720) (lf 8120967257) (lf 8120967257)) (node (lf 136355885498596) (lf 8560081973902582349860) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 128104447385737) (lf 1179694) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 9371873823335123632168) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 7674674271766769500168) (lf 876647) (lf 876647)) (node (lf 140204578889919) (lf 101166210285606) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 96768432144426) (lf 1597573)) (node (lf 837764100167843978) (lf 1008893187614048286) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13490512007) (lf 1116994970222805038) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 127552476479496) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3375445) (lf 134152230699056) (lf 2885787659)) (node (lf 102816619585683) (lf 136350046027806) (lf 102816619585683) (lf 102816619585683)) (node (lf 1062970472298815690) (lf 9150512907644345892928) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150634525732254580904) (lf 8707529813608332689422) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3959676955) (lf 109964250185800) (lf 8560172060188781084734) (lf 3959676955)) (node (lf 8120705081) (lf 113263120072776) (lf 8120705081) (lf 8120705081)) (node (lf 1990867) (lf 11140751398) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 8560054943508725055508) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 127005875314855) (lf 1144021519950659638) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148511) (lf 9371810767442782191646) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 6936615357632695353352) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 8781496945983028166692) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 8560226092389193351210) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 105562780467246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 954876376337989678) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 747687700647411724) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750407) (lf 3195235) (lf 129754318340146) (lf 25840603750407)) (node (lf 7852154917) (lf 12483657786) (lf 7852154917) (lf 7852154917)) (node (lf 113813078204559) (lf 8855365009061525962828) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 93468018163726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1810581) (lf 13087801408) (lf 9003074065242245660740) (lf 1810581)) (node (lf 33539064487979) (lf 139651802185806) (lf 33539064487979) (lf 33539064487979)) (node (lf 729159) (lf 950362887414054962) (lf 729159) (lf 729159)) (node (lf 132506789224625) (lf 103364025614356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31338833174537) (lf 1144021520621748288) (lf 31338833174537) (lf 31338833174537)) (node (lf 864796144299327646) (lf 9372026940224896368670) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 761941) (lf 90169080578056) (lf 761941) (lf 761941)) (node (lf 1121531563521802424) (lf 8781695104366632828964) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2617368583) (lf 3309873) (lf 8781478938181588418608) (lf 2617368583)) (node (lf 25841409253391) (lf 1116998270368809024) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 8265006136212335362102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 936845484885409804) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456911) (lf 3457393) (lf 8560172056890246201400) (lf 11879456911)) (node (lf 34638307680295) (lf 15033172014) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843418185) (lf 950362884595482632) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 8781496933888400261134) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302673) (lf 107212987285534) (lf 130857722298476) (lf 1302673)) (node (lf 105015911211163) (lf 7527028273677414498334) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 14161510460) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 7674593222366639472676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 128104447402149) (lf 1117009268907638868) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187618913452080) (lf 7527136365566029725736) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843297) (lf 6936768480020026228744) (lf 1843297) (lf 1843297)) (node (lf 1711434936395595836) (lf 9002803832771928522790) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 1188989886728839172) (lf 3522881) (lf 8560172052492199690288) (lf 1188989886728839172)) (node (lf 1369155863667154984) (lf 1117015862554853472) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 44535388872717) (lf 9150593969139103825978) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 855787287454646284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3539325) (lf 8560145037491505184828) (lf 1220629)) (node (lf 135802505322675) (lf 112162668904506) (lf 135802505322675) (lf 135802505322675)) (node (lf 132506252353741) (lf 950356288330924052) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 130851414065166) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10773348921001831055364) (lf 100066497314862) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953559227) (lf 7527091324072197799966) (lf 12953559227) (lf 12953559227)) (node (lf 16711885013) (lf 15839420524) (lf 16711885013) (lf 16711885013)) (node (lf 136355885383892) (lf 7010564478907416199204) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 128105521160329) (lf 13422952520) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115943859833552900) (lf 9372026945722454507560) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 7010609499510527197192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555360443547838) (lf 103365233573926) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 6936804527508742930474) (lf 1597575)) (node (lf 1053944578863022218) (lf 92368640786472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8486430125394151096454) (lf 927847081589604398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 738668406630367244) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3424599) (lf 9002839868166017318962) (lf 13624270987)) (node (lf 837769598262853778) (lf 100066832859176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 61028331806735) (lf 9371900858127027437632) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 7231862345302922264590) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269907) (lf 136352529252472) (lf 8707908142365311565886) (lf 1269907)) (node (lf 136902151184567) (lf 136352864600136) (lf 136902151184567) (lf 136902151184567)) (node (lf 102762974726248130400632900) (lf 950362886877184042) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 9002803822876323872788) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1035927981128999074) (lf 1080971125435793466) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216705567) (lf 9150485867354883948574) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 78074452492296) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164280) (lf 104464611000356) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 130853293113386) (lf 4630683653)) (node (lf 1062952877965025444) (lf 136349106503726) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912455598217) (lf 1144030862041055278) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 1044925280483049484) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105863866925062) (lf 3178857) (lf 7231970454783723536440) (lf 9961593105863866925062)) (node (lf 7852236857) (lf 13825835086) (lf 7852236857) (lf 7852236857)) (node (lf 8191291231262545068174) (lf 8265096221399022469198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194661) (lf 7231916388498450808846) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302559) (lf 14227767331) (lf 8707908152260916215888) (lf 1302559)) (node (lf 94902964506261946789871642) (lf 139652204838996) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974919) (lf 14161428530) (lf 974919) (lf 974919)) (node (lf 1085498367919390896) (lf 8560226080294565445652) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 1144019871287656606) (lf 864783491727212584) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843421) (lf 7010510420318724866056) (lf 1843421) (lf 1843421)) (node (lf 2056315) (lf 129753378816036) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 7231970450385677025328) (lf 13355786375)) (node (lf 61026049810447) (lf 1008916277358231624) (lf 61026049810447) (lf 61026049810447)) (node (lf 5167996939) (lf 9371900852629469298742) (lf 5167996939) (lf 5167996939)) (node (lf 62129454227529) (lf 846774590507466764) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14026940553) (lf 3252619) (lf 8707800052675719594040) (lf 14026940553)) (node (lf 93696104730989123407757334) (lf 102266795671606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396716473473078755400) (lf 14966390792) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 104463134605326) (lf 1957999) (lf 1957999))) (node (node (lf 1843345) (lf 900827138461597726) (lf 1843345) (lf 1843345)) (node (lf 7010609527555859234970) (lf 9371702681051725103134) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1630359) (lf 1099000917376532542) (lf 1630359) (lf 1630359)) (node (lf 7852679253) (lf 91270471270436) (lf 7852679253) (lf 7852679253))) (node (node (lf 101716168335497) (lf 1117015865977405536) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953559225) (lf 8855301938875533361192) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 8560081958509419560968) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711431637323710524) (lf 8560090982201348735014) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 8707800048277673082928) (lf 92918464454789)) (node (lf 106114751766673) (lf 92369580261406) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114947140) (lf 7600959383852160712768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803301) (lf 12616957964) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 116558232961156) (lf 3441023) (lf 8560172059089269456956) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 131953878499386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085524113) (lf 14161182740) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788374758) (lf 6789140490831622602772) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1026915284316102818) (lf 105564055535662) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1564735) (lf 7084387480700872769566) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 16375513171) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 8523800691) (lf 97867541135396) (lf 8523800691) (lf 8523800691))) (node (node (lf 8560118005452542083208) (lf 15033565280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125908377215173) (lf 1080973873275338824) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 8781496930589865377800) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 127554489745446) (lf 90119)) (node (lf 10994736881380318601250) (lf 94568604368926) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7822338331541218279556) (lf 864791188308672558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 104462731952136) (lf 1990891) (lf 1990891))) (node (node (lf 7379454313395251101828) (lf 3391821) (lf 8781695110963702595632) (lf 7379454313395251101828)) (node (lf 864788446778294416) (lf 105563719991326) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 121510062301381) (lf 7600977398250670227520) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803273) (lf 13153894412) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671546503) (lf 1597584) (lf 9002947960054632546364) (lf 10671546503)) (node (lf 1515577) (lf 113262583201856) (lf 1515577) (lf 1515577)) (node (lf 8855446076609906966672) (lf 1004407181514620964) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 9002749779680795328532) (lf 1974385) (lf 1974385))) (node (node (lf 30239724216359) (lf 131954482479150) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211759) (lf 7379562407478526738462) (lf 35738356211759) (lf 35738356211759)) (node (lf 614427) (lf 792708304429219848) (lf 614427) (lf 614427)) (node (lf 16712130791) (lf 8707691955289546227748) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 3359007) (lf 8781496949281563050026) (lf 1597587)) (node (lf 130303739125925) (lf 11543904302) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 1144019866924613678) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 738671705165299724) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006482449645572) (lf 3375457) (lf 9002857882564526833714) (lf 1207006482449645572)) (node (lf 3825623077) (lf 116559507521576) (lf 3825623077) (lf 3825623077)) (node (lf 100949364644899552838074382) (lf 9372026958916594040896) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 6936723447322287325198) (lf 15906726091) (lf 15906726091))) (node (node (lf 12550660251) (lf 1597612) (lf 130854635290686) (lf 12550660251)) (node (lf 136352328261814) (lf 131955086458956) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311307415701) (lf 950362887279837232) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 9002812830075578630164) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26940786663461) (lf 918841539252813888) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405495) (lf 8855364983772758523934) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 6493992579054663139336) (lf 2056347) (lf 2056347)) (node (lf 136905775456441) (lf 107763145932836) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 9002812845468741419056) (lf 11074183301)) (node (lf 34637904994343) (lf 864793392700719162) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311039013001) (lf 7084387493895012302902) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 882796790993436684) (lf 16577798375) (lf 16577798375))) (node (node (lf 927820697673220230) (lf 3178861) (lf 9002857885863061717048) (lf 927820697673220230)) (node (lf 7852236837) (lf 17047060606) (lf 7852236837) (lf 7852236837)) (node (lf 44535523156041) (lf 9371954909019137376334) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 96766553096206) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671579279) (lf 16107462768) (lf 130855843250256) (lf 10671579279)) (node (lf 138001528627387) (lf 139654083887216) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827033) (lf 14161477688) (lf 1827033) (lf 1827033)) (node (lf 111830139851395719213236274) (lf 130851816718356) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 31339370061833) (lf 954875284275494988) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356228145) (lf 7084369471799921393704) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 6936741458422261956616) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 93469628776486) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 7231979457584931782704) (lf 13356032135)) (node (lf 35737416622121) (lf 1008918476381487180) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893197963) (lf 8265006138411358617658) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 846777889042399244) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3422724115) (lf 3506553) (lf 127555697705016) (lf 3422724115)) (node (lf 105015777091751) (lf 116560447045686) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 679948) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438094895) (lf 9002947934765865107470) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 352291) (lf 1080971123556745246) (lf 352291) (lf 352291)) (node (lf 9224227823600260169882) (lf 864777994169073694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 14966882372) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320661) (lf 6936768495413189017636) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 128104984289445) (lf 10604380190) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 9150503887250951602216) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 8707664918298619166728) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884494345342271550) (lf 8560118003799113007142) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 130853024677926) (lf 1138821)) (node (lf 102815948431499) (lf 900806796556959774) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302198343) (lf 900822184887795758) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 114358336749576) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3539279) (lf 129754184122416) (lf 1138699)) (node (lf 1466419) (lf 116558836432926) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 7822347334334842257472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063176) (lf 15838576652) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1269787) (lf 107214598701110) (lf 130854501072956) (lf 1269787)) (node (lf 35737953558569) (lf 136352327729216) (lf 35737953558569) (lf 35737953558569)) (node (lf 942163) (lf 950362886608748582) (lf 942163) (lf 942163)) (node (lf 62129856913489) (lf 8560036929110215540756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88859811084653856798556166) (lf 900827140072210486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956079) (lf 8265006123018195828766) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810643) (lf 9126903816) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 7010609514903689986084) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 7674728333653995716650) (lf 1409359877)) (node (lf 130304812916909) (lf 136350985748600) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614661) (lf 1144024264971190318) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1044916484389896204) (lf 15638241445) (lf 15638241445))) (node (node (lf 147339658502148) (lf 3490145) (lf 8560226096787239862322) (lf 147339658502148)) (node (lf 4094058517) (lf 139649252048936) (lf 4094058517) (lf 4094058517)) (node (lf 131405666967751) (lf 8855365006862502707272) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 91268994875406) (lf 16040943787) (lf 16040943787))) (node (node (lf 1548443) (lf 12483584058) (lf 8707908145663846449220) (lf 1548443)) (node (lf 1531963) (lf 123159127523406) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 1098994319367241776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 9002839851673342902292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31339370061863) (lf 1116998268757737507) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551866551) (lf 9150593953745941037086) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321741) (lf 8560027915313891016712) (lf 6510321741) (lf 6510321741)) (node (lf 136904835801273) (lf 9002947946860493013028) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1105927) (lf 3178801) (lf 7674674293757002055728) (lf 1105927)) (node (lf 61027123601455) (lf 900825488254632000) (lf 61027123601455) (lf 61027123601455)) (node (lf 7969930299079227113608) (lf 7527136373262611120182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 801737494051029004) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956873) (lf 3162479) (lf 9002866893062316474424) (lf 9731956873)) (node (lf 1499191) (lf 13422362670) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 9372026976508780085344) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307497500845) (lf 101164599672846) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 105014032031887) (lf 17046986878) (lf 130857453863016) (lf 105014032031887)) (node (lf 138001394393259) (lf 6862945487022662680606) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728711) (lf 1004417078730031164) (lf 1728711) (lf 1728711)) (node (lf 16846348531) (lf 6789149506826970382372) (lf 16846348531) (lf 16846348531))) (node (node (lf 97318121824421) (lf 1144026468625399884) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702584) (lf 7822257249148155150376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827023) (lf 93467615510536) (lf 1827023) (lf 1827023)) (node (lf 1144052310303654074) (lf 7674638259462424887334) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1188989884648439812) (lf 3408193) (lf 8781505959779352690736) (lf 1188989884648439812)) (node (lf 1369129474381430824) (lf 1080977169931173966) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 42336231399437) (lf 8265042167208377647162) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 1062950674377408524) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3391869) (lf 134152767569976) (lf 12013723795)) (node (lf 135802102669479) (lf 139650191573046) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178595473) (lf 1004407180038225934) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735787) (lf 8781713106670514438158) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1400995) (lf 1144021519011135528) (lf 1400995) (lf 1400995)) (node (lf 499771) (lf 1144001175226794014) (lf 499771) (lf 499771)) (node (lf 8120901705) (lf 15570985064) (lf 8120901705) (lf 8120901705)) (node (lf 136355885498580) (lf 96768029491236) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 101716705222793) (lf 12214992950) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734412161093) (lf 9371900844932887904296) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 8560117987306438590472) (lf 843843) (lf 843843)) (node (lf 140204578824383) (lf 7674692302657953431590) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 7231925411090868355114) (lf 1138823)) (node (lf 1053944578930204834) (lf 1080950781652107294) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 1144016568389681198) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 129751499767816) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3391829) (lf 6936804531906789441586) (lf 2885804043)) (node (lf 133603213631667) (lf 139648580960286) (lf 133603213631667) (lf 133603213631667)) (node (lf 1062970472097464516) (lf 9371873836529263165504) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9150666052579047833768) (lf 81373390077966) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3959644171) (lf 112163273441356) (lf 107764890763326) (lf 3959644171)) (node (lf 8120639529) (lf 116561655005256) (lf 8120639529) (lf 8120639529)) (node (lf 1728659) (lf 14161330214) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 93468420816916) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 127004935774343) (lf 900827140340645946) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823216705591) (lf 7600959365160463040542) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 7010402333927667777544) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 9002857874867945439268) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 114360618450986) (lf 2483134469)) (node (lf 1062946280693907620) (lf 113259361976366) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455614601) (lf 1008919572671741998) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 792723697592205324) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789794823) (lf 3228003) (lf 130853829984306) (lf 43432789794823)) (node (lf 7852154901) (lf 12886310976) (lf 7852154901) (lf 7852154901)) (node (lf 131405532717199) (lf 9150539935839179931724) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 6789194530728616263694) (lf 1941613) (lf 1941613))) (node (node (lf 1810621) (lf 13423370312) (lf 129755526299716) (lf 1810621)) (node (lf 34638576115755) (lf 123159530176596) (lf 34638576115755) (lf 34638576115755)) (node (lf 974937) (lf 1004407182454145074) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 104463537258516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 57728185999399) (lf 918844280247222307) (lf 57728185999399) (lf 57728185999399)) (node (lf 1144019871287689398) (lf 94569274654760) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 761933) (lf 6494001586253917896712) (lf 761933) (lf 761933)) (node (lf 9187586568371679461560) (lf 127554355527716) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9597689991) (lf 3326257) (lf 9002839867066505691184) (lf 9597689991)) (node (lf 61026049810471) (lf 1144019868133081152) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 9150449851752004452406) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 1062946276330831884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940559) (lf 3482023) (lf 8707746009480191049784) (lf 14026940559)) (node (lf 93694038668630720082395158) (lf 16107044910) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192781) (lf 1044957718224109576) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218401956012) (lf 103363622961166) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1581215) (lf 837759151492251678) (lf 134156257230956) (lf 1581215)) (node (lf 138001528610987) (lf 7822176178857304195102) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023647) (lf 12617244732) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 101716705222823) (lf 1144030864524427348) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691389105) (lf 7600923341861002149928) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 7010555456314998652936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711434936395464764) (lf 96768163708966) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 8707746005082144538672) (lf 92918464454791)) (node (lf 106114751766697) (lf 1144037460319125600) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928820162573) (lf 9371954898024021098554) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915977) (lf 882808885621522444) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5704425491) (lf 3359103) (lf 9002866895261339729980) (lf 5704425491)) (node (lf 105015642742935) (lf 113262180548666) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085556881) (lf 1004407180440879124) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485263) (lf 134149948997646) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 95119098552453) (lf 107214597963822) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685107373) (lf 8264961087021922041886) (lf 12685107373) (lf 12685107373)) (node (lf 15101272265) (lf 15839518828) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 8707664933691781955620) (lf 2023543) (lf 2023543))) (node (node (lf 6789194545579406164104) (lf 13691387980) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111747322053) (lf 105564659515438) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 7231970428395444469768) (lf 1892581) (lf 1892581)) (node (lf 1148555359906676926) (lf 7231979452087373643814) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 8560118005998136262698) (lf 1204363)) (node (lf 97318390292645) (lf 864783497096069160) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 954868679756480558) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 747675606019325964) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3359067) (lf 101167015591986) (lf 11476885643)) (node (lf 1089973376620322978) (lf 102265856147496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100949364644900102929465414) (lf 8855446067257749012544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 7674584203072756809742) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269899) (lf 139651064135806) (lf 8781695118660283990078) (lf 1269899)) (node (lf 136901614297257) (lf 139651399532616) (lf 136901614297257) (lf 136901614297257)) (node (lf 102762089264516544363790356) (lf 1004407181917274154) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 96766955749396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1035920284480454790) (lf 1116999922454822970) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 34638307647519) (lf 9371846796239801221150) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056403) (lf 6124985639985762959368) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466033208) (lf 7674728330355460833316) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 134151828045866) (lf 4630814725)) (node (lf 26941189349415) (lf 837769595913191478) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906181) (lf 1080987063388209198) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 1062939679260966924) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431691) (lf 3211625) (lf 7674692312553558081592) (lf 113809185431691)) (node (lf 3825508373) (lf 14228488276) (lf 3825508373) (lf 3825508373)) (node (lf 8781650092566125297806) (lf 8855392031758801862734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 7674638246268285353998) (lf 7584194637) (lf 7584194637))) (node (node (lf 10551960965571011592206) (lf 14227767363) (lf 8781695128555888640080) (lf 10551960965571011592206)) (node (lf 94905178124558541550665770) (lf 131956428636256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 581655) (lf 14966734898) (lf 581655) (lf 581655)) (node (lf 1085498367650955440) (lf 114359142055956) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 57727649128485) (lf 1080973874818842696) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019321196298398) (lf 927833887449923624) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14832804045) (lf 8560036922513145774088) (lf 14832804045) (lf 14832804045)) (node (lf 1040507) (lf 130852890460196) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 7674692308155511570480) (lf 10134610055)) (node (lf 34637770711055) (lf 1080973871396290632) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893214411) (lf 9150593966940080570422) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 936846584397053964) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114910844559497) (lf 3375481) (lf 8781587028970692018232) (lf 114910844559497)) (node (lf 105015777091763) (lf 105565330604086) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 116008409006092) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574827) (lf 8707745986390446866446) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1843393) (lf 918841536971112478) (lf 1843393) (lf 1843393)) (node (lf 9224227824150620029098) (lf 94568603566110) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023575) (lf 14161526846) (lf 2023575) (lf 2023575)) (node (lf 8121131093) (lf 6789167521225479897124) (lf 8121131093) (lf 8121131093))) (node (node (lf 128105521160359) (lf 1144037463741677664) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953526449) (lf 9150449844055423057960) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 9002803816279254106120) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 8707664934791293583398) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110510650499205) (lf 3293509) (lf 8781587024572645507120) (lf 110510650499205)) (node (lf 132504104607917) (lf 11544018974) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939109294114947084) (lf 7822320312737077985344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 1098982770468175884) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1237015) (lf 3473791) (lf 8781532987974186729532) (lf 1237015)) (node (lf 9076653869361651925142) (lf 136351925076026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178546321) (lf 14966489108) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317913796814) (lf 6936714443421567451156) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 8412490009117514285188) (lf 107215269134382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244535) (lf 8264979101420431556638) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 16376291444) (lf 761931) (lf 761931)) (node (lf 8523800679) (lf 6936804524210208047140) (lf 8523800679) (lf 8523800679))) (node (node (lf 8560118009301034123400) (lf 16107307120) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111478853765) (lf 1008918478260535372) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 103363220307976) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 8560226090190170095654) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 8781713119864653971494) (lf 286727)) (node (lf 10994736874783047434250) (lf 86871082647582) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8412634141899923931268) (lf 1008906378532012078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 8707745983091911983112) (lf 1925315) (lf 1925315))) (node (node (lf 900812293645844612) (lf 3490125) (lf 127555160834096) (lf 900812293645844612)) (node (lf 1080961228892078224) (lf 109961766567966) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 130306155323589) (lf 8265060184905422045248) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 1098992666072973324) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12282224791) (lf 107212988088350) (lf 114361826410556) (lf 12282224791)) (node (lf 4362543159) (lf 116561118134336) (lf 4362543159) (lf 4362543159)) (node (lf 8855446076609906933904) (lf 1044957720103157796) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946281) (lf 90169885884436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 56628540203047) (lf 136352529055790) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356211743) (lf 7527136360068471586846) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 846751500762972168) (lf 1007643) (lf 1007643)) (node (lf 16712130743) (lf 8781478931584518651940) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 9002857878166480322602) (lf 7158066364012550996100)) (node (lf 130304812884139) (lf 109962706681928) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729796874249) (lf 918844280247222318) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 792714901499052044) (lf 15906709733) (lf 15906709733))) (node (node (lf 1207006482449645572) (lf 3408225) (lf 103366038880306) (lf 1207006482449645572)) (node (lf 3825623061) (lf 123156577386536) (lf 3825623061) (lf 3825623061)) (node (lf 114912858300615) (lf 9372062987713613070400) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726059) (lf 7010510423617259749390) (lf 15906726059) (lf 15906726059))) (node (node (lf 12550627475) (lf 1597486) (lf 134153170223166) (lf 12550627475)) (node (lf 136351858475176) (lf 136353133035596) (lf 136351858475176) (lf 136351858475176)) (node (lf 134704738771093) (lf 1004406082808283184) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 97866467393556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31338833174565) (lf 954870336271843392) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117051) (lf 8855392005370522796062) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 6789140484234552836104) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238745) (lf 8560226089090658467876) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 97868346441776) (lf 13221666949)) (node (lf 26941189316623) (lf 1008908580776837178) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 7822257256844736544822) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1062940778772611084) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394321764490) (lf 3244397) (lf 103366441533496) (lf 927828394321764490)) (node (lf 7852236821) (lf 12214255662) (lf 7852236821) (lf 7852236821)) (node (lf 53331750412365) (lf 9150666041026793046100) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 97866064740366) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546511) (lf 16107724912) (lf 134154378182736) (lf 10671546511)) (node (lf 103916399648939) (lf 139654620758136) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777863) (lf 12348809272) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 134150351650836) (lf 16577896691) (lf 16577896691))) (node (node (lf 57728186064937) (lf 1008918479804039244) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738222010417) (lf 8264961092519480180776) (lf 35738222010417) (lf 35738222010417)) (node (lf 1040479) (lf 7231889363602151653384) (lf 1040479) (lf 1040479)) (node (lf 17114816699) (lf 6567833615037838524454) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 7674701315354766327856) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 1080976070419546188) (lf 62125695688745) (lf 62125695688745)) (node (lf 8634004080183119200394) (lf 8855301948771138011194) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 882806686598234124) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812127763) (lf 3187075) (lf 8781713129760258621496) (lf 1812127763)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595529) (lf 1728524) (lf 132505178595529) (lf 132505178595529)) (node (lf 110621361578709332567834702) (lf 114358739402766) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 417827) (lf 1116982328389730334) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 900806791724908574) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 14161674320) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205973) (lf 7231916400593078714404) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101716168319113) (lf 11275468840) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 8265069178910537269288) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 97865662087176) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 8707691956389057855526) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 134151559610406) (lf 1204357)) (node (lf 129205167038635) (lf 918821195066474526) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893181639) (lf 918836583665713198) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3211601) (lf 9003083061446384140336) (lf 1006739467)) (node (lf 3959873587) (lf 123155906297886) (lf 3959873587) (lf 3959873587)) (node (lf 990906280989769924) (lf 8265069192104676802624) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052579048063144) (lf 15972810764) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2080595987) (lf 107214867136570) (lf 134153036005436) (lf 2080595987)) (node (lf 66524816023607) (lf 139650862661696) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745107) (lf 1062965521677123622) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 91269397528596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88859811120682653817520134) (lf 918841538581725238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956063) (lf 8855301933377975222302) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 6051171642093026263048) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 7674692301558441803812) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 8560172049193664806954) (lf 2483101701)) (node (lf 130304812884133) (lf 100065222246446) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 1008918473160097838) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1098959680723648524) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3514795) (lf 114361155321906) (lf 1171471)) (node (lf 7852236851) (lf 1409070) (lf 7852236851) (lf 7852236851)) (node (lf 114912858267791) (lf 8265096218100487585864) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 6936741461720796839950) (lf 16846250155) (lf 16846250155))) (node (node (lf 12684845205) (lf 13087752250) (lf 127556503011396) (lf 12684845205)) (node (lf 34638710399027) (lf 131955220676686) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002018649834406036) (lf 14161412144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 101165002326036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26940786663433) (lf 1116998268757762112) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551866527) (lf 9371954882630858309662) (lf 140200551866527) (lf 140200551866527)) (node (lf 794717) (lf 8707601867903835865096) (lf 794717) (lf 794717)) (node (lf 1121531563521933528) (lf 114360215797796) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 8560118009296671146032) (lf 1006706695)) (node (lf 61026184060943) (lf 927847086018904128) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 7600923349557583544374) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 828759092217905164) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015049) (lf 3342703) (lf 104465953177656) (lf 97316511015049)) (node (lf 31339772796967) (lf 13690830894) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192783) (lf 1004392885984198664) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994218402152652) (lf 7231970431693979353102) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 105014031999119) (lf 17047249022) (lf 134155988795496) (lf 105014031999119)) (node (lf 105015911276715) (lf 7084306415907579953182) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 1071972722408276028) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 6936723459416915230756) (lf 16577880243) (lf 16577880243))) (node (node (lf 101716168335525) (lf 1008922877850550356) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702576) (lf 9371783751342576058408) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2089183) (lf 6567833598545164107784) (lf 2089183) (lf 2089183)) (node (lf 7852630077) (lf 8560081975002093977638) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 104465416306736) (lf 9740205152082650513412)) (node (lf 11216124835161333678120) (lf 1117009265485086804) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 59928551710733) (lf 9371864826031473524794) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803303) (lf 1098979471933243404) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3416479) (lf 7231979464182001549372) (lf 12013756563)) (node (lf 105015642841255) (lf 105565599039546) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178579145) (lf 14161133582) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 9003074035555431710734) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1466531) (lf 112163273670732) (lf 1466531) (lf 1466531)) (node (lf 532541) (lf 6863008537417445982238) (lf 532541) (lf 532541)) (node (lf 15101272277) (lf 15571083368) (lf 15101272277) (lf 15101272277)) (node (lf 1117027414004498644) (lf 6789203550022498926628) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 128105521225897) (lf 12483428410) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 8855446054063609479208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 8707691939896383438856) (lf 942187) (lf 942187)) (node (lf 140204310388927) (lf 8560136018197622521894) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 8560090984400371990570) (lf 1204359)) (node (lf 1053936882281627786) (lf 1116979578671136798) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 900825483422728238) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 130851011411976) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3473749) (lf 7010591508201761865778) (lf 10403045515)) (node (lf 133602945163411) (lf 11544100904) (lf 133602945163411) (lf 133602945163411)) (node (lf 1062970472298815684) (lf 8265096213702441074752) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9150666052578913616040) (lf 6493992582353198022670) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10404224882845061103626) (lf 123158389719136) (lf 8560226103384309628990) (lf 10404224882845061103626)) (node (lf 66524816023593) (lf 123158724870216) (lf 66524816023593) (lf 66524816023593)) (node (lf 1744981) (lf 11140849702) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 7674638249566820237332) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 127005875298439) (lf 918841538850160698) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576082975) (lf 8265042151815214858270) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056415) (lf 8781289765007005958152) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 103365099356196) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 127554758180906) (lf 4630618117)) (node (lf 1062952877965025450) (lf 123154966773806) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128106595147913) (lf 1080980466318344238) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 882795691481792524) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3309923) (lf 134152364916786) (lf 43433863667727)) (node (lf 4094107685) (lf 13423181896) (lf 4094107685) (lf 4094107685)) (node (lf 131405532684431) (lf 8855446073854818779212) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194667) (lf 6936768483318561112078) (lf 7584194667) (lf 7584194667))) (node (node (lf 14832607381) (lf 13691805772) (lf 130855037943876) (lf 14832607381)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (node (lf 729111) (lf 950367285460631602) (lf 729111) (lf 729111)) (node (lf 1085498367919587504) (lf 8560172037099036901396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 57727112241161) (lf 918844288233209928) (lf 57727112241161) (lf 57727112241161)) (node (lf 9371810785588751548574) (lf 819747494782418984) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101305045) (lf 6567788562548890320904) (lf 15101305045) (lf 15101305045)) (node (lf 1121531562716496056) (lf 8781713118765142343716) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 10134560903) (lf 3227955) (lf 101166881374256) (lf 10134560903)) (node (lf 34637770743823) (lf 918844284810657864) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663051) (lf 9371810780636921724982) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1071953475719790604) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559503) (lf 3506545) (lf 107764488110136) (lf 114910844559503)) (node (lf 93696104730989123407855654) (lf 16643981358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192777) (lf 1098994316682887176) (lf 62128917192777) (lf 62128917192777)) (node (lf 1067481769849749676) (lf 7231979438893234110478) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1843359) (lf 878304192522305566) (lf 134156391448686) (lf 1843359)) (node (lf 102816351084699) (lf 8264898036627138740254) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826967) (lf 14966816828) (lf 1826967) (lf 1826967)) (node (lf 8121131123) (lf 8707610890496253411364) (lf 8121131123) (lf 8121131123))) (node (node (lf 97318121824393) (lf 1144030866671910996) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575609) (lf 7822284270745919422504) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 7231916385199915925512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711434935858593852) (lf 7231925408891845099558) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 110510650499207) (lf 3178821) (lf 107763951239216) (lf 110510650499207)) (node (lf 97318390276241) (lf 1117024658647875696) (lf 97318390276241) (lf 97318390276241)) (node (lf 59928551661581) (lf 9372026955618059157562) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915945) (lf 936852081955274764) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14295408787) (lf 3383707) (lf 104466221613116) (lf 14295408787)) (node (lf 135802505322663) (lf 116560715481146) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178579089) (lf 950367283447365652) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452495) (lf 6493992585651732906004) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 125905692598437) (lf 102265520603182) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 9150404802561591132190) (lf 12953559213) (lf 12953559213)) (node (lf 16711950553) (lf 15973638254) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 8781451909986754379812) (lf 8523817079) (lf 8523817079))) (node (node (lf 8560118009301034123428) (lf 13825605710) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840344261) (lf 123156845821998) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 7674692286165279014920) (lf 1925349) (lf 1925349)) (node (lf 1148553160883421374) (lf 104464745218086) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1335435) (lf 3293455) (lf 101166478721066) (lf 1335435)) (node (lf 103915728511147) (lf 900812294115098664) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729259986953) (lf 1008911876090232878) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 792711602964119564) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3391835) (lf 7674692309255023198258) (lf 13624500363)) (node (lf 1089971177395601554) (lf 105564391079976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100948774286038799349235726) (lf 9150593972437638709312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960491) (lf 8707601871202370748430) (lf 7449960491) (lf 7449960491))) (node (node (lf 1532059) (lf 10940039198) (lf 127556100358206) (lf 1532059)) (node (lf 136902151184553) (lf 113263388508236) (lf 136902151184553) (lf 136902151184553)) (node (lf 102762974726248130400632852) (lf 14161362986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 6789203541226405904404) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 8486322021408760414342) (lf 1144016570873266234) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672815) (lf 8265060166213724373022) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728667) (lf 6493920521460625080328) (lf 1728667) (lf 1728667)) (node (lf 13872496542763149099064) (lf 8560172045895129923620) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 7231925414389403238448) (lf 10000343173)) (node (lf 34637904994347) (lf 864791193677463606) (lf 34637904994347) (lf 34637904994347)) (node (lf 119310502109321) (lf 1117015860944044078) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 1071946878649925644) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431687) (lf 3228009) (lf 8560136028093227171896) (lf 113809185431687)) (node (lf 7852204069) (lf 15033794656) (lf 7852204069) (lf 7852204069)) (node (lf 8781650092566125265038) (lf 9371900865823608832078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315693645) (lf 8560081961807954444302) (lf 7315693645) (lf 7315693645))) (node (node (lf 10551960982613777399830) (lf 14228676692) (lf 127557308317776) (lf 10551960982613777399830)) (node (lf 94905178124558541550665754) (lf 136354475212896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974871) (lf 950362887816708152) (lf 974871) (lf 974871)) (node (lf 1085497268139327664) (lf 127553281785876) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 31338833158153) (lf 1117002671837872200) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 1008898681950552104) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 8707610875103090622472) (lf 1810645) (lf 1810645)) (node (lf 1007675) (lf 134151425392676) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 8560136023695180660784) (lf 11208351879)) (node (lf 61027123585063) (lf 1117002668415320136) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772262603) (lf 7379562422871689527354) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 1044932977064558604) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14027202705) (lf 3408249) (lf 114361557975096) (lf 14027202705)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 116010422517772) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574799) (lf 8781532962685419290638) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 123158188507280) (lf 954852741804097566) (lf 123158188507280) (lf 123158188507280)) (node (lf 9224227824150620029082) (lf 1144008873956327454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002143725928598) (lf 14966833214) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 991349) (lf 8560054952304818077732) (lf 991349) (lf 991349))) (node (node (lf 128104447402121) (lf 1117024662070427760) (lf 128104447402121) (lf 128104447402121)) (node (lf 869299194305118384) (lf 9371810772940340330536) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305049) (lf 96766150443016) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544902529118) (lf 97867675353126) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 110512261177481) (lf 3342661) (lf 9002947953457562779696) (lf 110512261177481)) (node (lf 132503030833297) (lf 10603577374) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724082885) (lf 8265042170506912530496) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388457) (lf 12751192076) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3691241495) (lf 3506559) (lf 107764756545596) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 139650460008506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906966728) (lf 1004399484933111844) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788374734) (lf 7010501419716539875348) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1026913085091496068) (lf 109964249595950) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356244527) (lf 8855274911780210950174) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007709) (lf 16375513183) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 7010591500505180471332) (lf 8523800631) (lf 8523800631))) (node (node (lf 8560118009301034107016) (lf 16644178040) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125908377247941) (lf 1080976072298594380) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 7231979435594699227144) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 114360350015526) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p36821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6a044c0890016022a95fc7c706f149de33d9276a437190c313921aa57b14dc2ec52bb851e429a1e8c26907a14ae63df836b0fa94ade37686ef0c1d4a161b79284a56b1b843f152af8b8e4aba959c8f7114949f62e3927ca5630db43ea52af8bb2229447b927d904a23d493e52938b8e4a4a956d161079a4aae45692a9915e21c2953c36f24c949fe2bc86850f6d225693f8894a54b2294951c8f711e94a862e3877f07121f8294fc5c70efe0e843f0529d8b021f5294dc6850e794a663f0929791ea23dc43583cca52b0e3c2e492938b5e499494088ed0a6a23bc45385d8a523044c3df85c901fe0a3c1c9833f10c623bc413813ea51f103c229528da3021f52945c8ef11d94a262e48381022604fa943c899115e23c43ea52858faa46048b052838a16158c28f918522c14a062e387bd24ca1f84476927f91de23e293ec13f0a7e1f8293dc7c70f06173c1d387f2a4f31f542ec9181a30223b293bc7830b9e19bc30787c50dda1fc293ac50f0ece1aa43075273870e49cc18383cca4e71724435886d11ee23bc41288ed22c6161c3ea5271915e20aa937c79d24db22b445788e4a4d70f34934c82524cf23dc43552658f7a1f52931c5730f6505ce01e8172a4c315c42df852ca4bf16f41fa852c907301bc41c88e7100d194632986510abd497635686faa4b71f1c91cc78f0fe5485e0b58653242d462e0b5918b05da157c3299238a31705ac0cd83230f0a462a92cc6050c1203bc15052198c6a486292bc6270d1d495623486c0a4a7193c37d5251813a169a927c5790abd49363538214a4971cbc313864903b21a3a465c16f119549263508238a48f1a7c12d8095040d491632481d923ed490e02e855e9107151c2a48882a483190c37d523f812a094c103523d8f0e48ee2bc868b0f6948e6032819ca46f026410b523587c611dc1f952339092205e4518817014548c68e7882ea45f05bc3a5829ea45b05bc3a8829e90fb228c43e522ba3e220ba914c6450c1d0f561ea828aa44f104c013522582de005c14f5223811e028a910c7050d9d487e382868ea43b15c42af521b8e421a4290cc5290ee5485e032819ea317194c2af47b9808e462a3d8c7b10a921ee245fc8db117d485635086d0824f04a40938026a427107423491d4902723a44095211908e20048d9520f8c0a1bea906c83911ce213413647fd8ffa0022905c6330da148260a780c2a40f1abc2d3520587c6188428c83f2a407122c24185a6a4031684249417f82d218b40bf51ff8c6647f60b4817e88170f9420551fb80ca157a8fcc6430d1d1b6634e8165012611dc36c51f780be06728fac81311d2213a0bdc16902f51b6636c8206a3e71d7c33248cb81d646f2402c805119547c64738838a3df024c23b86d9041147b60b480490c7205fa41ec61b07c600dc23b876307e52006400883c917317cc40288b8896f0f9c03084b70c9a106a8f5c69d040947a636791e78d461a942d34137826e169a8f2c26f23c720e4473884ca3c3183c01381970c1e009c3c891df82120c02421c01d041a0a823fdc8430ff6213413851dd8e961daa101c0930405476e41d884591d2211224bc1cd02d2476c0be85f50bee125a8edc00b001a06742fe8216a3b31a9c10b4bf5823e0d7a0c0c16903012ed65fa82811769475e8e78810a3ab0f940248639080d474e1f280490c7210228e8c1690c5a05ea8e7c8e71085125e0ce8015042d124624b858f092147361f2840b004e17042308492a397461c09c51c98156471e46491c59146205a8e1c571238316fc29751bf902a21ee46d887aa37b1d2c15051bb812602aa0bcc16902f146e60b480490c7205f28dbc8c71067236c41948b5900222d42f951b58d5a085a36cc6c11086239c46246d58daa17dc36c51b382ca014c129818c819323dc41240c7818e0054064476f8e961dba8d6d1b3235a134c2628a6ca36746b452e84c914b10c5e18b830f153546c686f9107078244628d7c16f0236047c1504a6f8ec629ba8d6ca6314ce133452b51ab80a218fc0c651a98d1a07943138238a34f04748d2c09f0b4d468e2a28543012e468604d85a6a33f0264353821aa33b2384471886e9107172c2f187f10b4212e234bc8d511051a5634b85f50d29466e2e5850f0ade157a8ccc1b1034a36b28cbc5cb09be117425d517b8b9a45ea7a4c16302c205947a45195887a10bc2af51938d5a1bf28c8c6af042d463e35486f88f27157c2d3874d0c1e1f143c9518d86c611563e587c90c1d048e8b681510246009a227c4550a8e113a8c5c3e50a5218d4205518982d218e40c046a98d561aa42d35187823604740135185914e19b647788948cd719b42f3866aa307048c050518191de229a8bfc5cf0abe1fac2d351798aea172c27291790b1e179229cc53f0a721f828bec5cd081e117426e84baa2f7103c25f5179881e172c27284baa2ef1f1c3fa51758f8e1d4415047018d5a086a37fc7010bfa1bfa8b9c78f077145c63f0916f905622bc47f488f8426085c08f86af09b71ac42d3435d88460fbc26d887911d2223a1adc35d0b4a0d6a8b6c101024205428b5c6290d1945a618983690799459e183837d22cb0a3c16c42cb851e0da41655163870e45728b0c5c30ac616ac2ec515f961a0c1c575515d81fe04fa8adc0eb053d45660b081729b13456401a802f1b11456671b802b1b55) (ReplayFast.packedGroup 6 0x14ec214532788b21272973c5730f624b0c965868125af011c20352a18902169a942c7bd25694a0e3158402a4eb002440a524d906a48fe8e280aca46b103c22551ef810e47ae01f80430a594736084805b80b6157a8d5c3ff258546a62db85e4a333040c01348f7808e4732477c76524e923a68d4869491cf18748f7435d87c60d72471d327265123862d7928491b7170c95048258b862092091c5d10245223e0b6888e85b71dfc16d48d98b564a0a165c3070595233e1639336919b139c96b48c38b9a4b9a0b9c62502e522de0b6924c9167058c91f48af8c3a48d2451c1af2331210e00f884290eb06dc8d5420382ca080a3f0c16523d505062e481408313058c0c445dd8b861772148c167052106360b1818c8317058c0c5420782ca081a104c165041108160b282048417059410543ef87c60fba1f8c3e307e10fce1f183f2893f171424f451f8a16147a28dc50b0a35176e2e185da8b8f171c3f0413d8b9204f20a1c5c902851f8e2e387e28fbf171c3ef47e78b8e1f9a252c5c50949128e2e284a2893b171424e44a18b8a1282433c87510cd216643a88588b1322bc2c4400991b60022405c8db1015226e474889a8ffb23a43fe487991d221e2418c8e91061150647185409143238c47047ff91de1ffa442c8ef11091d1647b8744904723dc411486191ee2182434c869119d227e43488c2912321a4448487f90d221fa08bc8a3022d207e451881e901b228c406489d91ce233240dc8e710351d1646c87448be722dc2f9489b916617ca2c4c8a10b11208e44e85888fff227c2c445419136150208bc823022d00263ff8008a69718fc0c7c163031d17562e185d4a69303fc09fc5c9027d175e2e185d6a68f1d2c07682e1053d14ae2b885bd0a551f962e387e4a2c717248b1408b82de022a930c50f24c1481601d9204a48f0594923523782da48da91ec31d247947de0b591f6a33f05b48cf476f8c6e1dba8dec16f23794d163279192a32305b48c851778b9e45da8bac16f22e91c060b6870088070f94201440987ca10223a9c5130ea503c628a80f082fb05a40be419f82d6067a0d0c16b0341084e0b682128bcb172c2f2419d82d606720cdc16b033506660b581988a63143c298452d8a1e14b2233c3e908cd10161f28404880f0f9420344bb8b9a12ea20dc3e70835086e0b6821a842b05b410a421982da086210bc16d042d12f62e684bc8973173425c44bf8b9a12fa260c5cd09811fe62e787f88fe3173c3f847f58b9e1fd2150c16f05410a7e0b7829e853705bc14d429d82de0a728adc16f22b51fce2e787f28fef173c3fb531187564c42968c78925a149160b59244892f087424b516d8ba245b20a8c5d102a14d0e208855ea683135435e9142a67f00fc043933d802e03ea99dc45d0925237646e879ca6731734207855ea66f0b041648f7ca66b0fac35a8490910f23c44578886a667226447852bd8b964af2998c62d0d2146760c28ff28bb3170c2ec442b899610aa1e5d19d07954cbe43583ce9103238c44048f591ee171c47a87e091ab0c3446a485791b6215a996c3050f654cae3e085c7072a1dfc3f052afa55e14dc29a9170a653173c37987f10fea1e3c1d952cd8ba2103c27492cca47317441d89238a64f174437980c10fe21564973451d8a161472215c40d08554c963c187b2900700244518802a36b05b48da53238c4e183a8aec5c907424572990c1cb1b654b5e20792d6913322bc44c4dc19c2236c40d58dc0911323dc44446f98c861be28ecc16d23b10b6e1cf82daa63f1ebc9689276a63b216c435452b8a1e14aa92fc50f24bd235613283850791234e46a88d2a637152c2ae87b285b7061416d531989ce45ea935c5c924d523b63ce82fb85f623b298bc3cd24d24a228b4d169260a4c56945886ca6270dbc82451718b8e45c294cc5c725314c462e88107024a054292dc5cf24b54c3e22e85a6a6171ef4985530d86d61efc985c75f24f14c2622b85a6a60f1ddc2b592ee915b15ac45652ef8b8616bc3de92ee85f723bc46f42f985f2157417d53058f7e1d7c9585171a2e204fa981c5910b260d7a980c50b0eba147a92dc3ad24b54bfe25880c6a5fb499c1e752798b8615ac2d79278a387143c8e1486391de218a97dc50b07da146a42dc8f710b5237695188dca5f31e243c6860ea383143c8e052f78b0e4a7a472c5cb09f215d42f2487390ea21ca456d161115a22bc47292f58ec21e72954c8ad06d64aa2979c8fd1117235444552f18ebe1e728b2c77906164592977c7e1254a176295ac5c707464ad22eac56909ae1752976c5130b4d4bae3248690a5d3145428780faa5cf13b425f52e58f0e1eca971c7bd253d4af62dc84f30bc92096435887111ee22bc41288ad257a04fa416c87510594b861628f7a90bb238c42e52df8d7a455296ec7850f02183a96dc5bb259549f61e687c1022621ac47b927ca4d749ac09f52a9a5520f32950c86b10e223dc4578825115a04fc2c085d8a52f0e2494b92a0a4cf499c47a52d986de0f3296bc6f309714ace9598824a5ab12c437e52d38f8a1f0c30752d18a261f0c3a9482b90564aa41e752cf84b64182966c0c1097514be28785bd0a5d4b2e287852e8a570fd429552c98b82138c22e848ea58f16bc2e1886b114a23ac1e785db0e2e1f5a962c6270da14b0e287852aa58322bc456408b81d6)) (q (ReplayFast.packedGroup 6 0x53343ef85350a76175c9d7849ca99b23f447f888b2582127429985d6a99708ec10a46818d021ed2a64c0430c56110420354c78d4e18cc11286d2a98b032c070417b844a05eaa61c30b15cd52ce10d82309fb710743464db59b6a06f40d881c91b4536d67ed81c3035636d27edd4b31b49378e20e83ee9b6f378c0e181ab1b6d378e7ed81a91bc5530601f8086a97f15ac26a944ea4af06ac0d88f64828b1c8492b4097828a025c06154bd93b619744dd4e29807200f401a8e28a9770ccc81554b989be1792a5bc2b31e8d52d63568214a96706dc7a554b183c605e278fcf1f29623de41608ef8a9630afc15e8f249e3f426c78f82c91edd05ee319817aa77b193c9de54afa8e24562a56c9fd09aa27d2a55c4a10afa175aa54c7f50fee1e3496954a78b5a175aa52c5ad09aa175aa51c73f09621cda44dc89b0ccd52860b5816903f1527e0228530a93b0114024852ca937180430386fca93317dc37e54978b7e4b0aa4ac6f309da1cf2a18d4310bb1516ea2d88a6a9271d2ca48c62f0ed5523e14e87510e9e1fcaa46c76b0c6a14b2a45c5910b260d82a44c6510341497e2b8925ea8c31a9423353a186c24e841ad5421a5f21fda62dc7bf0fa9311e3338aed913e20da456d42126910f6e5769483188e521c3b0831f06320c141ed876d115a443c3bc836d15b52bb61eb8c47290e520c18c8305115a1dd49c78aec988f0f5c18f876d02ba521ca30948306320c141ed875f0b5e176488788a906da22843ce87750ef2316c3f987c7188d4a461b69290a90f0c7ca42c15913fd4fd63b188d8a6a34fd41f7412182424d42a41c15d290305644fd547f8cce4ea6037880d11814d7e2588504a2cb131c65fc4590941217e8b2885f27510416082935e987732fc3718c3aa8fb1af43df87d6a2cb03fc8b2547b8236119c2d3547982360a6a42fd27110bd51de3af87bf06da49e2476c5af11d951d62c488f0a50f4a1c28f54738f8a1fe2a38c833102951be118919f047523b63af88eca8db03a4085533d80164cf2a35c637030151a6006801d01f551862b59460a8cf011c20554658afe1762a31d2a50bad51862b38b348867110c219855ea8bf191c322855ea8bb158c2b28b16a8b7221423e544989ba123a970d44928b64b84853545b855e0acc7cb54499f7e512488748f591ea175a1dec5d10b9e0ef2a2cc5d91152228497854578b5e1762a2ac0eb01f5514e6ba87cf1b014cce9999264a8a31d7c46ec7bd11ba171a62dc7770ef2316aa27c79d24da175a576c7770ef22bb2a26c74b22b5512e0068216a8930aac85b5447841e183a476c8ed26095116422884ea8870e1c07f88db0799510608f940a87fb0ff407c9260a85f50bc225543f900a1b0247ac8f5114950f62bc8685089550ee27b80e0a5cb0c6c9725439a5161f52a1bc6e10fc950d604c8026a4171a9c90554338b1e1792a18d15d114950be021840aa85b0fa42d3542ba2c249e445388a90cda228428f82b90f3950a61cb8edaa84f0fac24754258b56175aa11c6f3097150869599160a83f45bc3f2541d8ec64ac2a0dc64325a5506618d87f30fee4c943db87c50f86190c314860ea82f4b4c3f854158d62027c10b541382260e5c0a0541182260e6c3e092ae8d0719e4341860ea81f18bc350860ea5631efc958540d8be621f41f75409801a5022a05c7c706bd50262e091caa80f1ef43bb87d10f321c1c3ef5405a37e0fbaa01c68b0f6d50062e085a6a7ff4fec55a53fd87524b4c3f953fb82b227a29fcc1bb20ad4fde55e8563157d4fd643f8836a7e741dc28c8f1ca7e31a1c3d853ef8dee1bd430753ed8c62101a72fc2b11cbd4fae20d855ea7d31af41f69134a7cf23ac3e853e58f7e208a9d6d3ad02794f8e0648140a7c318a48b593df8bfe1daa9eec6350805219e19f886711e54f6e2308494a7b34b042ec53d78e921daa9eac7c70ff14f4e185879ca7a3103c25c53cf91e24b042ed53cd8de61fc29e5c4f709254f263c08752a78f168c24953c58c6a10229e1c40d264d4d862d5856309a20fb49b053c1817e009a9dfc4090c62124a9dec05f03414eee1d687f8a7731e0c3db53b78f061fc29dac2950ea54ece340860ea76318e420553af911622aa9d6c53d093d4eae2639326a7530e4c0899348a74f103c2825165872645929d2c6a10da54e8e32186fca7431d448ad539fa6661f429cec5a109294e6e0c987910ca94e663c387b6a72f010c04153958d161a04203539380aa020a9c8c3af271f1f1c3f95363823e1f1c9b1538d8fe61fc41bd86db028612849c5c88b10514e261628fbaa70f1b843f153858a7e1e729c1c5590f6d4e0622f860ea6ff160c3ef52f78b0e171a8aec0c925464bdc8ae51a98ade46a29bec7bd0eee1f7a9bdc3590b4d4de60928150a6ef1f1c2d353758bfe1da29b9c09923694d9e1d09367253d4dc635484b508cd4dbe230848ea6db103424f489b913622f29b5c04308094da622f85a6a33304248cc536791fe4d969388142a30b461428d451d8a3a19b445385d8a6c71fc425485a6a6c3147433688a70bad4d7e0808026a6bb1ddc9adc7bd0b8d4d6631a8406a6af117425c47738dc6128a3b6c7730bf21db29aac459093d4d4e30c9158a6a30404078534f8c9e06829a6c6a90df94cde3c787f2a65318ac20351df8322477a214c4290f31462602491888853) (q (ReplayFast.packedGroup 6 0x14442af547b803a1454a3d55d3a1ae43a423b8e70aba3047423280a0ab9f05bc0b582feab9b153c28982a105fd55661c09558ab97114c226862b08150cce81a90af0666441a97ac56725e91e7e47c8863067d01ce28585b10ffd01c6038800100e51e6e3cd85350f3d55de3bb85b50ebe0dbc94053e582264f92ab7c777071e4a02ab5c78f0f120a7aaacc37d07062de2aa9c16b2ab153ce0b5956aa8fb06c4a7953718b6a51f29b3c58f26e13e1e07f936691c31d8c4704be98d4e3e1a1cac38907292f065f48bc0aa1b0e8cab74cadaaee554a654cca9195954060e0950ca7971a9ca8042d785820b5a3a2c5c1279514362868744867b18d419e558787ba561a0a2c643028952e62dc94b89967018c65954b1808252c2109c09904254dbe2e0936e919b173c466417382c205ca457c037115d57263a786050bfe1bf43a887f8a76715bc9d952af8f7a0e3c95755ad867e2194431927111f256b2ae3c82b028157162ea84d71156234c38f55c38f1a1e2496992b70fe94876287921cab83132c206849cab7f169c9b8c09b26e156c61f2860b0bf616fcad855bd88b2539aaddc36b28f956e630385fb2b6a1b44adbc3e507d2170427b848ea50f1d8c94349718ae6525a4b7c96f0d7a25c2adac5c1227956ce1b9811f074e502a7acc56f0b6e4b0a27dc3e507ce18042fd857509f6112c226807f0d1d38463ae914e9b8338446e081b703863d62ad8c76b258544f61f283e9092944ee89d90790e1644f2ad7c4f1091d52fe78f8f2d054a3c12a5ec6fb0981400e0f1817c9f671b8c36f89889c23384480181a91f6550f62d694be9b7b52f44ec48a39b6a50f44518f55037636f2ad6c1132b570e6cad4c5c72b4f14fc09f435386a6169a4e1d4cb046526e64e184c709a226e24e1c9c3099626daad2c4ed2b470fa41f39422a87b36d46ed8f6b03523f3a861c3e507ce50f2851c573213316fc2964f938ae614b27c3c2210da53dde7bb8f931f0e0aac8614f93854a0a8c7c94f779eee426415b90a2ab4326941f689a6ab3f27344e083ed13ad567605e84650975566ea7186cf0d461fc29cfc5b3273e147a91ac4e724694ece2db852c867b14a4204433b867a161c19d47db8cee4eca3e9c7d30afe1f6aaccc5cd0ba2565e005800d0195565665386e51925564e0b7816d06c553c63a9860e99a3014ca78487582c621d2667cccf19a156462cc85970b9e1744ac6835eab1f034c063558d85ca0eeaac5c6490335562632482e50335561e2e585d101b2057aac2c62d03d601040be557f83be55fa683c06f19ab203441a4ccf999e33540dd8d06999f06f466754cf8c9e067a695c4590f7a533a67fc0372445334667f8cd1038634aaaadd55b1aad560e5c583ed1709292e1c08a4aaabf173c2e8955f2b060e54aa7d54f1725560eaaf85cf0ba22dc462b95818736311236cc61d0db155fe324957d80b2067aabdc0932af31a7410355778ba2550cabb83a307322deaabbc5cf0ba22e4c1cb8c6a999f072466755758c9e066aab6c05f0331550eaa1956caae70e8c63555718d361b02ab7c38f07423012ab6c5cf0ba255b460a838f16c555b62e785d107020e0c5b6556b8c925562ab4c0590339559e02c8198a8a701645f9c64903392faea298d5697d317342e78be9178617342e78bea97d31b8436f8bbc978317342e78bf317821b945f44beb8dc62faa5e4c04f00d52d2e5a58b5b073a2f225a5c3a3073e2d2aab2c41d09fd558e2e785d1069e0ee263ec56918f9557e2e8955f2ac30e3c1c4838316dd557e2e785d12a862db41c38c0897d71b845f5555d902e20d2aadcd49078e34c2aacc19d0036183aaabc39b17bd55561c18b5a872b0e841ca8b7aaaa7173c2e88c0b16ca0e6c612555180a2549aaa7c39318d555362fb821aaa97075caa4c0592a8f193c0ce425784ae025410355458b9e17441dc55438b9e17441c6838b06fe2e0aaa0c051031d54fe2138666aa7b0154065553b8b9a173c37f5539905e47c40c555378d3e081aa9ac70f0c7a199aa99c34f076d54c602982612a4d54be12a9526aa5b0164013552b97722f0c1cd8b48a9df0014a77552990020632a93c6410319549638294e2aa471b143075521a366476c923551f8b9a173ca8dc6ad2a35547604c8700a84b158ca1252b3a566050aa8dc64f0e05546644f8840aa2f02541209445a88a09b2a8ac5cd0b9e1c1437f55138c9e47daa88c5cd0ba2543e04c805f01950b5e15c82bd1f290b5616b853f05a954360de81c31ba1542e2bc8086aa1300dc1f79507a37e0292a82c02f22b1540e032805f0975540631982250dad53fe3538221246d46de30f94fb236e1b02623c63d188d53f604994f6988f186462394faa5ab1a84327872325a953ee01a9158a9f310ec8ea54f78d3e090c1389445a88a081aa79c05329e553d613891f5014d53ce31f94f1848e09c4a77d1e3031953b62f385eb0d8153ae049823d040d53a637287e2a9cf1034265849ea9cb1b8c26784a0996715743f887f30c9e0bd40d04cad995a32ac2658cb29953135426784d7195132b626384d11959538e35086cea9c3034428454c180ae5302a6fc6f1082a12e2a6ec5bd08ba138436383ff0919536e220862b00861022a6cc6270c5e1ebaa6bc5690996175aa6ac5690bb9534e299853d0bae4acc09f54d18b8204e2a67c4cf0dbe) (ReplayFast.packedGroup 6 0xbee17d815b2d425aa44fc875d2d5a5aac4fb56ad85f65a0e2ba9682ad530bec0ad96a12d5227dc3af96ab82b65aac4fe86bd06de1f4c47588892cfa27aab55c5bb11c95aa617d84e5235155de1c58ad885f755dcb50815b05f55a9e1b787d285f727cc32e831305f555deabb96a582b627f2b51d69100d555deb5185b52d4204ec3ca957702b627dcb5289ef24b60c944f580c7062602dc76656a5870245a2b51c5bb2d1a55deb50815b14020e3cabb56a182b627c2b4fc3a315955a761ba8138ad370b842af52db8ade4b6a993c53b264d5a662ba840f09ca1132b4bc44b244f0f9c9135695a5161f4ab49c39d184950be1068236a51f13942078575285e4a3ab48c81310115a3eaf388dead1b1bcc275968b91061792b44c78f0fe15a1e1cb8c24ad0716ecb40c4e50bc931ae3de87bf18d546968d2888e8f3b1de4187879cacef189c346407388b201ca41cc87500a220e25f7cbef187a09ac5df4bef84ca09a45f7566d8b2259dab1cc38f2d0555be2d18138a98755bc57380ff29062c241c394c32d01301e1c58387180d55beb369483161216d43af836f2ade58e2b42c27f046d5a0e1c58c40ad0316d4af4567f99420e8c60f567d899202dc65f567b8e02592cb3cc11d0b4d59ce03f8452acdb520cb3694832ce55236379948cacef169409c5673ace659d61c58381182159ceb388c64acdb16d4b365671872e307ab37c017032204248de8302acdb59b458453df8bea4f7ab36d16915f159268cc964890cf219c958566b8bf6182c3b556698bf6180434756338bea58cab33c5fb0c021a32a5ec60107ce181c1f494bcaccb0ab4858566384421b52b30c05501850c0618082f90f160a82b2fcd0b19fa0ac469e53b180924ec2b2ec40508064754021862b03fd596e39187f0acb30fb457b5657808a47f2b2ac4470d29594e2fb85f90f99594607582a0ac9f06640cd80630ca14ece2b792db26b24ecab26c43b23d6101a86ec70b21b9592e04f821aac93104c90e5647978235e2b22c16902da08c2b21c2ab1f1145ae0ff868322d547860b7829323c1590687b82ad215158fe156909cac7b15242a582fea2d707fc0fa864922d558eeb1b86310b4e1f2c367532988724ca2980c567260158e692d8b40a1cf047c3e38360a0a34144873871121b558de31886a50d9d58d635386ceac6717f43675631808a03eab17c7cf229558b62a4854b05f92ed62a5854905fe573c5da562b8e921f32b14c5f70c0a1daab13d60f292158963a487cd0bee4f5a870c05501013e168708f85038637bab11c22b0da9588686282c31f11587e17c830102060a82b0ec5ff0339586e0fb95f103fd0bc617982f10abd58663c787f6a7cf1efc9f293e6ac2f15142d356158e9657eab09c62f0c6214c2b07c5f90c0a1b3a9f2c5c927c953362b3856d195d1ae622c84c70dca53343f243fb87f61ae4a405459898e529aa15c63303010fee49e83fb2902584cb0a942b0eee0c14a2c542bac0258543de8777074a0dcc2b585ad0ebe585c13e85d928564bbc45388a907464a2c45087d10f3a1ad418a823b02d22b44493960f1531585eb0a87770ad64bbc1d18aaeac2b496c0ac8a00ac1f03dc07c823b046e05dc107820d2c1e5772a2cc56b0b5a5162b09c56b0b5a1764453928b260a05644f753c1817a4f02b08c20d06c1583e8f0878b23bd58361d19450ac17064c0fe55ed8c6e47f23ccc79907360e8c60847998f3231d2a28c77728a1523627684bca7fb16fc8e1d1c32bd94f4e3178768a4df16fc2d3526182b2284a1fdc3fb29013c6e2e6840f24393bdea4691c0976b06440134799872e31021fdc3fb0d7315ac2d6875f0bb222a445087790ad64f4a32cc4d113e50fee44d815907f624f42b585ad13e613442eb88a725164c144f7856b0b5a58044f984d10bae22a445088a725162294951875f08d21e541b9811f074a49843bb92ef0f7a49943ce879907461f443ef82b705720c5432b86590d6a1ae477b827d17693bde36d87390a021264375889d109a09bc78d8ef70c6e57ba930d25b140124f60ac89ec87f70fec44d493ba3024ac244dc15913c91afe3bb926e87f705641fd450d8e061cf21fdc5ad0f2a27b428691c324c20f941fd86bf0eaa1e543b5889b0ad6176445288a725464a2c49d941126ba0e8c564493ba5622bfa44dc78b0c1a17fc9fe46bf86e6047c1d295ee8a1b27b4286856b0b5a1764453928b260a27ba286d25b0ebe10742b585ad0bb2229445388a925464a2c4508a010eee1ef4932942b0f3a1e643e887df127a24ec18a82a30d721afc31e850d113558261cc88f4ac0f1b0c307542b8eba50aab02c3a7271d4e9e22893a7089d50ae3de87770ad616b4a155603914257f2b00d5f3161557fe3189466ab3b103cace55fd8ef24f4a8c2c4d107da46142eb55fb8c6e1daaafcc62f28e7538ca3986ceabef16fc44755f58b9e1f1c8d28360abe705644fe55f180b20682af7d3d70ed60a541af55eda3aa14c217dc36f0ebe576c17d879aabd709a45574c4b870e0e046255561aac255645c155e986de0f34935886d0b0e579e945836f0ebe1f52af2d3150fa532fe3718cbeabc74c541e755e180160034061528f8aea1394947531da716127a16cd31d05b1577e1c7926b0b0e4a62aeec0f701f2009aaedc75f2bb31af43e955d78ce619fc96955d587ce)))) (q (q (ReplayFast.packedGroup 6 0x23fc94592c10fa2176c35a84c30921489e4948adf09de1a14225936f244d5e662d7943112565e5e49494dd15c65e245635795ad3e2d1cba280f32f2a4fd459c57959292252c08f85c12f275374598978915ad5e460759630af1f1f6c0ff54e58c5e1dc209ec889019202dc09e858529c95d161b99744a3c30a548f0578d8f7a1f5abc4c3a32f115e2e28a8513053d4c963c193250f5e1a1c19052b3a2c202dc07f92b2aee702dcbb957898f7a53a49b288ff0a6e5ba69609456a6cb4d94a7456d7871e5ba4b6b5787a6de5772b6bc4f7071e1ef43f181430fae1b6c05786b52dae03829b2c8ff016e4d929d7c7bd0fc5127e9d7849eae670dcc1d39441023e17048ad8138ae5b105425d4bd5977602dc5ea4c81ae665cb4640573389ae5cca8b8c77f22e15e16b4e8ab48a5f15cc297578395ae2d1c95a8b42af030e8ca74577f8b5e176abbec01b00420f9c06184baa64f131c993577b86162b72bbcd0d7084a4392acec4e92b395dce1c58142ad3f5a7ca3b97732d3e5de49c2925b2dc55de6abb9384aeef0e5c622577587464d72bb9d76b15915dc62678b2aada313dcb68576f88c20282bb6c6cb0926124422f964b047208dc13c91ecaed70e2c9c2542d8a2250b2bb4c4f107ea14ac24887550d6a5a9abb3c94d29ba2ccab72c5c10e8a169c35a96e4aecb03ccb4e569f8ad65a7ca2b57638c9a1bf2bb0c65d0e355d7e24a849108ba141ab7ec36729a15a7e453928b0b5e4c141fd96fd2ebe0fec2b587772d3e4bbabafcb0f24b62bbabaec45d097957f63b095fcaeb70dbc863569d823e5a72bacc7bf2eaf16bca2b9755a3021f5aba9c38127095d0e2d5851a98070e0460156fd87f65bf4b719384adfb15aca2b88a911425bf2978c31325e15a06b4089f687f705641fd87770ad64bbc1d189ea8d8f1a2422543fb8ba60efc09d97430e0a0fec0ac89f502b21b1c50054dd8a1e173422e84e129be5372987c5cd261d4eb644480c90b0e160c9d65429880214b2363c1592e8604ec3ca86c70ad6515c45488a128525bec4f6542993ee04ec92d83a913de27ac06380b728515d461cb8393145d5d0e0ac974313f94f3622e84dd27995d0eba181590ad628042d794570ebe229445388a925464a2c4509406ae9f441c3e79142ae9b2804a0889eeae9717042d18494ae931564033574790f222f2ba1c1592e8627b4b01c56b28ae580c4545743a4b65d0aba2c11f29a15d0e0ac856b13de515cba0c8a725165cf2b9fc5c10d9a08ec31c8494ae7b16bc982573b88ba13749e857238ec2159ab7bc5a1092613bc2d285a12e4604e2250c7f10fe61b6c1bd94ab028216042c285d7275e1282a6ed4dd2d514bb6307845525d9568e2c085d6a8471e3c1d487f6a79b1704b7b46c7a846156436393cca95720a4064888b114a52aa363c4e10b421bcc25e942329be2334ad187f700c20f64061873b0e7a007c36395d70d25508e22e84e128455ce6276942291871054461556faade123ab9bc29301e15cb626b972c9c17382c7d381a91ff95cd632e95c4ae67133c63d57318dca3082b97c4150abd1ae62d686b8a5a34b4495b55c3ab861fcab96c4cb1921305e2688c16ae5718c42055729823e564ab93c315153d5c961f68b34a7771e3c9dd5723892a0cf6023833cae43064403355ebabd62b02b8fc825079d5c7626b85dcae3709c48f18188a75714b49ac92ca881b1034a6a88a511124eaab8cc2fb17c55c5e9ec8870ae2b01140bc571384ca2b4ab2cd65915e55c4607f838702855c3e0b7816b0605300e1c38c0298970e3c625570d835e5542b85c87111b64b0407f916115c95b8e1c396e2ae1314ac579570782de05b41ad5705808a57b2b81c38b07a1580e3af9602ae031b2c13f823aadff18c431792c2adfb2b74b7dc75f2bf9509e24986310da1320e64183a3182d4c063c783ad256e4f5244cd2c11132175c28d84c3284d22569ae889526011dce2068772adf313c4b7bc3f5091d490e030924288531d7421453bfa77e123ab7ac5b30eba4ae2b79d1c70d815bc61c583ce98070e2c6015335a66a1f4ab77c45d09c6124ab76d695114d5baeae389eaadd3098c1e756e780be030a415c82b027d5a36b4686f309d6163c2c884b90ab21fc2b72c7bb0fad4f0e26293c2adc70e2c56355c7871602dc13495c6adc30f3cb6fc9eb04d227f2b6ec56b28ad4c062d993008adb15b4a2856db87ea15c4913807708990f2e1e5879aadb316cc95c56d78e72536c24856d5904a5b4e13483ceac930ff4b2495dcada30de4af4c6cb0925513e2b5944ea7c74f8c435538586de1d7c18983cd10de22849c295e90b0249aa9c2c53727095b3e256855ead9b16d43eb858308f55b2e27e873e87a709ac1e9442989a610a2b64c38b15914d562639354ad8f15ac1879442ad8b1bccb5e5581874256022b3c3ed0acd28fe1858a3e885316c41f6865d0851576e1b795da8acf159c2d8851aad875abc2d356c1987a1bcc61a56bf8f224d0ab5ec78f075a4f52b5dc631080510a62b68428ad730ecc3f955cb881e13a4ae556b7a44e1142b5ac5b525715ace1db94c3a1523cd41588f9a85f7520c17d94c2ad0302dc4f548979002205234bc5752d0110a628d88970cda1a5c46f8428aaef0e3cabb56b1a5724c5698a83ccad5f1f1cafa83612d5b1ac423356aba4d2050ab54c4550b4d) (ReplayFast.packedGroup 6 0xe3c6a65443860e0f226a6d2a301923532a1cc143028214dcad144a3905252ac4458533094550c61c58c12a357006400f80c2997f1d9c2b991aa8993132465f4c4b989655829b3c5a326cd4ed63c593b4a84f15aca6653f7890658da656d54319591ac6358964aa6c717349b152af8b5e4aba473c16511cd0d76018835ca79b16d4add53bb882a130249dc5af1276515a9d6c74b0ee14e0e2a39382a66b044c95180c90f8256aa996c64f24b945c607f9170a5cb0dbc1e7515da2ba4b92992c1d905154aae3658494a4e71d8c8a34d4d8282050c2c3853898131b2c27784929667047c1ba94d096270e1c1c58c0895cb5434b498c56958f19d4208844a957702dc25045c7860e510a1ffd5c922b504f62e0811f07fe1f1c2e7942d0b8e05646a6813d2dfa0dbc56383ad27761b6c5728abb06ea5344ac9944101e651a499e829327ea009c5688047071609a496483cf25562cca55dc6db15ca2c4c59988a725162aea599d1612ee25dfa589c5c109c64b2422e86f5284d2aee1b78abb0ec62af255dc8a70cda229444485af0ba61f543e985830d6a4fdc55e8abb2e8657041f58ab709e21242572c36f166e158c8b088e10ec622944538583111219b494597430fa60fac35a92c909222cbc27895c116312b1e1b787c70b9e047c2e08ac706ea534407996e327ea2b94964845d008e169c571c51501f52b1e1b785d315620c1c9fb9442827b0ffc59987831a9a170408f87c70b9e50b428785730b4e118422f845d027a4c9409880f92b262b8c56393bb23325d8c2af4ae386de16bc1c3830724e60f34a21875510e215a429592c116322c4c26785da958f0dbc2d78ae915c6133c2ed88b110e65b8cb698ac6a64b17042d7969d0a5e1d5493992efa4b62ac2939c36f24e54ace93583cd1673161ca1c886c827b0ffc3e385c1023e173c28785a708ba118422b8b330f0635342e381590b5e50b44988b051616133c2ed88a511122ce409e93bb2c921b6cae08b00827b2b7407f813d15952ce62e097849667171c0ac83ff2d3e2c34599836f24b62bac1929443218e15a42b181311636497c59c4d4d8b8e05641ff87c70b825a7c97793250f064edc379925b271e0dec959836f15ca158c9fa970b079a0c1c079969d15612b965958ad115ca02dc07f83071a994ace5838b0515964acc56e5325961a2ce48b088e1114a161c064916324b62baa977c5c702b2170408f83ff0f8e173ca16813b0a1e169c22e92ef0f064edc2b986ef24b64c9447780190046564c08581310abe497c20d52ef87fe1f1c2e0811f0b9e143c2d3845d0b8e0564b4f8b0d16620dbc92d8aeb22be2b5cb71929781fe02dc6a6d6ab0799340e14a87da9667496c8af48ff8d0e1eda2e3c3ff0ba604ec0af83a724b64e3c3c4973287ff171c2e083ff16764fd4079969d15890ffe2d783ff0b8e2d1447f88f1258217542ed8b1d099e4f3459948ff8ba60ffc47f83bf06de04ec0af85c7168a5da458e84d71a060dd45624d0388d2441c73d84e301b6037c06a8b331bfa418c76a802b04d602c405a96a301491f9606492a30fc61f942c395a68b8f23fc1c783ff06de1ef447085c7166e4b1c951928515a1171e47f836f252a1d541ff87bd071e5a7c2958d030ae6353429a85690b8e2c6495192c69a9b4a543aa838f25de236c3ba932d0799340e5a19783258d0ffe1ff813b0ba623fc1df815f09ee0dbc6818b3b0ac645843b188a70cda4a2c99a97429a0723fc1b7813b0ba60efc0af83ff129a5a7c5a395b709ee047c2e097670ae64eb409880f901ee35342b48d031639353628785af09ee515c45288a711124a2cbb48b1d09963534b728457252e539a9d6c5af24be14bc58e87550996535c45288a725161f549d69297816e2b62913c6370ee1340e34296f907ea1184b4b48db871e21ac43888db25464b04a32853887ff23fc09d85d3077e057cb4f836f0f7a4a54470875507fe2ce43a28ae50f0e489c2b085370a6a340caef8685060a1ed2913c5af071e515c97788a5114e22c429f80c925464a2c43996d68e8b1ef41b78307252d0ffe47f836f252a1d5409d85d3077e057cadb84f7023e1704b4f852b244e04c407c94dd0ae625c41ff94310f0e340c3a291fd0d0e473618e87b49a070dbc94a87550a6e14d42b495df060a0c443da868715411d16287836f252a1ef42d7838f2b6e13dca2b92ef114a229c458853f01924a2c43981430fae0f341e780af0d6a0aa415f826301c21d147b88d03239a11840b795dca8630dbc94a87550a5616bcba294312f2d5d1629b85350ad2577c1838adea9bb252458d94dd220e132c59852278a5e2524bc948ffa44e2c3c2e088ff2dfb2c1c9fa80f32f0923fe2d796fd16162b2c942978911fe2c1496093cd0baa2c02b7ec11f0b5e5d14583916127ea1d8c45380f325165bf49325745926224cc08f85c129ba2c14bc48acaa44f056491397452f2a5e62ae2c6612b895e660799798af3b08dc8ff8230af2b056450085af02b257ccbca88a525464a144f5579b87d625c2bcac5db0baa133c4f993cd13ed5e0e9519782a44f0564bca974501e6489cbccd3f513f14b9645285daa44f0dcc972922714014b962b983a506361e1c97283df0f6e14a439787330921489e08f85c12f3215a4913929f8a5627ca913c7bd0b5e15cc07b80f90eaa14a4913929f11f2)) (q (ReplayFast.packedGroup 6 0x10c9f6581b8ab21ebac0cc02b08e65372c0bc6050ee160562398a56b0270d2c5d0c751054129aec098cb92d3e2e840a98a6ab027056c5355433871e1f9247cc57509ca50cc9e8453991f2209c3e085392511500e2bc8787063a500aa4fc049293d6046082855eb01f0e3c99a836b265d4c7e3c1931e91bb1d743bb88dcab831e1c17f537fa9ae1b94452888925464dfcae0580d8f064e3a9bdc35726f5602e3c19390b0130e8c0a0580784ca0f229c6c38d0d710ffe1ff94d0a6134c249c652f591424bd2c02c6ab08cd4ac695888eb11e203249609289300714dca2b58018c561ebabffc5f50c861dc43d753398af24ce25e7c4b10dfd2d6e5e7839707322d6a5e7cb4d07462f3abfec16f02d60be2a6ec61729b95fee09287c7075e0d82bd0c6410d3e0954bd057f9a3e2473c8d985eb1165382e0f7869082e305c47a981b71c1505c60b881c31c1554660c695190cc93ba67748edf084a365a816ce17229a109489b4dc9a05a10946e44d8980623622bfbd69f05f55fd631386ceafe723b439a57f1a21a40a412a8ff2afdf0daca21578baf16456c3a885a698930e1c1c08c48afdb118406257eb8d3a024c05597e9a3ae081a433c51305410e4e1c98866947709a451d4cb58ec632d2befc75f2fbd5f9e04d80c497531d7c3b18ba89807300c8368b6f06fe2d82836c37d070a2d8a835d06920da1c1c83555a1ab422682bf2c2cf2f9d5f8e2129508afc311dca844a6f94de1d844fc4c998ebe1d8c64c57df8ec6274a663c75f0ec6331abeecc0b16ca0e4c60257638abe1aa4bb157db8d5212a42334bf78eee4bd2512ca2517ed469608f8355234928960ad8a24afb31914a2f9195081215cc34a524f8d221a3c3c3924eafaf431c7cb81a71fe54e7e2b2939ea5770db495d562f8e5223b2b10d62f229d1e5e887879722113ca60df81b31e9d233e79488cf2c413dbe1628f6ea12b0abc84d4f71a12a0aa415f8f70a12b3df41599094afab07948e857d3804e049cb0857d19472286aba3c72711d9563e0a5958e8cd300b430a84250a320fc4ba38668af9f00bcaa0922b22b10d3608f834d234952c611494b0af9b00fc0f697cb819e4382852d0a52c9d5f2630f94faaf8f0c6c3c382fcaf8b13542ed57c38ee21ed2ad6d6e911e1529e0ec8bf2a3034604a53532b8f82044c1cd95ac8f3f0a3c3cf932a9abb3574b278ff6a70f1ef49c35717ae2e0f3a9ecc53527b15f061df815eaf7f4da430757bd89be5d72bddc065033923b693b87c3276d1de63bc88eca88709a41bf83cea62f144c9f743d386220f4a433c7bf051e0db443348d586d24c5a16ac8d5030a21ac42d82d4a5ef0dbca2148db90d6236c41292a30a6a4bda46bc56909ae1c7c46b92c12e395ee607480faaf6f0e3c3f2932eaf6b47ac9d557b38c4e1ec2bd8d7070f8e1e3c1b091df024d50361f1940ca423484445957af8f061fdabd6c64923ed5616315840884af1a7412b521788e2108c1f7518b8872100a0cfc54b05d6067a852c2eb23153e560498f798d3a0822792c6cb0921067e90b819f00c6157a790c641034a334277cc2252b090ab615690a51e420b141558f24855b3be41568f95056a3dc2156c2ad058e3de277ccef91dfa0abc7824f21a14a3c841598f30a14b0b2416182b121495eae00a800d01015ea63859570af4f1c24ab844438f5a110c34a4cd58062335403757a58176207c42457a39082212cbd0c18d000a081abcfc5a502a15e6605b979781fe050abcac6f325f2505ab6dc4f107fa497c1fa936f01ee5b6caee54d38232054298ec0b707160504a69931c9673160459c579385ba0a6abc2d785057a0ac484e57859e5e0a947935783835206ec7ea53a7a74e1422bb8d7712f063c1c1568f7aaf070b0c1558f26aee33e5c79982b1214d5da66fe842521fd5d9e2bc85770a111e8631487a10ed528e651c826b14655d1600b801d01895d0e387871522a55c2e006970aae6711dc8db570b81325e7266accd502e5516e22c84c70d7a516c2ed4179a3fe08dc0bc56fd91e24b04a1256f9a0de3fdc0d881af034a447c70295df1f355b96b7290870e1a4202b72c7110e1e44fab71c74b053913862e0845d09c257a2b6bc04f2d5700ac03756a38c2618fc21387130ccd5a5e0f68080ac87026410d50c58f8e173cb61509ba18a3de485282b721354316b218f95054a4312b21c2a32c8550662e8811928594c9e1d4878f0ae650623efd2a311121b9499387dead2715dcb29c5bb0bc9592e35386a306c1592625c84bd082e030ab1bc7711f261daaaefc04102fd48fe360923f1191572601980a29e0306f4a7d4e2980a6091c0c64e2580b20744043403b9c523c04712803b1c6d3c0601980371e014fae7b18f8303623d3277dcefb056a3e22468c65127d517761df831322bd15f63a496530ee1127646888d711124b042ed85dd0afa14cc24e55bb9e8e43b415e8fbeab57143c2898770a86f0e34a1b43d1870a0f42ad1c78f0ff14bce14982df004e05d40fc47e7a4b61e3c10d86af0fe114fe0a181410a7a14fc2c28587094a4bcc3f355618f8e1fc2aa1c7a90c524f7c34954e78056184c23b94dd884a0fbaa66c34f0e0150ae112942aa9570174030855f267a15cc1924f2d85360a7400b85ff03413ca67948f2d058a3bea943d2870a6a4a02a32c6a7246d23b62b588ec9a9b) (q (ReplayFast.packedGroup 6 0x1b8c4a949579a562592206c957127225742e78783098e10344ad8579308d255e303860112ca24e44ae82cb12ae1bf4b5e940092ff241424e894b059624e4c4989b9136e25fc55d89572b6e50944b54abb92720b2c4a5849d120a624c4dc89b7284e2aea6d2c1c703823692a13d5b7129e4c344934abbb126265c4ca856928b2229444495bd016e25e24bfd8932c12599c4bf8569081a509c55d497fb12656dc4e0930d12fd599ec499666936f624c4dc82cb12721b6cb0489b72ccf2574206895a936f624cb3389b70ad226e449c86070c022aec3ee8702957727343c187c715762602b35d4d528662292b33d893137224e436d98932efe229444493c3126958264cb89952bcf15a49e18889310d56de3c19560a84f4c344c054258dca254aa00cd2b12d54c3605b86e50746128c29f4d2b8b5a34aa24ec905093a24be165892e893b054c4b1849c92b302dcc04449d92720f941f481592b6e56d42e086b5091e04f4261896b12b2259436f849d0e3a09a44a9513d87ca0fa427a8e118b72123a4b1c7c70b9e0fa4288811f280124fe372839f1db10b2e165893e89f31ddc2b587c12c110b2e165815d12865a7c27c49098eba275a363c75d13a113e64908155059713e4363893f12120b2c708913d12c6054c48b513d89f6055c4834e1185f6384427d89049c23245cad789c69b7b055c48b44f9927e625c27c8908930f054c4fc46c7b12e242449f86c709f3261c1f287bf06d649e43aa875d09f227e24c3c15312d35a7c49046c7927e242404086c72b6e62644e346c79212245c040c15b010113e62b8949681030f9400983e7003615d436384f9010124fe165894a922b258c17d89c69213535c1658909312e24e448a893f12d2276c4e984cf2df925a630585fb29ae0b2cc4b8909122a1da4b3389691b7a38444e7496992720b2cc4b890929ae245449f84cf284e0dac2d785d7114e22c4945887325721d74c48493f937a277c4ec89d1099650943ae96d9114d24561658939122a26f44ef89d909961efc2d794d51237579c4534915859624e448a89db137e133ca6a87bf06d616bc453928b279a1f5c4e586b50b7a44f248ac2cb0f7e0dacb33875f2cd6453c93c8dbc9213535cc4b890913760b2c98689be921324fc48489390b5a116426598970596245448d898702a625a24c3c113263a261a48dc5692e82516248ac93f121224e4165856928b2229c945973d1235242649c893f0596626c48a8939059624fcc4d91851211626e26585af29aa229c94595b7260a272a49fd89b127e271a792c4f71e49626e165891713b6626617d815312c50206040844cb12f2444c4b815b1351625e165815312b25a7c4d8579f8eba269a955c56f2b6146162e083e507d24aaa363c3e507ce15d427c86c69f130ec491c81072f3d1f7e3ef897c9e3f158c8c242cb920a05641654efb9f123c7c15482b31df50b2e1658932ab5f0f941f485c12b5d621e45294589edf426cc368f6f1ee161b684d82bb1ee104de0978136abab056c48842cb8596535e0ad8904a187475cabc42cb8596250a49fd5b7122d2166412893f079a14dca2b88a5114e218442c493f8b5e0dac3df8381022649ac944882710c62166945833f05524ae2165c2cb127224842d7893f29ae21642ed493f82260e0445280c9028202dc49342cb92721744165892b020e621caea8579127e24d426596fc859716bc165893f218661b445350c3a9ae509442cc9350986133c861894685970f942b989710b7e1d5429680f325720b2c42c88f2b12b15dc95e589389fa430ac48d4431305623e3e3988d8b9616ec08f942cb1131e1cc4455d58ae61e1caea56d9a5165b62c45c7bd11c152fe2e8812528593e2678f94bf054e0ac47c458898b9615dcaea55df83d6577ac43c7870ba2041caea58858b3a165c2af442b8ad210aa63acc4106fe31d2c41cc950dc6309263bc38118ed6206a4e817eb0ff16e42f256078d92581a410c69b104161f62bb87aeb0f743a415190b2b0f318dc9d6587782965982c3ac21d200561ce0f395ecb0e31a74a7556fd8b5e5bf4a0e586f84565f52c36d28b283961aea2b853526b522e60b18641117161a60dc8fd4b0cf09a497e46b9873e1ae2c32d1a506c523f647e888b2785618e1878ac2b0c3069c82748ff8f0e0c7447f585f8f0e1a1c18e87b6b0bb020c0fc585b8a6e4a2247fc57711fd4cbe99a932e85b314d416c5859a4ea028ac2bc5732381548631e9520a5fb4bf43f1585587625862a35d49d28d523468fd88d0944f28a42688a26b0a71e1c2af44db89b60d92c28c1df28a5147e2d9851eb09f1e1433787b6b09b1e143c0940f8e7e503c39e584b8ae64e62c24c2a105f9537601894dcb08f006c012810b2ba961162b987b6b0873f940de8fc88a3f159428f58419e5236e2c1fc39d2f3160f62788492a8371e0cbd7941b0fe560ee7e58eb704a64042c1cc2e52ae960de01f80fab06b011c202583389ce4f42c18cab101fe29f29f1d3e3079160be31387210da160b61a1829caf4b094c02991b30172207c41f46d38d421c94369420b812a096c24d97a5041560ae31e8667117647c412a887490431c24320849b01761bac4348820b053005c150418f80a218fc0db818eb04f0764975582583de608e3d4832aa45748acaa858218c7e5462c0fc1ed0655400e0209002b03b) (ReplayFast.packedGroup 6 0x12ac23284b50186002c02683d9051607940f781f103460a2441f832d1a7f0eccb4483b89a671a7c12a8d3323b6554241fc239107e399469f88091e2236e4a978dc49e2300bc0354e65a20640946fd8e790126396c40496ab083a108c9f690fc9cb720c442295050bd2082241fc83b107e20c440681731a7e37ec73c90fd2d5610749f64d3f908a34fc6dc8dc50d3e34ca69fc83102e62114a8285e90c4634fc1048d330126390a69fd02720421ee480d82bd1e2134ce12a82048bbf4d941ec80d3051607940f781f103460a24922958f029608842ef93871a661ac425a834f1a7e430415290a09a7f187c72d97c91fda20bc23a91f11a7d396e7218d871cf2399472d86412fc93fb630f97c9105e20dc8f888051a7e5e9c7bb4d3fa2063fb485e8df7213e190416795409a670264b2494cd26fe34cc1528d3ea70f177c0a580d30132030c02e806107b2563c2e684ab02be178c6a983530abe45ce8b983b28bbf052c069809907b2563c2c785df2c9217840af45df8b1a052c06980990186017403083d92b1e1734321925d0fde157c2ef815ea6ff173425a937d86a654729b3c18923b61f829b2c0d307b20a2c0f28f96a6a316e4a71530d8d3e095498653118f0e1e0c1dd530daaa2476c10352f589be057a1a9c35506a520860298261011e2082914c78b24513cb61778f2c946f28dc1348a70a42f0494a05520b88064f74c0051fb8b5e15aca31937ca3c713acb49519182ae2712488c01b00423b640ab80c29217244448c8269121545ae395935e91b70e3c46d419f8aba067a8b1cc032fb925e601e8978979300ac5e4506d813261da803c61d242d3ff61c3906c8ef30c2c3bc4fd181b25a5a7e7d5af2db53c7e2d68f1e93c314544f049dd804227721f9c62507e53f36112920a9f671e0cc3e4f4d8d4260ba7a5c2dd305936260348d889c4b01047124eed83ba56223d0c7470f4127161f489c49db352f40584ec18b364d9a75cc04130e5027e04f96ac997f16f465f4eb1ab4a02c2755d78f22d522662b188989d4f163cb574dbd8d5a59ea65ac5912ded2aee09495f493c31544ae649dd803e5022473c69d11cd2716bbe80b0937316cca0e49b78ad25c724d9c3132e4d264e1c7958087e700f41f94989877a068403191fa930f077cab449858bea17fc3c28677130761143b84981822616bc1b5971e92ff1f249da497d8b8216fc20549798c4a4d440b949758c3e45624b6c241012a55e24b5c0a728e25f22053c03508ea029a077c34901de46f24b1c2b1056a3efa4aec5bd2851256e9f9909292af255c4ad8f6903623e9a4adc1ab034a41e24abcffd1f9a06f47a949538e1243aa49fc953127e4fac0d681b51ed5254e4a99843037207047e749539e9a3d2c0e38f54927f06940d59860927337c40d48f8a925f17dcc0b492ba96e3c1a487c75f1969196632c89fa921b3d0c15890b2920f187ca8249018492091c77947df8fbe401c1278eaa8fbf09241238eec8b533f4484482611d81128e8ac85e71c51127613791e30315103620e841a87f70e349c342cb816e0e2c0a040b5a27e450c383914481630b2c05a80b102ba05641fd891685970b2c20695d513511036165892f016a02c4a6b82fb138e258c4ee83e1871e4e12165c0b12d3e02d616580b512850f068ab840d226d0b2e0ab8920816b24840aa8921059602d40a9890e816b02d405887952b6215c41f084a3016224e43bb85af0782054c48543c1a6fe054c48940b5816a16a424e8987297e1eec1e0449d816216a430587950bf61da41f089a70eba12744be43c181621d742d787770ad61764983927911520f0497a45a987c2128e0a9891c893b24e430386010dca1c0c8ab40b587c2170424e89b3139a24e4058856b28b222a44508021003624243ce80b5132512762e080b10ad624e424e89a528b21ef43ef88a4893b02c43bb8939093a02c42d480210036128c05ac0b52621128e2b585d911522284afe892a893b27149c68982881b14647a243e187c215749c843e1875e0494010801b02a202d60a980c4816302c40ad83e1016a241a1f0c0b102b610341f08910881b057405843e181620b2c1f0815b121d0f8620683e124b6253a206c38f0162252c1f0988901fa24e420687bd26ca242a206c15b01610f8605883e102b624321f0c0b107c2056c48543e1803618040d08021016a032c1c383bf129602c42bb85cb1272181c05b83e10766086c7538eb104aa3b643818783308d0f8649c80b7070e0efc058988f003618040d08021016a032c05889390c0e1c0c1dd893f1db23a9c7d9824904aa0614c4689e11d723ac44b68279232102c60588942816b02c40a98dbc816324140a9849d129625fc20680b1130224e44e484cf0596265c371930d2936273405b87832d7a4f544c7837b016902c64a5849d12fe103416589390b5a131c4ab80b10bb62294444967d12f102c64a5849d12fe255c4a9840d24f624e4a4d96bd016102d6251979881631af426385ad08b20f842ed945b114a229c0648889110a59f423d897d120225d401b971122c602d4058810f30b1255e4a98939098e16b420682cb133649ec4d585db114a0324a4d89852d7a02dcb888ae892a724e4263840d12a62784986898492a724e426385ad081a254c2ed88a5111259f44c449539a5624e2206c96512ba24e44ab896b081a))))) (q (q (q (ReplayFast.packedGroup 6 0x15d4b3096e70b4e04b408f93bf0766101444181fb176a1dbc334856d0cfa177c189883f08422c6a334d0e521ae3fac8768f2f0c7e1d7c3348df091075e4c0f0977090df15643f784b8855b034c0a583d907720eec156815f235216ec2f2854b0a92047c37a95e101f60d148d196e705fe0d0c09c4345abc20d441a282ff19a65b9a2b3c5671d0a44ac23a9134907f384c897913f0ec3108cc0a44b38b9a153425985a68d6707ec145467d8eda29bc89c45df9ce239ec15d8e908adb437c88382bb228d159e2b3914308e63a322b3c47108ee3a22156c14b07b2034c0af85bb0bca15d41ec80d302965a4c1dc91a907760b7437a95e10ace0a24145837503c203ec3b682ac8acf0f64069814b0b7617942a385432d2646a400c958f0772047c1dd82dd060a1bd4af085cd06f603ec3b6832b04f207848d285670e6a12d42d383450559159e13186b50e4a12e49ab85a106c60d9c1e4886d10de19b494588a10ace27e45a3856d121e1f4a2b6c5b12f19159e4fc876117ee29ac2b38a6085e339a441f8e6c8033563c17887330e5e00641e5c45d0647170424940198296034c1ec82f10e66396c0a580d32b1e0f6417887330e521cbc2b686b30bbe0a14af080190cae0dec33e840b06460dd41d983b92d121684c1983ca8647052c069958f07b20bc439987290e5e15b435985df2bc205fc37a80fb055a0b5c16e83228cfb0f6439787330cae0dec33e862b07950b5e4678d4f05ae3bf415f8f308797098c537888311f227e41f68b9b16a22e14188836f079523e6bfb89f911060fb452f4883a26644a423a8e828d67220c3b6456da352057a00cc6b30296034cac783d905e21cbc39987290ada1a14338867d0eda00622b6c0d307b2052cac782f10e5e1ccc39485df050a57840bf86b30dea0dd42b695b7075a55843b683232ad623a668d8f71213515b635980d307b2052cac782f10e5e1ccc39485df050a0dd41bd856c8d67052c069958f07b20bc41dc968d02bd15b644186b3191632245e98c79062a15b2441c2f10e660f64069814b1cb51ace3b6890f06de443a2efc9c50d0e19cc33f876d00320ecc1dc96890b42575c00f96488033271435980c32c92006423185de8d67007c04c809b08aa1acc2efd7950c1e25fc1dd42f181a60f6414485df06ea0bc241fc4711ccd1bd600b801d01850bc61ec80d302960ecc1dc815f05e2150c2c6883e85e3052c069958f07b20a2c0f785df0dea057c1dc83b303ca17340968131026a169c3f687c50f86220c68688f90bca030c257801f00420bc43ed93e11df51bd60a583d907720eccac785a1096a5a222efc3d901a60a2c0f281ef05124914ac7814b11d21bd42ef83b313c208e431383b9076604ac099815f110634042ce96889a031734a5c91e893c304ac09985cd0132086c35886af13c2169a2efc8e9025604cc2ef83d901a60a2c0f78289248a052cac785cd1a020eec6e2816d01320d541a7820f018650b402e82ff1cca48a26e2c14b07b2340437a88e901a60a2c0f282892bc2563c11c86271e0a057c095813325d20f6414581e5051208e431385cd0b4e47a426f8dc5138a592420a801f08a93c160a583d9077604ac06995e12b1e0fa42d0846508c612ccb948363233248a4075815f233603ea680c8e902560f64069828b03ca0a24ac783ad0f8e340411c83631e0a117423197f49e0b04ac09985cd2f1534060a580d30132030c1ec958f11d204cc09586f51a02166c686815e9ccb07940f786291a3742547b74d0d80ba01844418d0c9a0317343e385a70a9e558237ac8e9025604cc2ef83d901a60a2c0f281ef0512563c2e6814b25fe12d432189c51a3636e43f686f50b4e5ca497686270c5208e404c94cd30da3dbc1558d009b731bec92e92489a37034c0a592ff138a563c25a88e9025604cc1ec828b03ca07bc14485cd07660ee48b9951d1a361fb411c95cf0b4e189c98b48e991d234ce2cf858d027123a61ec80d30296057c1ec80d3051607bc144924502965784ac785bb19a6030c02e8d330a9215dc2ba8db907660ee417f8883299a190c4744db981a616ec1ec969d0511353e46782d7056e0aec7824d338296034caf085bb19a6030c02e806107b20a24ac785cd0abe5a748b94d0da2fe12ac2f24cd3802a007c01091ca907f1674b4492ff0bc9177e669883f0c860f64069828b0296563c68685df03ca0a2411c8e5b2cee5a0c0af4d1b8a96594c0af4d0d99a6034c0a592ff107d334e1ec814b19a60cb41d980d3051607bc92289e099a7177c1ec80d3051607c40d192451a9e36e46868d1b1a66334a6dccd4f0db620fe2ef83d901a60a2c0f282890472189cac7814b1b7220fc2e691e90b76057a41fc83f0bbe0f64069828b03ca0a2411c8db90c4e563c2e6814b0b821b149878dc507ce105403080c3003e4bb496983b89b8b0f6497a84b89b730f640a585a5023e34fa6a7cd4f07b2052c1d982cd0bbe4d94069828b03ca07c40d18289248a08e43138dc525fe190c72d868d02be15d46dc4e5bad26057a6fdc0931cf537168128dfb1fe239e40498e5b107655042f385eb2a0a48c41044d4f87b2034c14485df0516079411c814b2b1e17340f7883f02be047c2dd8d4f0c861a846dc86fb0a864dda6a7cd4f0b4e0d447bb4db98c4e4bfc9a885e4907f177c9b280d3248a563c0a585a108ba) (ReplayFast.packedGroup 6 0x578e2a385490ca94096812824f1d5d1e661f48798abab1bc406555cdab9a3fdc11f8fc4ab9b08f4122902aa7f357349fc957f2baa415c0d28feaabab069cc3455cd9f163db40e281ad1b6655fc7ad55bda7f23e2c7b681c51b654fe69fc8df10372377a9fcc1bf27f156ee1f383e9097202c2ad7c6ad0e05512e2a3981a8bbf512c0be45b18b62177aad3c00d2bd95696b2c8af0ab1f1cec321873e84171a7c105479987ce569405845c5ab1e1e645b48399175d01ce2e280729f87091c7e1460d8c1a1e2c01382970ea5569627684baab1f1e645be55898ad6175aac0c2c11ce151aea3592c2a4831a8439092409edf024c7b797c8a71b5e149c68f06aae3219cab84f73ab763c8e79182bf05823c1a791cf2f05923e2a77fceff1ee63c8a77fc2a5054e3bfaab8c0ef0b4d4dd62fa9374aa57047c1b053eb8b5e5cd2062c0552f560312907c5ff241d48b61ad922d06c12f0e9f59336976f1e0c3f94b5b96b654aa5a5cb4b17862edaaa0c5a10fda1302a9bc5bd0ae64b0a827d04f037e07147b5504fa09e06ec7c153cf8b5e4f3426a93cea2c75a7c5b14c498f8e0d92601c3cf173b21ac4388b81a5464b04c354b7798922ddc1be8b80842f0a941548fbe842b085ca0a82150252169a1c8d0bf209e0f0c86543179806458c18b8391073a2dea18bd77716e10c365ce831706192bae10a8abb042d0c361868aeaaa5f56fc0a8551982260e0441283cca9e30c44c0354d78e963d2aa5fcf5925ae4b6a90bc3af242d52f602a84b101a230b2a5cc7072ae152de30e803707dd30b604c80c4973b2a7c18b8aaa96cf2e741c6838f16cd2e76616838b1739518e319822b2006121ca31549b9012204c05254638456474c8dc81e508a5516e30c81c322b150a602881a900dd095634f8255040d4c3604981a9261920e60158838a84f18ac8ca855f0d1a50962b984088d571aac249542382da5334a78541d8b7a4c3aa05c5730abd3e1e3de8f86a81318b40f28690a4130174904540183a6544a3fdc2410ff625b209fd803027d4fce7cd82a521514fae3e187c70f1e587ca11864f033a005c0849848a7b30b5cb2888e8a76b43dc9da90a6a7ab1c4c87452b78f861f1495b9420a76b0cd4814538d9f160a9c7bd518189aa46049b8520dae0a48329c3c6bd19394dfeb7f86cea6ef194418153658ae64d929b5c3e701623ac441f86f309814d9698b87670f5d4d46baa85d6a6471d8c49d53178c5618a49614f73857a3dca989d5e30fad26263288988a5f7014c31f82472a314bd61538f32a5d32e041bf8b6aa4df15bc77b524995060dfc53f5231a77a3fca906d1ed0c6e58da8edc04502fd3fc6129825b1fe141867e5826120c1219e28a8866a3370c44989518bab4e4d6a8bfc7c107060f3494c93d910e12f0e5e183a1169119061248640a26718ac8c550c188764daa850c24f04e1427e8fa8270a137618c55850278e161a6c23b86c08a2305b42898511204d42562cd850f0b1a4ec48e984390925409e3539322a0430b7caba4d0d8362343280dc1cf30713fb60d888971a193dde3e78d7c9edf48c4abc4f31aff22042788c6130d813c160a592fe9dfb0744ab448698bd653aa320c641031517c62f882068dd31a7c733870f0c7a212c43486e89cdb48cc733c2432a6d3996289850f244d396e43f8819015937165cd8249035e48326a7c1e902fd346eb8281389a1b18fc7144d0180865caa669c619035618fc3334bf781be14225dac6270e5a1a425cdc2492e192d4602c8fd094d71c944f0c6a10df923e6027806e91bb53b433248cf83ae514a441c59b0a1e16349df84048deb014c12e81888cfb150cb0b45e18b7a124a25ac427188d0f6645d88bd23e2204c9a5800101550ab61b79292818718bcad540978bea17dc37d40198296034c37a958f0b9a0f6415692ff095600641dd83b30f8e55842a78789096a025c06185a7013204d433e44b582960f64069815f02960f6400c83bb01a60ab497f83b32ac2153cac785e1023e343200cc0192b1e173415684ab110617840a583d901a64bfc69f84eb0512047c25a48958a1e49ba441c3d901a60d160a5815e8033563c156814b01a60f6400c834505151396807914f036e386200cc4e502d200640a580d3055a4bfcac784af273620fc1ec88950772220c969489589ca05a400c814b01a60ab497f958f095e4e6c41f83d908aa220e0bb8345051120fe00d802101851396ac782ad095e0064272883f05d207ec17a82f7310920fe0a580d3055a0f642f1815e89cb0ab40a580d32bc20f64ac7805502be139404145df8aca4bea25ac5a70a1e12d2174c2e705d2621225ad69d0296034c37a95e101f50d16275815e855b0f64069814b055a057cb498a5302960f64069815f0b7617942ba854323520ab4af0958f0b9a0dec0578345107e12d43f685a7021a4efc5058141104e19b45808b072e462c0a1a2c14b07b2034c1568a0b02960f64069815f0b7617942b0854b0a92150c8d482ad14aa0f64069814b0772047c1dd815f0b76563c1bd97f7160e2c0c44a88dd261e03cc1828344855b0f64ac780d302960ab42ef815f107f16ecb45476f89a229ca2efc3d901a6052c2ef815e8cfb0a7c1b146698b824efa2efc3d901a6563c15686f30516068c3f684b50296271400c86f52bc217348d485bb2d2603ec2f291a30a86)) (q (ReplayFast.packedGroup 6 0x29d6504815f13e227944fa82fb13fa27d435e910b14ea32941c09430994b29249e688f310e65b8260dd1ad0a06441a53ac7830aee5b6a504ca7502b62822525d10b2d7643fa504cc1b197a3294504838f1495329665e8a0b14aa0e6c5224c77a9b247a250ccc77150a28265048383143131de63b838f308d31de587839b15dd2e3e5c78e2518ee3292637ccb719160e046374b8f971e2ecc1c18b7e9c4b0e3c1cd8c66997b0ee487b4cb7871e0e6c6304c719bfa3e5c7128ff29837057453acc1b30fa056435a8c71148e29d4509986914c931c66668cb718e22eac2da93351979621e9b88b9eb0fb306c885815930f9481e3589206afaf431c7cb97d7037e552c6fe587d94ca1af45384e6da98e18cc81494e3012639b48865877a3ae399a9c3d387190d61ce5918a8f05f62cfac36c7151803184cc104bfd98021af45fe4c1b8772306ac35c6af0f99560eac18b86b0d34dc499a88eaae6306bc7ad46df8dbe30d2a0fc3a312b21b94a0f521d885a4872b08d0c707ae43da8b8c127004e1154b084cb5874245c2648ca6f221d306e2e290f691f723ec37086df183523eeb988c9090bb115465a42db91f6217416d4cbf8a1e32fac33c27d07bd5f76aef8dfc96bf328c35e8c8896bb2d741c68b5e9e37466478d4bafac725f745d7552f8ba254bac31ccb704d230bac30c19103f119fe0bb867ea46344349188ed4b09b411c1588f6ca91b115ca465843816203043cc8ed8945f610c5175849a7da08eab69c47722152b8656f83ed15c150de1d990f6a4cf50dc93396d2ab9701fcae553058f7e4c1251cc2651471611616580b7308a20a265ad44706c126061c0898094a71b2c65a4a3b9476294abe7c1a92f9d5be62cd96f898eb168c63a4a3f862628fa555c3bf155552e630994b8861b0efc186496b811e25aa8b5c0d722d5067e2a8819ead4706dcb5143658f8e0d92a2dc02f28b552de23b94b6a0db033483650078062401a780c6191e01277600a89dc9d831654760582b8dde1bb437980b10c1d528606b92fea5e7528497957d98bea5f626aecd5f1ab95ec61d697b0913316ac44c57f3836e60aabedd5bb2fe50d361ba834cadf3163cbed4ea783465be263ac59b1d4d029e04780a6903f207c63a57a5812a5e920b8c06902e114e61cd8538b08f2bfc9bbc3811529136e26d879126ed6116445936cb0870df41c28a30ae5f17343c8972ea93b527411a536d88b24db2b33c3e707d2599ac17d30f269960b61c0882a9d570fd42484cc9a3d652746644cbb8212064417f44db88aa136c3074caf99763aac65756d3871a5b4a503c38d140d606e05884ed2b755e162b987670cf61eba9b6c4c526d90e26bc28389070a2db2b84c74515d15b561c596d4936f176c4db84d52e122bc28b6d74522d95efe37993b6997f19442878cbf0b7a1154bdf53698f0a4b7422a9368b02f099455358158f0e15cc287980705f960263c394e9863a498a47ec6e511fa53a2b7fc50f2dfe47a2c03c303063a4292c00cc2f18b206145f156f78d7a5bdaa59c6c529652b1e2788ac6a30316e48c0532f871e4cbabf3c38d07062d8abf2c7850f02581abeec38d071e2da25b0c38d16c12f1e1838311178d48d6342857924695eee18e93f0903f0e3440f4b61877e0e24a868b60a70329dc248849307ee4e02bd5c4df26ad30462af86512f75207e1c18c108173207c05c5799b10a0d8abc7c627304d5e2e1349716af0b2de41c68b60aefb3cf47a287111e395dde370838d0f7a619aa91c6e1071a619a98ec459098e4c7253bc6cd2a4528ee51d8a768cff17d433f961aa72343dc1e290c68ee713343b952cfa7224b3cb9a57418b72137c99d55e984f257a2b9ec86106754b3e3c69192a0233adc9679010ae6b0ebc8bb5061a0c23ada9bcd391075e15749bc4365875e04941b25727abfa2a5ab91d36b07664ada250c0b709961282b8fc30715cd4dae1f4936aa51b4a34a2b57118bfe5c425a4c26904d62d2251ed2d3276d28be51e837f145d5c769f780c698531a2c61457118c0a1bf2b86c42728fd22b64568ab080e70b2c0398826adef135438e531384d21af498955e98d9219fc39f518189e657a21e8c30f07a13aae9e18b20999308c41078eaa997b23acbc64c3b84860d0261bc56b230130ce61d8c37197a1b846194c3b9876332261bc6e50dbe30da304c6030c121bf2b73c7832db75364acd46b98efe1ae2b6cc19324b9570e2d085a306bd4ade95b95c2ad5f431c79982a305825ab68de910ea6a316bc3df836d26a1275e2c885a1091d27564eb89d5004d5a5e1d892b724715a2e952977ea7f34fe449f4773816e1dcab41d26d0f3959f631686370f6959ee79291ed2e0159de03080caaccf13040585661b09a1ec23cfc39b02261f043cf47e587461b843f2456d8ada441c86f82b705723ebcb828f3c8f3f0db43cf56598dc209a4bdb5653847608c4b7f9634ac93027c1a948d185ea0bdc46845b78b6e15bc9f09317297d4c162c488f1260912ce030854d0b4e12ccbf348c38de2230ab0bc04123fd582626894d4abfb37f47cb81c3221157d654f83071535425e23a82f09e573cac7bf82b1212d2aae4d98311155550b605885cd28594bd68498fbf0376386210bc217213a3dec15f90b6854757d415192f4abeb429c15c8f26842f085c7c582b321d951fe028863f28fd) (q (ReplayFast.packedGroup 6 0xb340d1832d1aa6355cb249029180e491c7cb8847106620040b9953121fe3fcc21682ef05ee0bd4bcc40a7a4b6055c05390f72aee2a5453f97771521029e0ae8289059a0b3c86385bb023e0cb46a98d5700323b5405383518b4e0d4c1a89029214e301c1528f96980f068c0f181cd045637f47f9910b009e094c9b340a780323b5460d8289059a0b3c86381a30b76129c60385770f0e1edc99281e518b23fcc7cb80a721fd129e60d8019147e3b5416682cf0b76354c6ab8c5323aa316488493971bfa07ec21382f705ea441c2f184a70abd316631592d70271314e14481a321fe30a47cb80a7187f3fcc99281d718dd30a60f181e518dd029e0b9882f106a47c48e280a6980f0c4c58d40a780a6029c0c44a3f859a0b3c86381a3001601340848191082e3fcc03381f103c644247cb934b107620c40b990ff057e4d6488747f5835a09ec3fa81570b760e7c51f8b618d2e2b960638a4f1da90e7e1dd90f715ca2dc45b2839f172528fe60d81ad04f6055c2dd811f1aa6355c3e385a7147e12a63e384a8947f2fbc19290c7147e457a3fac1570b76047c6a98d5716261f1c2d387f50d2e31d4b248363178e4edc3458fb3300a007491747f58b76354c6ab811f02ae2c4c3e385a718362d84254c7f5271e12a42a485e496c3306c0ab8b13077e16ec6a98c06814f0984129910d205212a411091072216029c73d4b13877e0eec87b838996c22c4c1c44c07978e2fbeb49931126c52f1e1df83250bba431a13dd32f04f52eae3de92fc859f07b40f081ef03aa37f47cb91091fe6186431f97ce84f706b413d9481059d29c68e78202859f27ec6038a8f059e61cc9888a712806617cbdd857327ba5c62538cb0914e25b848314a71a4b6354c6ab827f14e249fc5698b23175616fc2b991a50f6e1ca4bf882f518212eae06f91071cf6292e23a8473149529c613182e51fe62b4c00c80df1daa441c73d8261221a5edc3928ccd19710b3e5478c0713f61c141dd87c72e5229c4adb86f3059e2f1c141868722122eacb8f90c697571e54603837b060a2eac6178c59252e32c25d5c305180e0eec1bd8bab079a21ac0648ae7307e2cb25d5d06303461b6cb608271079a214443588bf11124f0c33542cf877656dc37993111d62354c6ab8c1f18a6323c05b8ed519824ef414186871fe6418c11e9029069e4dcc10690a701960b3c02e806100ea431c2af81f90f5605dc9684a71951e3174a188325218e0c3c59f47efa9fe3b52269c22523b109ee4fd81ad14e209ecb2290631cf6056450c8bab269e0bec3f78c2901aa441c239847509a643fc8858bef07ca18c418e94030806101c2df857325ce1d946644c29a4b6418c50c8ed515a6091c120824f1fe640a4b6c910c8fdf09ec83189fb02b22eac9a782fb143206b46038e7b07761fbc06a910708e611d487f910b0c62134c5f793112b35134e61e8c3f0e32134c6149108a69f618c6434ccb8962464a5f7d43104d2332a3f7c1ad20c6056450c8e7b1aa63b540478ad3048e389412780b31fe640a4886934f069e4d143f7800b00ea429c6fe80e102ce00ac9b184e9244616fc0998405102a3ccc87f80e507c600225d5cbab16d209a45c64a1997de2f6464e8267183d09ee4fd81ad14e209ec6038019035a27ec538827b180e09dc73d811f1aa6355c76a808f270e496c50c8ed90932037c06c8dfd009e00ac0518811103602eca41910d097e09842a3855b0ab230447f95483a4b60b3404b94831fe605ac177864f24ba4632a41c2532052088410e925d22163e5c31d861f2f9d4e1e538827b180e3b5413b8e7b1aa6355c1dd948301be441c9c3980104a611d481482212215520e538827704f6307c5e3cbc70642431a9c3cff32aea593c2a49560980f43dc9c38c0724b62ebcb3f4c07980e5434a18980d19414e1e5b48b8d175e0e1492d8b74835b06b40ab81ad265f054c4fd519da8fa3fca666c475221533161248ff29983314c60f956d233a2f62637d7692211310687f96d31cf529d635796429433286437f910d0dbf29d437086de94eb33143718c409433330466686ff221a1b9461e446b83523fca0d6c46b290659740ad8a75270e5ac4b508c6f11fe286487b89ef1402279c0d6932e98df59749c396b12d420ee487b8c6f071e0e2c17d8c42ad63056c4f25387acba056cb4680c71daa5a044f24a4f941628cc05b8a4e98e31d5418296b0835b1e1c9c390c724fe07140d681b918e159760af9873161229d4b6d90632dc2500c18e985f0ae65974b8cd0ff2e272c8cb928b16adc35c4c55356db84fe2afaa1bd71917e1317662c82fb18b950c664382fb193d4e1e1728ff3036206940d791092fba3e5a99ac1133059494658182fb161948c64ff82fb13e946b6aa58ff29c4b08f41208243246132f635386b1194b494410d4bfda4b2169a53ac317286d2996bfb8a6494131d8c887446b88d629d40ae926088d729d42358a0894e31b545fe910a88d705740ac8a7102b2291c0ac8d5114ca0bec2da86bd26e2442c47593e514e61e0cacd94d90c625d9c87f846b220d29d665e8ca514ea056c5be8bab310e23cc43997ef16d132f66528a7502b62c8c57c8b3d07021efc65bc5b526262b4a652ca75194a056c5c64ca594ea28240ad8d51190e327463282fb270e16d49b88c9f221623ac3c193e52b3618c473d846d21fd) (ReplayFast.packedGroup 6 0x1a6c884863d0c2637f40538d511aaa12f487f91d51f2e57f448391b7188e20bc41a88370b5a11bca6a8569083e227444f88a511521b9c375866525461ddc3de84f92eea150441180e70122045a25ec69b0c7a184c0158477084a539c4da887710fa503444e88c10dce199c33187770b5e072c3ab944e88d711d42358a5704fe2fe2235c4750e0a00ac2138423221243fc39491d5221a3e5c34d861f247d01b605385d300da2fdc883406d9cf611ac25a806d221237f405384c31952109c26d84d508e6292c52e90ff0b7e475431892d70272096c2d18be101a612f413b93a489b700ac0528815106621ecc0c90ff23aa516c7cb44b58126023c3f7902880db37f401580a70ba6189c5f4982720523fcc049805100da441c28484ff01ae126476a825301762074409922280db029c03684d509a211cc52e90ff23aa096c5f0827717f501b66fe8627304e3fcc0288be92052024c01580a7014a2054408880b094e01b487f91d504b65fe40698ed480db37f4211806c88d737f473d80a7221612a423580df220d11ae885847508d644243898427195511ae8858475005602b440a883310f6401c87f91d50c563e5cc13861f08d653ea254c5d30a12441c23a84a794ce135c52b446388ea11cc885981d21fd0d765388810850b11d423b910704f710ec87f425b9bfa3e5cafe81a90c4e609c7f941ada21a52f476a40a784f6056c13d80a70b76096c47280891bfa06b4142906308c62a5a142c15d050906b613d80a70b7606b412d88e5011237f408f835d20c6118c25382311a3647547ac90ff13f228841f68a1e894f16ec47280891bfa118c0ab815d1436287450184a9071643da231cd531aae06ec0d781c503923e5c7f990c72212562c324862d05d60bb4349857718210d762dd88e5011237f4382835d0e621c94397822b220e44348848e7b1f2e57f425a435d84fa16ec47280890e0a047c196910b08c60d7481484a71bfa3e5cafe81bf0e66431cb49832a86bb442c6fe8705043a3e5cafe861f0e663164883856706ba43fa231d10b0b7623940448dfd0e0a0cb423190290472129e8ea8e7b11ce43fa231d10b0b762394382811f043a3e5c73d81390c3e241c41a883710fa201444f84632212539c87f87b9306a443c8d4872b221a18f48f94463a2161ccc3948c59220e159cbd3910c873f0b7c9704351877e28e2144d6df13e1096e12d815d13e1096e144815d0515029e13d81ad04b6029a167d1d521fd096e1a8825b02ba2ad212dc3510b76055c08f8d531aae096c8d290f7059e0e7a12dc35104b6418c0ab9029144a38945028a2911fe0bec516435186a2055c0ae8ae509d65a4c253435184b6418c2dd88e502ae047c6a98d5708c64e441678b1311fe0d4436495ef221e52fc5374351a1ee418c0ab85bb023e0cb46a98d57221616dc2f184eb018e3b54125835101625c1c08f820d013e169c3e48359047605d40bb919909b516de47f970723522714af4958f0eda25fc42e42cfad1a0b3a231c3bf0b7623940ab81a31aa6355c23186c90d8612a481485b7077623fc25385e309d61c8c39688d1018e44348848ff32a423b52253d1a9094d16de92d936b0f8e5ca497c965b2d262f1a254c5bb11ca354c6ab964909d639ec8d49107149627d2231cd531aae118c11b44a78eda3242231c5bb023e0d54106820f2c9250b427591a92d261794af4873b2b1e15243b6942284b709e41408ab504f216ec0ab825b21ee047c23183610f8e0e7a231d0f71aa6355c4478abb073f28941c58b5c84b709e42dd832d1aa6355c00c91a51daa40a41cf910b0e621c9488385e5221a151c24d825b097e28d21cfc095034628947bc8253108e3fcc41981d9039a075c8848f971bfa184ca824351a0521ad43f08233108e073c0f481e710023fcc88488751bf90b3e3e396c283f70c4c54940a784f60574053906304f6055c2dd81fb0d2e031c76a96df149d07ee0539063121606b413d81570b76047c6a98d57183607ec14482cf2e0e282c92885770f0e0c743d987b70c5219dc22a85a706be118c68142cfa4b6306c48581570b76047c6a98d57059e15dcb498787063a1ecc3db86290cee0d4476a91ab09565aa21a8c629023e354c6ab83510b4e0d4c3e5845520521bec0b58ff112f50d4608f8d5708c61194b7c910d2fea093c885870b18410a26b6f906283f7306c0d6827b02ae16ec08f8d531aae0a241cf87c70b4e12a40fd82cfa4a2282a144cc1b035a09ec0ab85bb023e354c6ab8b130f8e169c2548bc703f716ec5f740a784f6055c2dd815d014e2d8405381ad04f605743fa82cd059e496c0ab85bb023e354c6ab828921ee5c1c1a885a70f921f2c0fd8ed5107e57849c984a7221216dcbb486f599062e122dbd0c723aa4d647cb82bf221d129e3ed85b727c2326488741fb98360b3416790c724b6047c6a98d57015e293476c8a3f094e475462c93972c7607ec88581930c1e18d43d8879716bd129e0d190ff18523e5c0b9882f23e21bd461f435182ba5c1c60d81570b76047cae1829302720d4476a95e1095646a407d4351983611941f482cd015e293451f8c532bba60d2144c15d05120b3416790c70b76047c1968d531aae006476a8a4d094e0d42053c1ad04f6057414487f524b6055c2dd811f014e15d434b85e50dfe031c8868ed5180e43dcabb89e4980f)))) (q (q (ReplayFast.packedGroup 6 0x107404890631bfa136c8858433006e15042db91090392185c2f188152446028c76a8005012601bc814880f044a4dcc44f95352219178e0e488bf101654d403788f9221a014476a92d51fe516de73d806d0122418c20e8dfd0866150426d910b006e1cb47364541883a136c885803707d6441c2278473015a2054408887b239e0fbc2f484f92052531c344817a89f3024ca7582071fe6090432481d323ee3b5226dc03709b510ce73d9063006e3e5c0dd817319aa20d40028816812301b404884f908661cc4b114433845610ca27cce7b006e01b420e910b09b711dc254ce5b296d10ce1f597d5089d02466fe8e7b006e01b420e8f970c4a024488584b50502441c25a80a70ba610cc884945b105e20d48e791c524463b548b594ff221a40a400c869f21ee09641034433896a354c6ab80a3102a20cca8281a3035206fc7f990c7249619240cf87a508650a06239950881233e5c6fe803708ee52dc4bc887f2bfa06a440c8ff32446491476a406d9cf601b48318091050243fc8ea804329923e5c88480351e0220d48e2922309b63b54883846381a24e4a140c09100da418c73d8281095213e4020870508c6441c3968723221244342a08811238a473c42985b71daa01542f186d581a202122f1c1a303a2331413845b78c66491c127902904e208940d1817c8a8318f4020803724463b5402a80d1010a068c0e88ff30492028ca77827088c700dc23184db102a204443d91cf0a82442430b842107dd15063908ef9221a142681480931ccd13e62548705050239ec01b809100da418c05385d31aa6355c7cb8625097a20d441b8831238a227c427922309b63b5488380d10e5a1c8c2809109221a12ac0de9535015a09c4a7e83ed049a40a44fc919f21ee16fc1a944bd9f2e05cc78081a30372069488490c71fe6189cabf86490d260b7c3d492e089530a0473d809100da418c05385d3097a531c81484f90952441a27cc093006e136c23588112212473c08b8e67221912f673d803720c6029c2e98f97097a20d48e292231daa136ca70910689b7118c05644bd82e63c040d181a522123fcc31392ea850339ec048806d0502441c25e84db01b61c14885861d20c600dc05385d30a0213e476a922310322014813910d0e4e1bc48848efd233913e60208055294607ac04244db8502441c73d806d012208ec06d910b08ee28a225ec281220e024405385d30953036c28442cf83a2552208bc643022d0a0673d910b08ee187403680370122035c056910d102a20cc43d94b70842442432195df05010a0e12380ba8503418c7cb817303460694ab48ff2822f07ac9984091850643fc8ea82811bfa01b4831828321fe47547cb81bb0122441c08b8e7b0056442c4838835238a488c06a8ed4850702448838dfd00da418c73d8283221612a4382872d0e464424167910c895339ec03690631bfa0244141910b220e00ac05385d309fe126425494c72052024c0518811239e206c733910d09623b540278241017512a61f58e7b1bfa00ac8318f97037618948ac8835238a20340518005012601bc81497690d4e5fd488444a79cf600ac8318f9703761894a5780ac8507441c01580a70ba6187423b80ad102a204440c887b1016206c40294dd204e4424886872709fe12642588ed5009e023c05d824704963fcc87b8eed218e07145e44091822e39ec6fe806d20c6130c0708091050643fc8ea8f970376129c140d6bb0c624fb42df92d7001e04e408f8f3305023e5a253cf970e0a130c73d910b0e7608ec23a91b726e61a748144283884611cc588409182b2418c73d8d531aae024414190ff23aa5aec31885bf25ae59b409c811f197a08c436a4283884611cc63c8c2704d232aa048d0631cf6442c38b847517fe0244655411780da418c73d8dfd014e174c6a98d57022e0a0c88385090e5a1c8c3829109221a0724a7e9029059e43fcb5d86310b7e4b5cb368139023e32f2167c1c929fa40a435384250c2e54d445e88c11062203478096d71f2e3b541129236850739ec6a98d570ec243fc8ea96bb0c6216fc96b8a272d3a59b465e823085030b24b569770822f39ec6fe802b00da418c05385d31aa6355c88584a9022e441c280828121fe47547cb823b0376241c41a91c52446028c76a808d0126528c81495f722650a060538dfd095200ac1f584770c3a295c0569769103244244028727204e443208bce7b221611d45138a57012308ec21182ce80db39ec0368091022e1cbc39884b52212441cc0e846b21fd045e048870500da39ec05385d32216045c88380dd0e561404886869b094e3e5c14190ff00864d640449393272e09e414081ed147e2ad486393f12135129e0f18088850739ecb9981a30111045e88584c308c60a0c0678ed5011e045c88487352a963fcc23590ff23aa3e5c0d5896a88d71084235428388c6022413c8a28822f1ca4a64910d21fe00dc30e80d7815a471cbd3409180da39ec05385d301ae441c231809081af0374284409181b2129a036ce7b1bfa01b4048910b0e5e1cc425a9109220e109c06b827f0506045c235c473083f185ca8440d79bfa1cc4883872f2212109c392910d0e0a295c23990ff23aa3e5cafe8c4681231c146fe80a70ba611ac88387330e56442488680910932140413f828301ae3b5404780e7022f43fc8ea972681cf184c23b97e28123) (q (ReplayFast.packedGroup 6 0x3fcc02886ea8ec3074c8f647598d3a13e488487151e211b4e23486d3221a354c6ab86e922121c540e494dd29da09c487f847f090a1d647f98e29048a3b549be90f68eb31d645e48ed48eb3193c35684b12a3a4ef492d87028dd300ac393864319963b5402786e91fe61bae0d7806a8dd3190c316934503a645f434846d3af522e6ca5c861d0c363fcc88490ff221e074c02495ec84270d4c1094663a0c64e441ef8ab4894f37f4831806d08d23e5c01781bb0cc639ec25390ff015a122c2438483102a4714883883310a63c04a8291090c46443c37486d31e9a4432369c71129fa1b4c81446e9890e441c241848b07ca418c7cb81bb2c8a08c4369910d0c8629dc3a590a72ee20a9490c87a9218d1b4e6a98d570e2242841388ed5049a467c1a990f68cc737f48318f97037600bc0368469221625d441a91c5015a39ea30ac02f2aba516a2f1c43923a9045e39381168a830b9487b443385da157a0cfc23d0c7e199c44f97a2814f19240e991f68123550437d406d9cf601b420e809121fe029c318819f0876010ca649107221210cca15902901261bac83187190da653dc88684d304e2214442688bf239e081c2f485eb0ccd134e120823d1daa3fcc0e8951288673e5c04890ff033e532488486191cf600d4036843b220e029c68085bf008618c41f2841d1aae10cc83181bd0e323c046238835106e44348e2889f0d42488c0518cd30cce3b5404680931fe618ec02a8ec1205205ac380918725d910ce30c8e7b006a12d40518815106645640e081ab218e2d447f9419f9cf601b4053809121fe18c40cf8049285640a40498dfd0a82418c369897d02d200ac1f2841d0866441c21c91090146205440585e300de1854026910f0f72472a219c0a71bfa067c04890ff00924ec42a090630da639ec03685710c6225f40b4802b07ca107426184330cc62304884845309a61c6420988150cd6472c40587b92d561e5c8ff8051218e073c7f946d3834647fa331cdfd1cf6024487f819f009200ac053806d083a134c40a880b2d5601448ff81d31fe5134e051808d0126134c8144541812243fc0cf80a7045646220cfce7b1bfa00ac04890ff014e18c4036841d1f2e067c83181bb0a823e5c8ac8623221e1ee4bb8874b235e04e42df8770886700ac219463d80560a16911969111f1067e6fe863107ca107473d84b51f2e00ac0518815102220cc40591cf28b644240cf8ed5248a50a47f9419f8e5e2fa48148f971cf65b5c92381a3035206fc8868ff3218e47e432186d302d660e4a0d8db8814f024487f806d083a39ec88580a70876010ca648285220e4424389819f0c7a1cfc533807f23d918f60f191ec8b6f024c34e8f330d8200cc8e4419fa212442c88387131cf63e5c2db8ff3033e08ec39f8bfe833f067c76a80cf03ae43822dbc1ab19a62bb4be4419f806a184c4b580d7035646b488640a7a216024487f83e500da107473d8dfd0056067c0b480490c724ec44be80a720c618f476a85b7220e10e488481c90e2a184ca3f8ff300be472caee8099046e46222dbcdfd1cf601b404890ff2216067c053863d1daa18e4024897d276205a401583e5083a11d40568815101647f48c481a3046e5aac04c804d2bba472a053c09121fe39ec036819f0c7201244be8dfd083a029c2e98d531aae16dc88384392212184c31e8ed522d64434383866320525fcc7f981cd23d9198e10e8099111d18f604890ff0c72012473d802b00da1074911881510165b5c0d191fc8b6f024487f8e7b00da067c31c80491bfa00ac20e8475015a205440591fd03460734b5580511fe5067e6fe802b083a3e5c0cf90630376241c2a0c8350867471440680a307e30014037419f9f2e37f4015841d014e174c0cf910708724424afe945b106a47149118ed522d644343838c46833f3e5c30f8dfd0056354c6ab847501ae02b48868815106645640d195fd03525f5c315872923f2190c7f9819f0f4a4652048c06d0122107421985b71cf6418c3ad910b0ec2111c8848617098600dc1f180a70ba61f2c8148165012654242d687e11daa03442a0910d0e1e090c34f863d1cce1ba442388bf10f622d4a9a866307e21dec0e38759289d1f860498037244620544088801239e34347338ff3059e44323e5c04128551d868318e7b220e11cc01b8505015a17a430b88112212473c77c84f920511d6e20e84da8b6f10cc04885b722161d5e31986eb8456400a2dbc433012201b420e8e7b050a16dc8838447221252dc43e88c90c3a029c2e995092972023c886916b1da91b9e047846a8b6f52dc43e88c90c3a5424bd38093011e44348148ed5095308749b94433812239ec01b806d083a029c2e98f970c4a10cc88584a920c61414883844722123c040de8835106e471444f92232a6a3b5488680d10a831c8c9af4505806e11cca0280ac895339ec03680910866442c25a8f970c4a107405385d32a1211cc88380dd0e6210d422384450a0a4424b3190290952443431e85411aa6355c02a85b7034607040d590c71fe647dc0cc82eb0ca116de34f8d531aae05cc41791f1239e5e841038ff304b2075c8fb956d21ee0bd43284541a21a1a7c31281611cf600dc1f18ed50982491c2c785a3108e04e443d88b501e60fc43ad88d8895345acaa58ed51fe606acbfc882f02e510ce01b841d050a12a2048ce7b00da) (ReplayFast.packedGroup 6 0x47140ef40f582f6035c3978f9702fa1a9c962400990f605841f183f30012145c07180f5306e3cca0bec0d7221a05ec036846904421b2c73d9029096a1a7c0d68815102220cc8e78207248e5fc412c8ed521ee4914884861928b653ec6fe81a30382033c1ea90c681af4434885817b00da11a406b91092972231446391cf10f605f41018dfd04263fcc10c90291bf6095210cc1e330ea087431b8639221e43fc90297151e65084e02081e3092e40a492397cb1da9080e0be910d00da11a4a5c88c9238a231c43d88bf118a47c40bd8d531aae537487f82031fe606dcb5188752a62441cbf8825f1daa11fc242821d042643da101c17b00da11a424b90291cf6024c01580aa82fb05f488641df9cf606b601a91ba82fb01b423494b9118e20cc7cb88c9238a1c1c34d817d1fe606acbe48e7a82fb3e5ca2d8dfd02f601b423481d72ace39ec01a91b70156070404790c71daa0b7cbe6977081af442c06b97dd02f639ec886806d08d200ac0be81e5043a474206bd10b221a05ec03684691f2e39ec01a80d702fb40a404980ab1022473c92395791daa4914bf840d780da05ec886910b01ae37f473d81f1119e3fcc0be8ed51042441c06e8447011105f60f880cf00aa30b4b9d808881af3e5c30f910d1cf605f406b8ff282fb05ec0d49505105e47c4aa8953104be3b5400c90f681af3e5c017861f02f601b42348d531aae49140ec86491daa0674ac5922300ca018c40a80d71066441cbe48733037e493c8638629073d05ee8318219220e128c884871903be129c0d6817b00da11a473d817d2052134c04980a9102247148e78853040609c40d181b1038e3fcc8638059299e406c16f93b482fb18cc020822526e605f476a81d12339128e3ac81df9f2e418c0ef910900da11a436941df9f2e418c036817b094e12f47f981a508d2077c8148e7b006a02b440a88111066473c8ac85e929d5077e25381ad02f6418c03684691cf600d40568815106620040ef8ed5097a3fcc0d284a2897b190c4c341df82da354c6ab80552a3a077c9208ff30f8e06940b990ff07ca010c0939202894f418c886806d08d2129c8148e7b012612f473344a7894e06b43e5817a897b1dec42444a7a0c601b42348f970dd63e5c10c910720c6443438884bd1daa129c7908ff2897b08648839063221a1c440368469097a3fcc0d282491cf600d484f80ac897b077c0bd4463aa62093644b80a4843306b4126817b008201b473d848721fe00dc83184690432443408b91090c2e12f481480930156542440a841d10020b3c7f98d0d08c63b5225ec17b049a08648868117221206b4319804100da39ec24390ff006e418c11294bd02fa3b540e892231fda3fca10cc1ad049a18cc0bd804100da39ec24390ff006e1224240906308d2354c6ab83cb20521a9c77c8225221205f438781a303a2079c7f9866304920d4c10c808d29e90f2e0499877015509360d6806d1cf6121c87f803702f6418c2348f970c4a093440a883310f6378c25e424d849a44340d6806d1cf6121c87f803702f611a491180ab1daa024ca5e9028849b06b40368f971cf6121c87f803720c611a412685eb221109360d6806d1f2e39ec24390ff006e05ec8318469088e12f4417883523e2471491180ab1daa0014049902920da43dc12681df1fe60694a9341df83be5eb20d6c17b20c601b4234910b035a1d8488487150c261b548838e7b0f2e44341678ff3036218fca3e85091daa40a402a80cd079630b23cbc6132972035c46480030ef74714054475ba3da43fa36ad10b0ec2442430990630e2a06b40bd806d08d21b5488682cf1fe606c431f8509205252f4a3e8ed48dab442c036817b035a1d8473d875b20c6442438a84692972232440291c510aa1b547f981b1049209c236ac04100da11a40e886d51daa023c054475b82f61d6c13d4761835a1d66aef817a8dab015436a4117888e045a0d6d06300da11a47cb81ad0dd74424369ce7b006a17ae9268f008a131a7411e943f2f4506b68859063035a441c38b8f970c3e05ec03684691cf608ec248803529b602b406b85bd10324434249880508c21b0434e91b5205106b688590631f2e01b42348e7b047600d40d68ff3094e442438a81bd1e0246dc41a869b0d3a47148869029015602348da41ad806a418c30f817b00da11a40d28975105e20d441b91cf238a2014c3881ac894f61440bd41ada4465ea40d69028893700ac047949b2dad05ee36984a71bfa418c036846902f6441c73d802b015a2054405849b22120724213807089f3073ca89449b80da129c36990631bfa05ec73d802b08d202b440a88011022473c24d8509205213e42f586eb1fe601440d7823d03191bae39086430d4250040e9921b0dd345f437e45098da601b425390631bfa05ec73d802b08d202b440891cf09361c847e6449b9cf6418c8868509221a441c11294651daa0384bae849b145505ee0368469090e43fc73d8031015a2054408880110f6202c8e794dd221205ec7f98051035e2e6c88686e9205213e411e85eb031905ee73d848721fe11a432481d3176a10741f785e909f205ec81446d3894e37f4831806d08d2442c73d802b015a20544088819238a22fc400887b1016473c40288530eb240a4369910709221c5ca7686eb2212184c0e4953e8dd739ec015806d08d202b440a880b0ec2))) (q (ReplayFast.packedGroup 6 0x341a34dc6431995198ebfc882f120d016e02b805a8bd7091c8f28d0c84ab0954c1d45df80a230022dbc0512d5515062b9857923a514862c8920089bb16449ce44d38b264f1a0c2cc19030a313225ec063249d12d62e096ee8953193caba84a9033912be2bc80888953005492d8700894f0afc88244a3894661047f044a3894606a47948f7c894736a40d38de8830318e402491fd04f2060224bc49721f6109c6fa44978842108c6fc448b85ba0ed2242c9b315562c32231c63f0c32199457694fa888f143ca05441f8d5a4e8a1f9c08f01cd0fbe31f866487bb1e9c2af43d58c8649721cfc7272bbe03821a8c09f2c92329217fc5ff0c965ffa143ca2306a2294213dc9dd1666086a12fc9850f6109761a98dbc84b71744c08414f8132053c065425584aa3abc11e8ea484af17d4381425584823f0a126c8950ed9090e0fb864f2c35086618e9398842b466417f40ad811e0862054c813000702a400180ac83c71e1c19041df8a9e16743f841d98f8e1f14969942103260eca0ddc655282d05f62e68099095e05f490485210abd05f62e684ab06a6590a0bdc7b1276e1e0c3e1898282c3473cbd0414d973609248f240d7a04a090c1208ed280db01b46d481c91f2101b60de81bb1bf1014e1249526807b1074203400982f6035c004803d04561c943199214807b035c0bd800900da11a47cb8053034605346fe954b1fe606ac884921b083a111c220910721fe058401e862507de40a443f881903bd05367cb86a10e4a01a40d495fd04b63fcc32192450dd1014e7cb800901ae05ec036846900a637f40a6910702c240a473d8035035a2054419915902e6186487f910903e2110490d41618012035c0bd806d1aa6355c11091d9014a39ec046848b1e9a43fc2359108829b002406b817b00da11a46a98d57090e122487f8e7b014a40a407ac1ad28e205ca052c6a10e4a088445b82150f8e025c36840539f2e035c0bd80090e4a01b4234806900a63fcc02880a5205239ec0d68161102a2044884880110165fe431386432d563b5420e81d91c16431a052c00901ae05ec11094ff1daa39ec7a6817c810b51c4a8240539f2e01a406b80090d4205ec392806d0c9e29ac37d845d00a6540c0ce81a103aa496c86382bf057a0a948878f331196429a029c17b0012035c3278a6b0e4a01b496a84dd1cf63b54bc7817c801305ec03684692216002488486131cf6014c04281a3014a37f407a910709221c4c31c98752cae16dc81440f581ae05ec0528dfd2a963fcc0298085034601b48858e7b08d2037439580f5029a3b54814808f04a655e442491c5237600dc13d8088814b02140d1805300da05ec06b910b0012442473d8469005606dc0e58ff3218e544c24b901b1daa40a487b91bb23ae095a042c05300da05ec06b910b001244243098469014a37f4aa581e300823fcc31f824d220e1244389863930ea40a434e92110d823b5446380cf00aa22fc042841d0ccd0936aa58ff303c6037439580f51daa053481482038d3a48420a6c21d050d03d606e84b1018902968858009221239ec309802b01ea3fcc05291070e265c32052c009221203d47f9863f00da05ec06b910b1cf600ac02984691aa6355c0a68ed5011e039c05290ff102a11fc242880110ea46cc12e902921ee08741a994b4829b05ec06b872b00da00248848e7b0056014c2348d531aae52845e784a9205246ec40a880110f621d4a6e825121fe43dc23f8485029a1fb42d340f582f6035c8858009221239ec02981cd2a26125c76a9029012a039c3ad40538012442406b817b1f2e0934afe81ab2359002688580d702f601b439486431cf60954004940904be05ec06b81a30c5a096481486430e52502420e806d08d200ac8dd881510f652dc3ad400984aa068c036817b01ae03d47f98e7b0e52442c2348f97035237f4004902904721a740d68811239e22cc76a80cf050d002607a8ff304aa3e5c0d48dfd00da05ec06b8e7b006a5f5c0d186430e5211a48c982031daa45f4029808f0d2202ac3158815001243fa101c0cf04050956036817b01ae03d47f98e7b0c861ca41268f970c5a0794a0482592052095412fcdfd022e1104248425580da11a4028802b04aa20548dd4259843a1ab42ef4255883a202cb55424d80da39ec8858469042700d492697c8801300f4004420387ba0a2a0ecc051003243dc12882d1031103d606b864302f61ca40368d531aae0764aba819d002a0194031924f0bee18b404b86fd24b61174a81870109c608e414340d782f601b4234910d01ae03d43ab8dfd040644241098ff3036e39ec25a802b04323b54a7f97f1049a554210cc02b08c5084e101910902f6035c07a8757045601b423481cd237239ec87f9769096a107a101c17b01ae61bc07a417da21201b42348dfd2bfa126c2139769090e441a07acf9700da11a407a91090c32080c814817d1fe606ac73d81d7835a51c4a7d417d81ae05846fe910d0d3e05f40bd806d08d2075c54b81c1218e39ec25a81ad1022473c92382071daa09642a0956c82c301b4234945b02c220d2101cf9701ea05f406b8f97221218640bd806d08d2476473d8015001a023401a80ab102a20cc8ac95fd03823f4486340f59f2e035c886817b00da11a407a90290d3e080cbf88e7b096a5fa40d6420382f644340368469248a3b54923884902c3) (q (ReplayFast.packedGroup 6 0x66c42f4a41846e086cad394ca941352ec854493d86da282242fca471426217c52045938b46164c247489b808e299a3bac89b0eea5e0cb98419b82ba066a44dc7751b6606946e147759bbe5e0c7b646bf890e08ea18fd2f9271d04a6094801d1555066e0ac831e8333066c0cc85ff24490c7e18f89fa87ff50dc5ab43a7ad3a5e740228230863f055418f43279d1a1f3c748431f91360c7c18d8305064e056450089ff074e27aa193d25b063f24f4193927b063e0c140ac89e705b728044f582db13c90c9e18f832687b749b43cd42db81fe0b6c97143a78ad658321b8c021002a003400e8b12863f05740aa9487074e2a3c1828319063e0e9c2b58370874f5a7ca4043718ebe580ca2b86bf16f10c7e18c83db063e0dc41d3970707fe4dac95b95b30b7e4e3c2fc915b02090ffe18f8b5115262d4493083db06321f1c08f8371074e56cc18283ff2c062ba45b9875f287a1dd4b024b51a90e5a7c3e383a706320f6c1b882fb2b66047c59183ff94e20ffa58fc29f11d12c4eb8397d28a570fd42958a4b09e21d949c04aed86e2619a572c4e724fe1a14b304a6984fe29a2563c70720f92aee35885a6824b1e149a141058a921e2477b4101ae0e04940808105155708349164a718a1e5072537c68b0641288e53784d5144529be59284cf163d29a634296ca94cf4754c2449c38d92270a168d0df05a244620bec5af02f9239e38288e688c706ac231414d835e05322f5c1b10bd50a06211828084bf19dc12f4a5fac9a43024bdc5dd12f5198e0d48662949f00ac911414f80ba053a526c1092e41292e2bc8ac68eaf1e043ab4a3f8a9e4da251cc5b5262528d6be3981493130ef44c44a2d8b5a4c72515c1b728fd28a61d48bc28c1b182c30644b38aa612ca41cc1b71071289ea3193b0944b06c497d4985930a4f7a511c4c7165d280e05b8a029443132c64248db871e236a50acb932d3e329a508c19b27f1283e327873c936b23ac5c088f087370e0c1cd48db90d6236c06492a30b0215fcad448c7867e14dc1548502913b0e2cbc548878ac631f209fd2c124e204fa091c16d286a048a43ec5af2519140e2d785028b9715cc3d745b18b8260ba281d5ad18b50f8628585b30ffd05f6baa96dc8023057443e89b502b60f84b4985b10b96140c2bb889d2dce16ec09887830a1e4d9484c92db27664d8c1f291d50eca00441bc93ef276e5ebc51e85a10f8a1054260817d003208d243ec5cb07c226d42bb889d0b625b9c0ad8783241627cc4fc89fd27d227d22e5c15b13e216ec34b85b1113a26d40989693098615dc0ab815b0f060f842e5836710fa426496d83eb087210b43aa87b7088e0c1407e888713fa27dc46389ea910f28545078a110d7a57642da888693273a5476382b11d4521f62dd869707c216c40ab815b10fa27e428589fd13ca27dc4fa89930ec6116435e93e713dd16c60ad89f1113a5a342dd88e5136a04c40ab815b0f060f842d8936525b64ecc3b28011305656dc4f289eb13de27cc4fb8a2113e916c60ab815b13ca288c4fc8a25113a5a340ad87630b62224c44489f72d024db2512c5bb11ca056c4f94a2387c2056c4fa481d8ba62072505ce5914164232510c113308922760ae889c938b4f7494187b0913b056c44e48ff9ac635cc23b8ce6913b27141f0836702ae23fc50089fd13e2279444e899313dd23fe4da85bb0262055c1b388e5140227cc4f889e50b6a0e3c3a2856513da27e447f92db13ce1d54188931524c915962da8564943f38246c684771c29282e23b9076940b06ac6e149c587c227d22b2c3ed0aca1d8c999851a936b055c1f085d302b620721f0c15b02ba27c41f09693312a137c0ab89e513ee27f41b3899313de044cb75499386ea27a21f0c9ff02ae27941f08a011326496c4e2876d14de26d2501c7732716504a4e2c5b9138a04c43e4926e938b172c8d4856f025a04c444a847f213126d619285dd21d90e56625839490fb16cc43e49b3ab9e54b410a4993aea627ba4c3ccf31a460ad46964983871e5f9a2c4c4570b1125eebbd915e91f737b48718e6b203a3e0c9868fe491cf23ecc414883969e555c5e54395872a553c62b439b8736220a1cac9930729234671582b11cb9233e15890ac9193567478d4395872a2dc2463d70324d25dca460c269105716d41c593130b0e20aa443c459110e11ea45ec88525165b3245bc7552f3522ce2fe85ff0f99227629c928b26e227d2447c4612301220e1cc8b6490ff218c61d47778f7a1ddcb4792f090fb16d45904877ab2a308a43acb8917261b945b2486f884e1094868481da462279240bc4252251082e027820a85db593c17682eb18211d8601781c3084e341ca2d4693883a1a4a24bc4970ec1203e11294648feb1a84929443385d610ca3b7ca5f0ede29a2262c4c509a2131c63d47ef8a8e1564a6c47e19832305c60f47cb811e18523d2c5130f8609743f94797af72157a12ec5cf0fda09723bdc0ed05351d868808df7084a43e23adc04123f91d662e0956e8eaf15cc3b287ae8e4f1a9c0b692f92ac2467a392c44100861a4444194c12fb11bae25c886f082a505a262cc7f098a323a0ddd2f903751ba631797b28dab074c31684bd897a562a06bc0d7202101b60368f651ba6070c82f44bd8c922fcc03284bc8953193c254925c8d371c9c34d46d38aba5d2234fc90700a2) (ReplayFast.packedGroup 6 0x13a4b9a83a08f33030448289d30ac60f7c4e580b107d2515c45292a30f3260cc4df97df1e3d1e6648280b10db61bcc4f187bd071a1f8a1efc3df0da302c4270c4e1003d0f7e30385fb2b6a1b4435a80c1120a119c05883e500260fa496485c1115a4efc261893307be274c4d8889911e25a9a1efc60b120a17ec3b486010d1a119c8a780c10b5e15ac2eb88a70cda4a2c1ef89ab13a226f4b7a851f2eca266a1efc65d122503064e78917120a276c05883e907be24544e380c1259a1e644dd842913b124ce48297de8d8f241436389de92430dec3f9878f062d2456482891513b50c66058860b07ce17ecbd58319232d241648283df126e241449980df07ca17ec48283df1242181c3678566926b282c4ad8b20926724cc482892107be181c2fd86ce926724141ef8937124e24841f28925128e09a450549218162478c490892588ce24ca490c905312624d44828eb1129e241449083df126d2486482894330361b6c758984309a259ac49049238842380a456c0b107ca0fa42e09448846f08dc00f482b8ec63c7a2e3c90b08cf066c00f437998c6317c1f68c60847308e400f42d985b22d8c60a838f18150b66233838b2ae50a3614682d906f2119e5c1838d16f50de6b4f838b0746329a16cd16318250a361cd9377142905661c392b2803f4ffc00f828d077e0de200fc9e9003e054c53e401f851a0dcc55a836702b22afc00f85bf157a158c5ff8ac4803f2afcb4f801f17de2b0c92d828d06e62ad41b38abf0f062ac42e385610ad21ecc3d78a6f156d007e00f828d06e6056495f8ac4803f05645628abf2d3e2b0c92d8755157e4edcc06837b10562af409e85cf023e2254a1682d92f7e1bb437788ef003e119a415c28d06ce2afc2b1887d0b0e22b216cc28d06e62ad41b382d90a6e2abc55c8ac12bd620aa16ccabf051a16bc1b98ab506ce57acb8b428d957e27a40a98a7d17f22fec55e89e902a629f42df850f17de2afc4918ab130624a445598be124f60a3455a836f060e0e1c2e382d90799248e5fd8abd0b7e15cc5338bef13d2054c53e8923124a143c55f9327156a0dbc5758ab31702300415f8f96980316bc9584aeb8b9e047cb5e83ad0d522bac8734bfb97de2afc2b189e90ec624ec559815314fa2fec93d8ab506de2ffe2e392ee97f727a455f815314fa2fe6b4f8ac297df05645624be98ad65a0cb6e4be18f8e047c2e7986528812f3e9549456978f0c940fe4bc38b7e23bc8e04b8591b60e3c1e6415982b227a254bc5d32f81056655f8159156a2f1cb4f88db071e2f3c09e8ab515864b6455f8ab90b5a2ad45e18abd060e0c445588a97301226d45c24bcf82b22ad45e38abf1566044c9574bc794fa054c4f44bc3a7f62ad4c458abf957e056c4f4439382260e4a5cdcf7f058a43325c2c755254d2e062d7836b2a3114febc0916f0a7d2bb61318aed16250fbe218843f0abd06d60da83ee96f33194b388b8c96e705b4a234b619c2606a48024b5f8e1a1c247d890010352383a410cfeb21d239c487588211d992d766858d6f0386336a5a8d6e52122453438c9144958f2b1c83c90830e124212563cac70e261c348444ac7958e41ea589d13b0e221c5c8a44aed8e1e1c648a0417182e23832572cb872d3e3222555c5fd2e5e119a539c45f0925299e8c4946a8fa316bc3de89b50fa114ae2de852a94974fe4ab395bc94531d944bf4a1387ea292a47ac00f004a03ac10a477fa96608ea32ccb2d016e2b4a1efc3e5259202c20cdc15903350f5e26b9760875319dcb0543a59bc20aac6d342a3ad5e0a8c50943a1907e599a1bbc57f19690c668d5883f2e39066e0ae819a85b750bc8cc419b83360c6213ac5bf04e9066e0cd89fa84eb03dc07c85732ffa1e1cb29967d23fa477c01383d7041a58cc11b419b84ea16bcba682db074a066c576813d140227f4a5683a113d509d616d837703360ea41ef827514510b6e0ae82db13d90e863de968b25690b6e4fd82db063305544f242db827629cc16d8319027a16bc50089f313ea1dfc3de83a10ad2196447a42db827629cc533819b05b62804482890313d6279cbc485af063209d44fb915d027a2b94a5642db94e604ec18482da94e729cc4f64a798ac64c8a539ca6702aa49ec4f2929113dd06fe7f58dc3037e3d6a532ca6529a1299e4ff815513f6580cb4f8a8094cb1b2c2694a49812611aa523c5ff0cee1e14be14a43a40e086a50bc8e901160b5a509d63f1e5d0ae615c8f469387570c247412982520a6622a8127004e0d7c14c885c90bf1d8c28f43d7ae0e05dc0ba9170824b15e409241a7834e36ca18dcfb521ca06fc709419b82aa066a13ec5f702ee270a0cdc15913ca09f418d837703360c144f7975114910c6642f89ec84fb0574521827d0632285c53985af282229e218cc15d063251dc5474319ad3e27ea13ec319148627fc13e815d07ae51dc50943d7ad3e299213ec3d704fa0ddc0cd91850d96591411b92b70d625cfa521c15d03362bf457c969f15050c660aa831907ae05641bb819b063627b418d885f291e4aec4f7485f93ca27bc3cf8a0086330554a42815906310f6e7e78af0863305744fd83050336217c18c94770ad62a7457d94570cbe1d7c1ed485f82b2217c5238a4294930db4b084a4790be285c0cd885f2522292242fc15902ba066c42f8adb28ee2b9a42fc15d2c06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45ec394831f1b711bd6afa830906222b7236bc01303e2285c16b88e901d6456c3e480fb0b7e1b1c2ab811f112a152ca4b86050bfe17e42ad855124064fb437a86d72c1e1cc4118834f013e04a498c84e700ae1c842294731844209fc3988361235205240af46f58c0a17e40cd86d68da3107434846c78026155c2a8805d024e4684013469f87365a1c5c9469797360aec15b8f9887f7320463f8c8f099a32721bad38d0eca46bc85193f70b7e07c400f83752dc646f43c381030f6e0fec34b96fe87f7004c2878a770c86517c2cb83fa8d2f352468582bd19f9051e009855f04b6051c8c1468d8c5e4eb2300c6011a91182e7b69057054a411a303cd491a160a9469e46019a160afc6c042819ec23efc7208fa51f5e36cc0498621050117ee7b69057057e424a2ecc1311ee5171e81e8f150a3240c227dc86717f913ae2a285550f6511c63278a6a837f2d9c37a41b3805e06a434f41a7837e24e40d981a687f711a444a94d11a1633ac6bc8227045a00d469083cb1a610fa6009984f2c0d0f9e302962921461dc21efcf43054e42ca1e8c7830f0e0ed20f8c1f108ce24c21d0c30524c507c61fd81f086cb118c7ef42338b5e15ac3bb41f184660d9c0f883e706ca0e841bd894d0e8a4c2c494891f1292041c1e843a183e208cc1b3816902de0e8429a83df0f7a0ab4275929887bf0d944a643a18b5e0d9c0b4816f0bb222c443983cd060a4e321b2c3e703e216bc119836707420d943df947711c20fa418c947708e20c1418383de88e30f345e7886b0a6e14d442d916712510fa60b4816f12ce257c2b991c118e24e321b2c3e7123e05b40b7836512590e863ee837b08e20fa44aa83a1070a25da1f4c37d06fe0fa44a8447182da05bc08f8c4887cf05bc0b481f107ce11c449644eb8eaa0c1477d4471803608ca1fdc131046707c411984eb123e24b40b6816902de0fec238894d06324aec49444eb82d205bc1f3892c846707c4119970706f605b40b4847186de11c2119c233129911c64da85af2f1a300c35a826301210fee1be837f070625341f4c31912e50f9e5c0830506d630043aa8f7107cb04c477d43df82d605bc4a48929020e57021e8c7872e1d0e864cf898b06331e3c0b5816f0762041c18142338f8e5ca20f8c94102b6240a0a8c75530ad03064b1892a8163591400f40918466007a040c5f529310096435887101924b04c0181428043004c0b6943480370dd400f4013804a004c48292ab122e008400985bf28321eec00d85af124a246cb6e4021804a004c48292ab0042057a012c0250036004c48292ab02a625a448a40258042006c009890501620f9495592c90da2171cada86b5018200944d493eb135500960108905002656c42a492ab07ca02c49648025068a02443fb8081124d03060108905002656c42a492ab07ca02c49648025068a02443fb89270ae202044d04091804a004c2de80b107ca0fa4258848e8103006c04096dd122d020600d88a525461e6448e4025802616f41f280b12592008448292ab02be506408c86d12b62152c1f4860707ce1804260809102a10086010819b002624149558155122a56e448b4021803605544b4401b920a252a009c933016200840ad8013003616ec34b80830bf6180404089050d1a0094008860b0ed20f948a78e192272443c212836b132a623c488402588ce0094482979f13610206010815b004202c42759190804b008405883e507d2009404084eb1c22119c4d24081804a020406080210162181c1f386010df65eaa040c081004a030630589050bf61da430389a50d9e066c4b791548103008489e8157063100962fd84690c0e009436780210c1624143b480b107ca119c4d580810d7a13ecb4c928f121659a40f8908a810324144d889a7134210a44d54025804a02c401084eb08d2182c48285fb0ed20f943039139228e11c48aa86d703365682012c0810043241405883e908ce03041ef80211362269c4d2875d1e3e268401288cd30661b6c1fd402588ce008448289b1134e1d741ef89a50c1617ec3b486070d9e4b7c4d54021924e0f441d083df01820084590875d0ad602c4a2b8be9114a229c4c792a325161e64b7a89cd2d8a265a010c3d101820e842b585af120a02c41f486c72b7660cc26185d7114a4a8c3cc80212fbe03042d7856b2b76130c2eb88a91142229c94596b50f3a009478f89992d7a2642012c9952d7a2632010c0c100260094010801b13aa242478f89c08f330e349ae46c787a20e8406080b10db61bccb4f83fb0eba2584c2189f887f70f7c06089050c1617ec3b480b107ca44e41fd914723f6139cacf43fb87ca241430585fb0ed244e42398e9087a3181c30083fb0df61b6c48285fb07be1b3c06083a10ad616bc305876901620f94b4f83d113a21b1c4e489652272455423885d7228e229c258928b26f25bd44cd43d184d215aca2b88b1115621cc46997ef07a25bdc4cb925b131d0feeb3395bb01aa241406085af074215acadd84c30bae229c94585fb07be181c367860b0ed20fec4e895db16410feeb33883f0ad656ec26185d7114e4a2c45292a30eba5bd48aa87991392265c1fd973513991e6635e891887430f7c060890501620f9430385fb13a6272c2b187990d9e277c9a094a50d7a09a445288a7115644d4951928b11a60fb41fd93cd2dee26fc4f1899d0db6) (ReplayFast.packedGroup 6 0x26cc1ed88cd04ea2bccb4f86bd09aa2bf4bbf88a7251622f445b95d8919b0f6c4d9802515f60d9c5798af70d7a265a1edc9b3004a0d9c13a85af07b62bdc2b1889d15910f6e4d985af004a09d40f88367159222744f7856907b500964d9802502b20d9c4668adb15fe2e1494a988b06221d5457b88d5b0122a72012c0250022235463996752709235601288cdad3e2bf2012c78303e20d9c46a89b115ee15ccbc2985f123a0dec4d98ac9153a0994a7885af004a5c5c05b856915ea233457849b180222be41b39161114a22c456480c910e60e2ca7883cf13de2a7413188e10d0e161ca4a82cb15e9235656d815982760efc1b382cd070e0c1c00d89b1136a5b1c46a8159255a2bf457b81f10f065ae42c893652e45056646a801b15f623544da801b01fe0c1c1b3838724d6160495683cd02b21d5443892c1136e2bda46ac30701fe0e1c46a49b5a522006c4d9c01115f10b56183836705a926c63a2801b060e03fc1c388d515fd26ae2fa8a4693530e0493e48cd919a1684bdf49a78de661524d2c6f311da5252078c0f1004d25262b992cb0ece1e0c287825b081e10544a493aa92bb03e44ae49a18e42107a4cfc6130c7e06dc333499dad2216da4cdcac715da1c545894999923e111a4a6c617084a28aa4a2ce631c620ad474846819e3a411c15a909287d315ccb7f427584ea0fa45484275abe62c2c1b795f32d4a2cf43408afb027a2c9458585af00362b541c58275079a21b4438882525164b042c3977f0fae11d473d4275abe6251459b85bf0d022bec4fe8955003625345a28b0b2d4a2cf4b4f8b43027a0c14188830715522ba413b83ad04e92516af996a5167a1a0457d813d164a2c2cb4f8b430b5e27f428b856300362b541c5971704c60994554899711c21d8c35a85871e3e08ec5168b1902ea2cbc2bc95ca8d035a9459e868114f22cda340d6a5167a57cc5858b810f7e0e0408989fd128a1a0460082a91f9e0cfc58c88650ad25ba24cbd1610ec65bb2340c94d168a5a9459e95f316162e0418287bf2d3e2d0c3c18c0125222384188875515d22cdc554857312e248f434092d7238125362338b0b2e120e842338b0b3116253246dc76307410fa60a989fc8743253459b89fd2be62c2c119836f16861e1c1d0815315210e8694a88db071e1d541d083cc803f0fa400f49959482007a13ac275003d24e649c801e85b70b6c00f452b8a56007a3bfc77f003d226e44d801e9323302400f42998532007a094c129003d09f613e801e8cff19fc00f498f94ca007a4c6d46f003d0e9e1d3801e8d7f1afc00f498b94d2007a1b8c371003d223e447801e84f709ec00f485d90ba007a4bbd49d003d24ae495801e925324a400f4973a302007a4b7d67b003d25a66dc801e9233246400f49679e4a007a4b2ca53003d23be477801e92c75c2c00f4961ae02007a4afd76d003d256e599801e92ab5a7400f4951ad0a007a421c843003d1b16362801e845f08bc00f422b8456007a0bac175003d08b6116801e845308a400f4227844e007a112c225003d088e111801e843b087400f42218442007a107c20f003d087e10f801e8423084400f46c38d86007a13fc27f003d09e613c801e8d971b2c00f423b8476007a11ac235003d1b36366801e82ef05dc00f46c98d92007a118c231003d09de13b801e841b083400f494f820e5afa4a6d6a51679252e3f191c092931d7453849478b661d8c1c787bd250d250e48f87b482c347c40b049418d5a183a009c013178509d600982749273004c5b942db80260b6a295c0130a550a6600982988253004c094431f80260c7a091c013024524de00989b29193004c464472780261c9a0ddc01303751bae00986ea83b3004c0ec4933802652a210ac0130429096e009825a9263004c51e492d802632fa42ec01310b924ae00997e49253004c53b4927802628fa492c0132d2d247e00992dc923b004c95b491b802648a248cc0132c0d245e009941a922b004ca07491380264f02488c013263d242e009962e91db004c476490980265d1a482c0132f6123be00992f2915b004cbca489980264bb242dc013260120fe00991e09043004caeb47e3802657723eec01323311f6e00987da824f004c093468380261a0a3cec01327dd1e6600988ee8f27004c93b477780264be23aec01325a51cc600991ca8daf004c8c3445580261152363c0130f251ace009918c8c1f004c30740278026009a2f2c01303e21db4294978686370c6c2f281c1038637c22f2d3211f150c5661e8c2b09a230c2184d04920aa0b147b1419b86120c5462a41018202285c16b88e922b61f242ab80eb01f6047c44a86d7282a08e2080c0130dae285c16b88e901d6456c3e480fb0b7e155c08f88950a96525c0cd8239069e0404359847f0d8e5c042f2815e8d8f004c50b82d711d2456c3e4855701d603ec08f88950a96525c359847f0b7e15440f885f90bfe1b5c11c834f0252018c0cd86c70b624c6c39844a78eba129c7c7475d856e0aec7d6473192f6208486f46b3802607c416b88e922b617e42ff8a170dae1f242ab80eb01f6047c44a8239069e04a402b80630476066c2a59497080e027c398932909ce037c359473180261b5c16b88e922b617e43028a170f92155c07580fb023e225411c809f0a96525c20381f10bfe0d3c0948057047616fc363855b08a6)) (q (ReplayFast.packedGroup 6 0x597c11381f1076a26d445b90a30eca497c4ae815327ee24a419081470ca61064c2e4287850208bc098801b02c204b4060862f0186597c1d88287051a1b3cb1589a8851b08bc09881612cbe030400886050d8a539426584fe850f0a041d880f502fa0c74233822d045e04c40b080c10f521bfc4888153137e276c143428188ce08bc07a8131003605840be812d01821eac3d1862f0186597c0f883b307720b9c4da88b70abe428c3b2925f0d8a121c307851b082a0cfa0bec22f02c204c406080c32cbe006c07a81f108ce1224b1394910eda146c2e0874724be05f42d18119091e0ecc19f852308020b9c2af84170dad05f6098822f02c20304b13876d24be170423484890a3618bc9eb93df0186597c11689110036004423385b1261e34fc1fd815307c228da0b0c01b026203d4113822f045a119c4338161025a524c0be82dd1e960ed41de85ff0e9e1d44b0785b10fe105f600889cb139e147c11f817d02a628ec140947714610a0651b8c1e82fb1ad4008831705c60a043f987bb02fa2de40128b6882fb0d9c146802502fa4ba2146c17d18450a0614685c482c304d40968467003603d4117813106920b74295822d044e277c18e82e305be219c8f3831502c21a348de8017003a0b2a0b0c467045a08bc11380f50262006c1a482dd05be0b8c18e89df0a56219c8f383150d9a11a4008815f05c207c44e5851f2b9a0f243d7855f28be1a4448b9241085e270421b816105010f2629789cb0af21eb44e983c909861c6419f8b8f08ba19a218ac52b00221b3cbfa83e90c5e53644e983c9139615e438c95cd062914ae6568d5e859703d423380110262057c85185bf0f560c7400d822d03e214ac24382cb23de53124efc349063a0b7c16e815312ae404c8378fd504a227aa4abd5cd2fa10d26433834905365b8c14e87512c1e17049879711276e0ed428f831702a645b21e4c0110792255c461889293b73ef4bbe82b12169276601c82b12032398c858809313ab557478049d39f6a3cfc164914e93a355748ac49cf9ec23c54164903c939b0b7c0cc49cb9eda3c741649092891303d42449626939354ecb2349bd90ce26f24e3c287143609a450e49c18af213c463b49bfadca09d24decd3b1a120acc6be49bb8ba2173c33eccad0772357a334c5c10cfa19a400791748b13413c2c481c31ec50dd64ab83c881eb03d4117813106ea4e3207ac22f137603d22fdc747292103d6233801b044e08bc116876d1ee6085c2fd8601025e219cb2887511366583c90190ed207a3efc89c8e9108d206e407a49bb8b7e04c47b9938d2c2647724dac7832b3607c406194e50b9e17fc3a485b1126114c60988f148a5b00dca8392048913121c2348227045e08b423384890eda14b429889b3227240f47df80f51d2126ce6638c9904d21d7c3b18c388a633db472c901301ea41da296c1a3065512262408489090e1b3409885310a5a4f5c096867c936335e43878d6e835b1734b6741618eea058470b8ddf1b9a363401a83ca82c336244d881ad1d0a3a3c724817302c220ba4d8d03120763f149158172835b024c0d68815102220cc8e791590bd2081a4d4c48925410d261a49478912707e444949478d9207c49d6874b23ba15cc00f4911b09a3c72471c3952d65230e06d815e917b3da482082b11e2d22deb1387ab2dcd224e45183c890b316fc2878131025a584cb2f91e88dd304c406045c985ca0c821e4c3c90b9200945eb96fd179517265aa96fd1699133e06a815e818303047bd84cf216d16ce1ca83b7224e3e6c15990a88b13072482743759ee61ba49d6857306e9147e8938f9b05923cd228dcfaf1e7a0ac4857450b9f5e451c1648f3c899f0b2479344cb8b7e15c4b7f445780222c221f0c3e10d96115c52e84cf14b1115e26b84cb14d90f8653184cb14ad0f260088b57004a2f6219fc01107f6009419f8b3d1732132c5d2433f80220f2419f84cd172d0f2626b84cf17290cfe0088ba3004a323a0acc011173e009464341419ebe3c4c158901680e740641588f14804b01cc012811307020d9c3df85af10b101ce00889fb002201cc59e802502822cd44dc88f310e60094008836728862b4a0a0c025065a00440398b3d117a056408983670b7e15cc098812d2382050459182cb165a571c56942cb8eca15cc28781f12dde29c411786c512520dd4b15972f0dee0b9cb0c4141804a1efc1c0801106ce32da039c3bf004a0cb445e81590f0e044c1c081f100220d9c039980f1682050459a85732f0a617c553831127c602bc32c89fb11861d744714141804a0044c078b4102260e041b3850b0b6605041e493e310d602bc32c89fb291a4f920a0c5b30ec6145c28588bd02b200943df878702260e042e4801106ce0c14188927f154e2c5ca2e86872706050444988eb0a3e146c3ec82a707d65c4c35a833f0b8212542c48864828316cc285811301924f940a0845713f65ce432c4073804a00441b38911136601cc5a0894713520a9c9954073804a004448889b30f7e098c089832d0b920efc0f88ad304ca27ec55388b7165a0b2c0398827164626c41f049b380222cd24d8c4570b825b42488c159117a00442b98ad330be605a466c2dd122122f60128381270a004459f48b791c62084a4a43db90d621b406492a325164a748c54025803600920acc15900222b9a012c367004a) (q (ReplayFast.packedGroup 6 0x3d436586c3045a0d0cadf85a701365184255873c8737007400b80cb02a65d121ccc1070ef50d0e3a887cc83733e6c0dc911e862b007c1cc80f506865e4c3618f4b0ea20c542e786cb03e21b242ff88ad026a51ea1ccc0f5003e251c11785d883330bbc0cc4365883a021a1a5c46702bd0c56117801f08ce0d0c1da82dd01ea251c2ec4089803e119c18a836501120d0c245408986ca03d40f8834b12320c54390872d003e1b2c3828227045e08b435a846701120e6c1cc83bd86421a1c19243998ea21d2c3a7851305c20b7c14a8398873741bc8928e7f29fa40aa1ccc52b00220d9c0b0813102a6534c08c850b139604d425995cd0abe15843d6832b0d121f8440f9759181e1344606408983460cac190868505be0a54753877502c2054c0444365845e03d400f81f1069624643a585d8869703d400f86c9045e119c2ff86730cde1dac00d965106563dca1a4c34b0f990c5607a8721003e1b24361822f03e21ddc476891d06061fc4a4987512ca23d2c7b943038eee5582165c1a3064224fa146d077084242020dfc425084237aa0dccff708c639fa0bec1b91bb505660f8892b0bf505063d585270ed9007e09880f50d921c1411781f108ce05f40618159037e1e54495801f29ca17fc3a4828d123a596c3f88721271a0b2c1a481410606234418a8463119e3cea18acf0b05623f62181cf531f4e51f40a58e9c82830d2407a86cb003e08bc0f881bf12560a340be94e50e921fc4390822d08ce030c0ac85ff044e1b2448e938d05960c540fc8d0103461e54382830302820d9471b8e330c2e28940a58e1a86cb0cfc7a8947d02963a6a19fc421067d050601d81411f3e3d5471d809308e608f4a7a4303845e03d4365801f03e206fc495828d02fa53943a487f10e4208b423380c302b217fc9c682cb062a07e4680803b03461e54382830306ca397c71643658c32456441b889f0cca19ac31f84211c890c0e1a4822f01ea1b2c00f81f1037e24ac146817d29ca1d243f88721045a119c06181590bfe089c364938d05960c540fc8d010076068c08c86c3115a174409a81530b4e27aca30808d0146205441981731e023cdc1588302869303d4365801f045e07c40df892b051a05f4a7287490fe21c841168467018605642ff86c9123a4e34165831503f23404b2d87950e0a22f40a5839b06920e64231836487373d9c7b58e350dce3a5a1ccce27056239321b2cf190562410a1a4cfc705623c2219fc6170a090c560ac8467051a05f400f94e50e9248e4117832127190c0e7eb903f047a4052165c5d103e21eac852831d0342002c00a806504b50a3600d817d01ea06fc3ca81590ba2030c3828227045e08b4233938d12221ea43d5828d30be42941658f611f6a3d6c0d8823d15310b2e1658e311e7e118c78742cb8562398c1b290b0851b119c1da828d298627647b08f7b066a08fc564428d9e0e3c547188f3f012600d44ea401f8036119c11680f50d861b2c364817d018605640df81f10eca24641468573003e0c841178153060660ac1da82ca8607056407a846702a606fc85185bf045a1b0c36586c902fa030c0f8876512320a3433785730ba208bc39e8a5f03f219440a4891d0597530c140ca2f05010a3633785730ba207c40088107129e2664b97864d0e7a054c28041bf82b205f407a86c90d961b0c117822d08ce006c146938d06560c14083876d02a652443a393d70242174406187550d6a07c40088367247206fc181837b059607e432b872d0d12146c3b7879b2d2a237a165c5bf059642641f797b4859700441b38561059631ac43e8c9f28a23282165c3672bca0f320dfc1070b7e17440ed819105ca06fca6985232346012c013428d864a4e32144c01b077107ee032948882b305f43aa80f50d9608bc11686b503e2119c00d8159125607ec144802503e200441b387d3132e23c447992c110e65dfca2b8569051a057c5448a8d150e131c1fe88c915150a361b383b3062e3bfc1e642898022009454741fb80222c243aa86b503f62bba143c3b3062e530a0fdc5af06ce1efc3ec88eb019207c4008815f150a2b2ca098397016e1f4458289a5161d056623380f502fa006c3aa86cb0d6a056401281fb2d3e2c320fdc02508ad056600881fb171a2da45be837f02b107ee14383670fa623c447992c110e65b7497481fa850f2e44a3b8b7a83f70d9c0fd83cc82b300445c68bad16fa05642da91688503291452a8399146505f611780c082c30b6434f839b06fe00945b640f5845e0584098846701ea05f4a61801b062e08b44888153051106fe08c94d30abe12ccb15875d0c9a24ca07ac17d045e058409880c10186597c00d80f508ce0a042e081bf0232041c0a994d3050e1e8c3d59806850f18bca4893d70eda0cac3a385a714e259bcbf641bf88ce08bc07a813100360584116891102fa0a04a6180c10c5e089c0088287091252449eb876d0a361d1c3f9925f171e171426b81be850f0a042e094c3018218bc061965f03e21eac18e90a512ae0a1c5db96190b4a1f0c3ae89b50f3a58dc509833f090e146a143c2d9171e2d6c135869e85030304b07885929c905f6117816102620304061822d122203d4233817d0f460a0414682e705ca0c741438153267202243ba89c6851b0a04233822d045e03d4098801b02c205f409680c10f561ea43d1862f0186) (ReplayFast.packedGroup 6 0x222c252415582b6054623389f106de03f4500846713e205444fd866504ea5b7c4f586e1071a2eaa07ec38501fa602c07e815513e204641c287830b9e240c4f787bf05aa0ec4083815729a627ec47089f90b7e28d422384b30f8645d4b28801d001e25248b642d593d605544f889ef06fe03f408c836f070a240c4f6828f0756004400f89fb0b5e0b544f383bf04ea5b7c97b886d10e24a2c9608c5b13724f342ea875513f24a7c4fa43bf8f06173c34382790e7e1cdc26186ef2dfa27e42df87990b950eae4f789ed02aa27c41c280fd075605544f8828f06de429a1d5c9ef0f7e5b8c045815730ae0dcc4fd415582aa03f21c2c0fd070a05544f8438593fe03f44f583ab075e0efc1b7840124b627b41928385003642e21d5c9ef01fa055ca3b89fa81fb27ac4f2846713e203f4bb589fe81fb119c4f8834b0b7627944f580fd02ba5a3447289f513ee5a044f9936d308a2234089882d13de60fc92d89ec81fb0d2c23389f12d2615dc3c189e513d60e2c01282752dbe0eac4f781130f7e0dac99a95c720c643dc6a98a3901fa27dc00c89f5035a5ef21d5c34b2d261e0c2dd83ed26c6143c1d543ed93ca0d2c92d89ed01fe5a4c3c1956125fe047c3e385bb0986173c4fb968119de4c221d5c34b08ce27c4b4987832ac24bfc2dd89e5004a45e426f9363080a0fb46b14151952e05443a289ec86e723844fc415182a227fc3e0930682a316bc1b7988b13f205444f7838322fe4a4c18887553012279a0a8c3ab02a227ac1c690f682a31da40a8837313e21ffc098988b13f2615c3aa82ad0f830e344f5415193de05443e047ff8ed227fc11989f08f831da41b3930b13fd05463ff87c10ed204c44f8838311c20ab40a889f88fff27bc3b485af02aa50444f24769802227ea2e1c6ad0e6d153e08985c30b5e4f943df88a50ffe515c413985a8517153c3b481e105151da6287881d276215342a1854f23da079c0248d4f08a6121c2c6859b132220dc0e786390a261dc445684670a2a223c4ad82230542347c40f87690f2a261c28789f90ec6335c6888d6b047a01440d847698a1e1da44d98d2e8a9f20742a791ec85172074233850f2762166c2a6858d0a86289c14547698a26143c3b48d7c8a9f207428786390a2615342a1854f144e08a43b880091eee35ca2a7c54f0a1e20749d888b7003e217484a81fc90bb166c2c6885c916f223c40e454f88ce143c40e93b10a9a150c0e981d108a613bc0e686390a2614542a788ad0ee2256c91d82a10d0226cc6be48ad8a1e20740248ae2911f012428793b10b3e145407d94d090bb10ec24948378a9a150c2789672851760f44c8828a817309044b6804f0172212240ec167083a144c28a858d106e399400f82231a3e2554150881c90b30284013483782ce34ca40ec81d103e187441b80932fc120de66e8ce3056a337a40fccf91ae20ad469c481d9ac233dc15a8d3682cf143c28a963082cb07943db416382c605940b38fc08fdf342468585a685af0b5c07588e88fc325c407d47d983963692334c0eb004d06fe21381bf21a115462a8854d0a2a19a23e9c5470a96019a3d2d76f004d14f6399872d047512e6bdf85a10de65f6c29e84b88dcf5efc2d086f309da5ce4bed853d8fde1b9a24fc4fd25350fa622c84c7071602dc1f48143287214f424f479b8b5a5f120d8c1b130d9089e3e282268ef707c44a143e78bee0f9a3b7c01d11e909f613c827c8cff09e433f41058f0604120bcc17904611d1e018894c86330c6449243598ea20d62245c16d09151cd60b7874b0c1d05ae0b5892c8e5307c447b45b1aa7616c20ecc16b03b1067e0d8819e8e4b068c50846eb8f121e92373c6eb12650e7e394839e8d535c1c42e46918aaa249a335d6bb276208ea29fc0b70dca14fa291c6f10a450fb64fc89f507da27ca332c15b02ba27d40ad81570cca478c2dd88e513e61ef433589eb11fa27da335c38f140d1016b5d93b1306a10142018239001a2554aa6466582b6055c0ae881c8b730eec9d044f385260c920aec4f3235216e447280110cca0572334c067004d1996365856f04f2474c11d457592ce474c4b0456f8d9612420aed2bd0aea15bc2a4815d312a13cc00884e112e61b2c447898f0b42117c2488047067a474cac2840904721cd42fa821b0e06496c3f98329299a23a22fdc649141d17663a3876a86b30d64c3545c59bfa38643e78e148a670154010452f82ea08ea291c4150ce64e6a27fcf15054e4062265ce63054e38c2255d227214657ea245c643128112266348c652d3e2dea200c9f1062627fa1fec62b0e490fee23a8003102a206445f880511b90fbe5b8925b16f50fa606488a51052222ca2c853326a90f260c18d5c8693341469a82a51a810d0e9f990ce862b3bfc795422f81b208d2116c2511edd089e2e786a9276d03d638087e68187030c388871722a5030e8a1870b228902268548f35054e433a00fc34307d203d4361801f07921d2c0f886c9062a524c48e834912321a342b980c301121b2c113822f045a119c00d85bf2dc646f40b08017003a040c555972f2ae2032c6768d1d19ea33846828d591a52025401989d487d3007c1e483e18e96006cb2843c980360d0c18a80f50d9208bc0f88467026224741ccc1610a3d0d0e2e88315003e03d436481f1003604641cc94d3026a247400f88670112)))) (q (q (ReplayFast.packedGroup 6 0x15f635887ff1486169c3e188428733022cb2882dd0ea20e6228dc22306ea1db4374437582620dd21ccc52b0b4d0dd6111801f043e119c1ba850f0b7e615c4c8876707324e343d4834305010e6623380ef1086290cab1852a86eb088c00f821f08ce146c39b83750cf60edc3d480c1128622f41cc451b8e021ac4111821f0a3604d404386eb1085146e380801d128613ae11184670772058428f91bd29850dd600f821f03e20d364768736869315542ab85450446119c1a684eb0f6e613c314873505fa0d221a6c5cd0aaa173c111801f043e23f430086070e6e546c4ed43479b021fbc1648cfc850f085c7b98347011509de190822784ee0542043c01b08ce021c4a18286810f007c11a8135271a03043d489eb2cbe006c2338087050215f44b94087a71a0c7406087ab13d6597c23390a5025a27ac09a822708ce004400d938d0182250c0af831d003e08d448884070f52597c10d834d2c8623743a483750ece0d0c04388c313962a7c4b080251691021e00884671222286400f800d002a146c0708493010e5674511437588ce00440af801b003e1dc444986110c6a1cfc1ba8a1904ea135c28289b2880f398c72082b11c610ede9c693ad1ee50486233812106490d0e0f885ba824316fc1a1878326ca15cc3d7801b0eae0a742e7846703e2143c2ef8223076e0ecc08c82270c1e04c40a4814b2146048441b81250f4a101a2efc5bf0f064d943ab801f03e208d40fc85df30561e749a245df83f21e0c2b9801b08ce143c3fb83b3029226221e4c15307650ede11481e903ce073c0d1801b0446007c233815102a60c5c1929123223e41bc7fb8e050f2a1c54ae685de8687119c14083248513277c4f690b105623ed2140c2810036250c1dc4281803616fc2b987570f2a143c140878704321edc3d7920d128614ac0b090a503721c142b982810f0e1ebc3db801b0432250c144821f0b7e1d5c906801f03e2448c88f8d5f0e261c1c88c912529420d0ca6180ef05c21e621a1c1f1119603e451a86ff2ba21f72140c01b0b7e15cc3ab801f03e2004414e82812246447c85483b70e0a1c4c38a911920de08a47cd834329860acc19080f701f2449c0f682770a52222a1dbc275050215cc3ca897704f208a41e4428180360e540a98280851325dc00d8573003e0a241db8219072a448c88f906f0e2a09d2471d6e30262238a1dbc5bf0eae48341db801b003e143c096823530d60d3444a43b792ee006c2df85730eae007c2e885551ade35d469887b70f5e4d9438a8b8f1abe04c41db82dd2c6e0c748f6965e92ef006c4bb867d8ba219f24bbc01f0e6e1d5c28785bf003627bc2b989770e7e04c42df801f02a215cc4c584f7275527bec358dbc8f33111c326879893db5d0c84687070e2a42424f5cd3b1a120ac467d49e99aee517a4f3c2dd018127960d4900e93c701146a749df9e863d143838f3e8b87170c11b42f987720be44edc74b2c3e5b8a34bc6971f1a43d415f90b893b343b41638f2e862b0c84b7183149277154c49d49d584fe1cfa4e9c5910e9248321e4c3c90371272e2528db713960ac40d58f3e916f39244df88b6939736dc1588f0d038636722bec01f0afa23724e3c131271913964e984a509ca0b240e18da093833d6c164900e937f3a3438a8e8a936b40e438a9036936744d438a912e934b449c85482b51e69267e5db85910f064d9448b85ca896f12dc2af4923924638048888425222d248e4918dff084e444a491c42312451f7e834842120c916a63ef85a88a070d9c5778503160d26463b29856869b0d343584925a0d6249438a870b22392496492911a930f15cc8e64973925e086a4b3c02b2fd525865ac802517b5224e26180db11251ffe43387fe92bb47b4b8295ed0956002cb0e49579086086a4a7cb0714f22bba1e9c367004a0f4c53d4315862e0c524a6c2531edd25269248a84928f0bc4239909721a90916122971a9287054c0a8494186b22aea49fd04b1d92432ca3e8fe2927715cc3268012925b15ac49d8be916dd249e6f695011b4d249638791209107220c01295551699240e48187130e1a3eda481cfa90e0e3eaa47ac69d11e90dde8ae858106ed0d262e785d12abe0edc1a448fd82623dcc9c6862923b923deb14964291eb187423b86c1238e000a281c5630ec6140a474d873164e5a7c54448e58c0a007410d48dfa4b2086a46ed1a704691fe63bb87f883f707ec2af48d1877205846828d41057e356a296c0930a59233e01580a2896f12dca6948c98b821252296c4770a5900c638a8051006210949d4899e917b0b74a9948b79c4651f474548ad8b7e36f20c2c18517a5223e43d88ae8187030c84690910e124202446c1cf2e09222e9d384952ebe1184b5b485d877651345fa47cd8d461f3241bc1f10eca1d9c4cc84190c1d20b61bd95a3062d207e1188cbd047520760028cd480cb019403198532c9d02460b4816d01211ffe1ac85a68f832f7c5eb8bd10f7a1d8c9cf476983a255f22ddd82b0e6d14fe1d1853e8aef2b9464345199d1639040d58e4885af0b5c58f44df8eee1fc2259c1c3035636fa186c5191641066e186819b17ba0c2c5e244a59f6a3d6c0db8db283c71ebc0f187b0880b42cc15a8f428803406478a82b520790fb67ab8fb1036e36ba1dfca15194105960f081648757577c75c87b6870b0dbc1b68c5e85ab) (q (ReplayFast.packedGroup 6 0x473c400884d0317062c183826e84bb18fc12e826f093a214418588bf03690976189830707b206d2111c01f2bbe52c423494f9043f1cfc13a421382c208f4a5881e7011a07440d195df013a61c4423884b239e2004402884d04de0c1c0c585e7024653b20b0c01f012652c40f3808d03a2577c01d900520161c54309869d013a048c36088c5239e55e44b695cd1d5a052e2338011029603340af41238d3a11a423a91d529f2107489f8fff033e420204ed5df0346074447a9077225e3fec3099871047a211c8e788bf109a06d4189826e811b00ec82b901f003e08d487480412bbe439438a808d23fa47b42fa90d70db208f4ab48fea811b43a430987150d3a068c0e88feb0c7e067c284841d08d24754ae9408bab0238c2043c1e70655020e0f3875a8077006c045803b2dc6048c1118467064a271a01dc03b010e020c01d810729a623dc045c223137a00ec08c85d10262030409a857c80770234041803b08ce022c143809d04ba0584111801f043e41bc73f91231f3609ac35e821284bb00945d98b8f11b6449a04ec287013a022c0468025010600ec1598b7f05f20974a3b8bb085f307c43af87631762267c5d342b38116020c143809d011a009401d82b30ebe1d8c0f88a93133e2a32159c223003e087c8aa825d05f10a1e04e808b011a0094041803b003e0d9c3aa825d050e1e3c3f993d70c6a137413a8a83152630dc54442878076020c046808b013a1d5412e876d0a2e009414383a117650a1e046809d0eaa020c143425d84ba2edc13a82878b5e009400f821f06ce2a0c54a92b907064a04478906f224614d496087170bad09762d7802506ce1eec3ea88f111e64b0443982750baa2a1ca0183d2813b023401280830076087c0088b3d16fa2da4134837f20dd022e04680250106004404e8b7516fa0df414790a9291e5b8c045409d811a0094041822308ce02742ee8325050e433c3aa892d16ed02762338083011a0274111825d2ab2238c045c22308ce147c04585b2813b0094541408d86860c5404682b3013a020c00f846706ce16bc1a38c69188a15ac3af83490faa23c496085d5294a175c62f8c6109863aaa1a4c7bb266e31aa1a3c08d08ce2c34a3b82b2868700ecb004315811a0acc01d8223003e087c233876d1932455417c8ca328ee319a17ccfbf0c3e3a4484987150e161c5c8a79157228e547477a808f025e068cb2a92f4826f023c097408d8566119c0468502810f088c10f85d1023204c409a808710ce15f2046c0830076119c17c8281011a087c2338137062a058483741378b7e143c11184670d6219f453a964302c204dc27d94c2862b007c23383d502c244948918edb0e16093c61042f98b7e143c04185cf176e16942be81228567119c22b408d8b7e143c2e8811902622504046409d88ce004404e8b0884bb523c091c13101190276041846702462bbc58385af0ef22c3404e81f10f3e0e4c5878755133d048e2d5846715de1d8c1c9809d92862a12041c467010602744a78456813b0274012812312862a02091c20106f6020c091801106ce2be459a89b9051e5cf44754123860e0dec1b392ad010600944a18a8c813b020c1118131024624bc04e83b7271a17e44ab409d844604c404e821f05ba021a04ec22301061db404e81310247279c7b9409d81061db411182870262030414d88e51e950236111821f010d020e2df850f0446119c3589545013a020c14083b9023204c444a857d0629020e04e84672a8a1ac42df850f0a2e087c0f8825d02460464c2a8a43112a0054006808d04221f0c3f582b30ae64d941e487b70eba0c84090808303b610440dd42b38446007c233832512f60a1c8748e710ed618d413890d6824704c4091428993da45348a5870b210d048e01d84670a1e16fcaa286b104ba34fc2d2857d013a088c00f821f051209d204ec4672a8a1ac42df850f0446087c04e83d1024609743f885a50afa04c4043412388ce551435883b9023204c444a899130d5027623389bb044623f4358846706560c9416e809d06860ee204ec22311fa119c01d832505ba1ac42df850f03e209743f3968904221f0c34193e10dd100ee111801f043e119c0f88375068e143c2df82f90246173c2dd88dd00761fb439b8821065500ee09183470a1e173c2df837505f216ec04e857d0132023438281f100762472138c037115e46fc051403b826200ea097c03513a100ee3088223043e119c0608911080e530c31a832b0076068c0518815238a20cc42994fb04e2092c751412385f20d1c2df850f06ea119c33e834902460acc08d812f09d50ace111834906ea119c1a3850f0b7e0be433e812302c23e6c35888950afa589485482b3224d048e08c8a43064a0054006801d020e048a1a4c46706ea19f417c83470d62088c1da83b905ba0d0e08c8131112a0c56b1280c085f30d1c28783750446007c10f846711fa1cdc3568315115a17442e7855511a20d24a8f82f907750c5610f801f06ea088c47e87370e0202741a385bf0a1e165c2be83152c4a085a18ac21f003e0dd411188fd0e6e54741a385bf0a1e1ac423386eb04ba0d0c1f281311dee152cb1694d30cfe0c521f2c22307c916ee23387010fce0c9228dd56b2f261fca1a3c3750eda146c09a8399044626f41a386010af90e6604e88de868f088c4de86b108ce0e642be8597068d) (ReplayFast.packedGroup 6 0xec045901f058214c2045c02d0002022c6f882c102623682045c01f005a006c0988f23011608a404980ab02420b041548f271e3a3d0c1178811239e55e411f8f2d1e69048605580931e4608a400f801b20ae43a4797822f056a204484e91cf2af208fc79690ce81573c8c114801f00720b0482b90e903da3faa01ccf1d1e8607b4787402d807208a400f8755007604c4016812105be0b942008405128a1a0405589a5012608bc11f90c2824300b409880390452007c3aa8001007604846e68da11b1a370c70a824500665fac2348a1f27fa4ec2090c02d026200e4114801f0eaa00ec09081a323da06c40d790131cb24234505824512cd04860168135026200e43aa801b007604846a781e9001e527c02481b104ba10042e382dd3026146c5e68bd717da0e0c815425d80a200b4166812d026a04c401c8229003e1d5400d8245031220ec420881310f208bc67389451c623a3474282e105ba604c28d82a10c361a741f192051cfe220c3a088b908d254bc747424584a208f434082dd20dd06c600f803b1f8a402c7878e490a5a3fea090c229003e1d5401d8121238611a40d88fc51faa402c72490050c361a74103c22f0e2a5bca0d8c2cd0eaa081c09181b110760b74409822f1289081e02882cd003e00ec80989b508020b74122902a82430b34114801f0076081c028812105ba06c480989b52b9a5c6a0d8c051003e048c41d8813108a063c11e822f1d1a3a2c3af81b0845f024c467418f9cb24234837809304a255e2091c0510312063c11e90868243081c114801f0eaa00ec2008405128a1a040158123047a11a4bf5402d826200e4114801f0eaa000401d8321034605d40bb81e9039e0484103802d080210144a28681012661c442491c5119e02ae0008da1056a379a016c131040e04b409a8229003e006c000803b10ce0a6c14e8751005a37346ef8da11b1a385411e803304465fac9d88a1e805b04c41038229003e00ec05590391e2a404c4da90370c3600b45158747083a102481840ab8262081c0288229003e02ac7468e8b1cb226fc30d823d0ebe6082055c131040e014409681350452007c0158093024611a411180ab2296423440a863f047a54a2091c229003e1d549d881231269088e234930f2fd608f4129839b1d89081e114801f000200ec7e28fd51b86402c7878e49200a186c34e8715005a024c051812310324ec4402925480731d5409880c100aa00e4102c1d505be0c8201cc755003e015409880c10076273c01c801b137a00040088205040e09dc16682e105c6088c27281a91a1639047dd802b2fd611a423b84751f4a142c8ca873317ed088e0288189107620c442282230c465412111ce412af63eea103c05500761d5409889cf04a2094c28f80191d2a0b24751420593823c3a068c12108d20b3406880028407107496b4123803e1d5400082030c42048c6c68e491d1626fc3a34123803e000404980370146205440581231c2a452c80584250b6d080e7048ffb1d0a44d40f6c02b30e2024c91941b5a4065caa0c5c0011be20a9c6f34161a1ae0a9c855414ba1ca0a9c85841159c2a44d48a587472015034644b818e8173024c01592331f29025604a80b8810f4de49de9734807300046d98da105923862000c4670072000401d8ce519d2392c738808729620104aef8e591d16007c74689bf013a39240e895ed0f62121204ec6130d3a071c11e863f04d65e8c2849579040a227c22d8115036a16d49824087800200e47388e41057e0af41528e911c620f84731403982620004043846700720104aef80831d7217e44a2832b03c6006cc14950a8073000409884071c6239041648e910072119c04380550e963d2c73f8e410076392c1909825059a0b7c7458e490a3218fc9a982512a71015601d8054810f00ec0f681e700a900064a18467000200440af4001803e000401d822e80ab007c11a4001a9620104aef801f000247f4af691ed0c22015404980870296034404e80db0acd052e049914b226a11ac06d9142824711dc04e40d1a12641dc046c76304e1021e00080412bda119caef8087095e078a043c0012962119c04384850119027634e801f0006205440c887b100a1b044d98715107a453a02ac041000247b4af6801f007640e404e903d2062000c40a8763111d0006a58801f08ce577c01d81a303ce07440468001206e40e48098fc50e2a184ca3e8eb300aa03340988f1505820a9c81e90190246034481a873f07f60c4c52841238e9604c425540d188764e5a04ec03b003e40e4234847508ee40d4a7c9030800352c40f3808d03a2068c00f95df000203448438fd5211a18fc34e809d0c26080c0918ec50d822014bd18251029641ba068c70503a252c40008fd52bbe421c31f80930346004400f908d0512184c10187131d8a420406884b126be141c234841d0876542483b4001a962079c04681a32bbe007c0b0823d03160a2400082070e2a1c648a1826d109a5fe4778821381a20542103c23d003e024c8a5869d2889000611e801f012600941e28307040e452cc388847109220048e281890002028a103c7150c7e1c6489197a522863bc40688f048317058411e801f012652c40f3808d0346577c0088213229651f431f8ef104d6081c73385e922a6097423482230ace03442588501083a199c45d889f23e221540c5426b908e))) (q (ReplayFast.packedGroup 6 0x18c32a40d180025d2ca6840c19c2a452c0db900a817300046fe40ab8002418a004c001001102a6000925720be06947c840a78fba0bf201dc001041e00ec90b409da7165dca04ac7bd2ead022e0008236811320043204073800208e2035c41d06790156000823a807718a439a403981522022019c001221500c60f8860e805b1c8c9dd8500803f131463c8a21190d006e2c489268003119c098800080331894097401180a208f400d4001800200ec00f8019045200e402a80111c2a40e4846900b045e08f40d78051102a204440091cf003721a40c6401180aa00e401680110032006c114803b00d647b401980311f8a3fecc11809301ce4012018c01f003208a401c8055005a004403591ed0066006caf6802909561d2c03981af304600c2039c03b02c6404c78e8a0b20ee3f54823809323760f8c02880e524e901ae00d8229003e00ec0d181e900d600cc01580892026282c7ea80732375022601d80311f8a40147fd809301cd00c601d81ed206200c481b4033803e000401d8dcd1b42377c6e18a1f047a00ccbf5406b83d205d400d86370452000401d806b1b9a36846ef8dc31c261a7411e80330c261c54bf5819f08d200f2035c01b03d2068c114803b005601ac8098fd50126028c039c03b2026007c40a88111002473c091818f1f2a0a3ca6b904680d707a401d806b200a07b481b406b8346006c01d86130e2a01ac7e28d131a2e024c34e822f0172204440c91c5239e201442995790d8209ccae6846f08f21efcb5a94d711d63f7c19b882280d700ac0f4817504520004515841d23aa03449e2405580720064114801f0022000401d8d8d1c963a3472c8e490d3a06bc02a81e9137e3a2c309863f0062067c28492131d09015600c82291cb200046c680391c9206bc00f8e8d005a004400d91ed30463a140188e8a807300b400880190036073c4ae401b8452007c000803b207a3864748909322aa024c1178811239e25b4c388e671dea403c27c91568033007c008802d000200ec02a801b207a38647df8e9101824554102900f0cc606a41168ef50032147a00dc0550022006c4f5965f007201ac0398f5a80d700e402a801b2cbe27ac008806b00e7075485280718f560caa035cfdf05623c3a01cc0550036101c00f818300d601c4a618019132601cc01c894d121901ce000803b1ec236ccbfc8811149d01c600f8001007601c47b08db31f763dec1288051066a0b4c9b34071807208b4486406b8036004400081a33046272a01cc03b00e5006e096801f0022006c000803b29ae5b8c16f82e300723d847208db31a163eec7cd8f5b005601ac12886352fd611dc7d240398022006cb7182e305be535c096801f000200ec01c8dcd19b6363470a8e051b8601ac01a82510c6a287cbf540398076004400d96e305be3d248de80e305c60b34a6b812d00aa007c01c8fc51a32402c724861f00d618a431a90051ff6070c23b81d680d71d2c9a394d703e247743b887a90502111c49d97ae807300bc00f803b00a206a401c90391d1a448c0498251031220ec42285f10ff900e60d48051005e004430f89072f9e20d42f6863f1006609401d903701263a2a008c01f0036000401d80111ee64e3402a91bd002e00e478a8f071e86022c718403980224e3400d8f73237a005c0558001057a39046d9803300723a8c0278a4f102a202c03581a3034e2fcc18d403980220154012c0d302a1004600f80ab005a00ec114801100e2132c1ef8121026a009401c82a72032024c1178811239e61c47338fdf280242d201cc1350452007c01d8f15014e00e2012c1c5003e0f7c01d8089054e3c540128e94811300ec80c8ec7004b1a7404a80252a2d01c601680ab002201c43d0862d0452007c00d80010076219c8ee93ad2dc646f407790a30f4e16fcc408017001e03b44c281d328064e5404485971a4233ac66d8d751a3200ac11140898abe106c25a815080e308a400f8001007640f470c90931d224554049822f038a2054408880b239e2f24c388e671dea403ca009156802308a400f801b000200ec0088f471afe40f470c8d7b21263a448a79155054e024c1178715216e204404e91cf201e55e4796823f224d004600d801130f25854c2596e2802308a400f803b099601c41ef8121038e1c5409a801101120f14139884f102608bc27f4011826a01c400f83df0452048438a81c70076052c1538f1519fa1fec0088e94829704d4038801f07be08a40908715038e00ec80c8d3d0ff6004476341358002062c6d0401180e208a409081c7003e0f7c309801082433c741539046802301c4114803b02420a9c78a80111e39048603882290076406482380118d3a0044103407182963cfa008c0930056028c40a880b017208a400f801106ce11a423b847908ea04d409082890e6e2cf462d88f12582582403841358452007c000803903fa47b40b0412192ba4ef40ba82f505ee04840b08071083a4d62090cf391e7a4d6490e93b0815700b400d8001007643b46f8901f1a86351c00f90e90d3a39c404980ab0452415c11780b9102220648e291cf100a214cc38896d1cce55e47f58ecd21d608fca899401219e068c8728f2d0e2a184c84e82730d820cdc19c96b50b6a11bca3a40ab9ce2007c87480010076407c00d938d1f1646f400b80550117187c049812f034e529c18d402d805a) (q (ReplayFast.packedGroup 6 0xecc3e187c529b2183c23381530b420e841a28149024a00b201dc467011a07c400f87830e0a00ec19081430f5e057cbd793b703be615439b85c90b221f0c4e982e929b2539448c8411082a05ec28491ef11460604055816302620766a3e81608303119c1b78a9e82bf119c00f878303e200ec19081430f5e496c04686ed08d65364233808d00760c8492d801f0f0607c40a187af0dda11ac0aa87230de61bbc2e7891d2b5660ac39a831905ce1d942af817b02be089410d946906f9057e23387af02be03bc1d580e082f70d9cb3b414b88ce2ee41b58bba82871ea433d88cd122d00ee0f8801f277223b4390808d00aa119c0f8801f277223b448484b90f26181439087830f66613c04681552bda022c235800b001a00ec0af80cb073d041e233817b110e06ea062c34f30f21a3411a408d811a007c0f8890b04fe050cc2f87830f5e173c08383b1247261544d383191f12167425b872b0c6a0314227414388ce05540af40fd823e0b82046c467003e1e0c0f8890b0f6e09e4190401f803e15e42b984b501f9007e0a1801f03b21b6c1b7808d003e15e42b9878302aa060457c925b271e5c7c1bd814b079a1eac435813511121d8c65741d9811a007c2bc857302aa56dc1b78af903032cd420d93dd2e260a920a1c4670a8e05540f88142811b119c2a3815503e202340a1c6e72f7e1bcc2d097af068a1302046c5730af2007c0a1980b03b248e49db86db176e0dec0c0836f011a0d1a0ecc143003e15cc3dd815306e5050e00f85790ae615840aa814303b2119c3dd836f02be238459097570d6a09fc2558502828715e42b993b70db6050c11f834796422c54af38b2a847f15e42b9815503b1050e2bc857302aa050c0ecc467096a057a0a1cbb706f6007c2bc85730286496c1b792ad22c20c1445389c525160a944dc95a482870dbc046d2ad060a0c1c4e28ae10549007e23385790ae615843c18155003e496cc0587c7271e5efc1bd81bb02f6057c13f84b50956060c15294572b0622942ba80c901fe050c9a4808f0b0e5d5c046887c82f7119c0dd817b160106ee2338b0882f7119c3e3817b191a30742508b8a82f7119c2858a85027a2c0a00fc54308ce05542b9857903e21b9c25a823f0d921b0c0bd8723003e0de20bdc46703e224742a393b711da05ec0dd85c902a6076211fc57904fe15cc25a84ab03e20d1c1a681550ae615e4380801d28d20e1411f87ab07a10e16233838508f216221bcc3790a87119c4f8437988ce15e42b9827f095605c4895836d06f111e6233836d18ca142c63041818232150c2e785c10d9611e428f8a43011601cc395818109ba4eda2c4c46706da318a2bec1f102a615f227fc6c309fd15f623397228aeb119c56e456d8b7e04e21cac467176e13941ca454b88ce1bd20cdc467033514f623383208a630e2c1c78c432d3e58e2297d0691baa1094832452d8b9e077c3f891e70eed147e0f88015001a51a417a451b8b4604e228cc46707650bc686890db08ee0bc2285cf1f058e4d82284c7830b9e034c498430d8066058c3838276847f04d4152823f0a060c32000c00120c1125e00084968a0f00043ac450380023102280c0010d2d13fe00085c289f70004bad40918002024227cc001103d0b5e00082d689d7000442e44e580022fd2265c0010a791316000852e896b00042ba44af80021712255c0010cd5129e00085b889470004637449d800254aa23cc00112bd11d6000896e82030004080430980020c22237c001094d02c600080b085470004151446b8002265222dc00127b10b6e00082da88af00043bf443b8002128a20dc0011279101e00090e6880b000444d429980020a62094c001025109f6000827c880300044e143fb8002263a1f2c00113190e9e00083a687c3000435f437180020dc2036c00100d9035e00080d687bf0004862427b800209ea1ecc0010d510f4e00095c287a30004b5743c9800215b21c8c001072105e60008178878b00044b443b780024ed21dac001233509560008254874300044b2439380025fea1c1c00112090df6000977086eb0004b2543678002258a1b1c0012cd90d8600094d086bf0004ba7435b80025c1a1a4c0012b250d1e000895086870004af7433d80025902199c00106650ce60008bea866f0004aad43358002564218dc00129150c5600092e086270004a20430b8002277217cc00126050bde00091b085eb000439842e180021aca169c0011c850b260008f4e858300047f742bf800243ca15ec0011ce50ad60008e748567000476742b1800242ea153c00121dd0a9600090fe8543000482d429d80023b42147c00121f90a1e00091028503000473c427780024432137c0011f2d09ae0008d2484bb0004693425180024162122c00121e108fe0008f32847700046a542398002354a09cc001027108de0008360846300041af422d800237ca114c0012201088e000905e840f000485f420580023f2a0f6c00120b9071e0008e76838b00046c341b780023e3a0d8c0012179069e0008dd2834b00041b1419f80020d6a0c7c001204506360009028831700046c9418980023ada0c1c0011cf505c6000910682c70004884416180023fca0a5c001218d04d6000910e8263000476a412d8dbe2cf2091c4612cf1048622e972c81df000411840e7823a5dba072cdc116be05c2069c4190abe) (ReplayFast.packedGroup 6 0x1a061b58b4c89df173c277467f9b363b8c2128eea81e303c46e146678656199a33ed0911de63a3c8068e290cf7225c001466b86de17a2333c4850ccb5de46f84663a0e2109483c435d8ae6490c3f1423d9c1a40d48408e891ffe000c11e91c510a60d72320c2af215d188e3b69013206a40f431190368c7f1db47448e591d163a44311c719198d0d761ae836904d9187e0158003102a202c30f8fc50796403230fc1af0b6d05864ce8002826305c40b081310156058c38c947c88a311440a744ef8f8e047c4d4422389de053a092c1a7024a088a30dc9550b1e16fc4be840327a2565a038c0710f5256ac4518ccf05d9184e02a862f0c210b064898150856314642e28214840f3a3c77981371f79049621282a0815302a409282c083630ac40d88421040d05260a484a2892f113c24b814e89fb13f40a7428f851e11cc140461180aa58d4077460d86d65d6203cc079029d182e1b78008881f103c0a741bfa4d62ce41e6415b841e083441f4157837e4362063c15b02ae5d04063435d86ba08ba178c94705e1119e233954480e3119c038460788ce25220c2c46703091816233882c89d7119c275457788ce15da1dfc467077d0fbe23383ee89e7119c279448988ce12221dec4670779121623384848597119c16544a788ce129a295c4670a55133e23384ce8b93119c2e4460188ce1a7a2fcc46712410b6623382d88be3119c5bc45ed88ce25ea2f4c46711cd179e23388748bbf119c43b45dd88ce56322ebc46714310c5e23383168bab119c69f45c588ce45ca2e1c46717a916ee233981e8b73119ca55433588ce0cd22d9c46717b1165e23389ae8b23119c4d6458988ce315a2c1c467191515fe2338c848afb119c5c3456188ce31322a1c467134514fe2338c868a77119c649453788ce323229ac4671929142e2338b048a13119c5c4450188ce313a27fc467191d13962338c9a8983119c58344b788ce314225ac467192d12ae2338b4e8943119c5eb449f88ce2c0a23cc467161911d62338b0e88d7119c54f441b88ce2bba20ac46718c90cae233832a8773119c1dc440588ce30621e8c46717750f262338c1c8777119c60f43b388ce30121d8c46715950eae2338b90874b119c5c643a188ce2dc21cfc46717150e162338b6486f3119c5c9437388ce2a12194c46706510d7e23383ba869b119c653434b88ce31521a3c467193d0d162338c2480af119c02b8063178d0c9688a842322310c8623381a5046e0a541dd431988ce0cac19281f905be0b94272430f8eda1832174c46706490b9e1af914685ab004c3b6428b8a521dc213fc5792849095e287828b23a5054e0a8846705aa51a400981f104fe095c33791db00aa03bc36189190436054c4bf832107761c945a5850084af11d413f82d505d2101499f933d28d2004c0f880f3011a1ec42a282570e6e1ad4364965705ce273418a425784fe13fc187805513aa595c2768256861f09fc36487232cae038407781330256054cb218ec12baa2262174c5790d0a023216ac013125e0b5436594e52bfe17fc0a8827f05d248d4381849e85d35c1413f933d29ca17fc0ce86cb2bfe1a3435a80f3267e0b9c233814f29ca17fc35a8bb52a861dd405c83c90c161f041e383a50846435a173c467029e228c251836f0f810b56b828055059309fc0a842a3a37a0a8a15cc44f029d09f61c594131302044c1b587bf10fe209a11ac53f0b0e08d211fd2cf072508d605b853f12b2507c2c188290a760b52119c45d040b4f440a7409d813a1dca0fdc4671845075e330865b03ad076604580ef02bf18cc367414f82aa057c13a81d903f6053c0098b1a83bf22c443992d883b3076458e415f83be05540fd8b1703c62bc458b815f03f62c44566836f0b5e230429b889c83c70e04089836b0f7e2e0496380c910c2231c94441d9959a078c0fd8205046607643a28ade840b07ec1028157150e08d4b2c420583f62c5c1b78204846b0dbc0fd41e383f62c6c0aa81e28467199413a421981e6256a102c38d24ce548c13485350afe5c5a0fdc4671601078e1198b1683b307640efc943150d07661b787bd162e4a545c288e10eaa0c4458a98091541053e0a7969f162d057e09e8b16829f2a1c0a7815f02a6296a0afc15f0466054c530415f829e057c56f815303b251dc52d41d986de1d7c91c87bb0f8e49e4636415f88ce0c3c1668795064a13ea0a7c15702b628320a4c72d0171050e0208054824b02a410281bd0591041e2338195032e0ca2016c73505c1007e016801e81e340142128ffa81730a9405c842302e103164ec82bb0571023623381e280771b5c078402d858a0b0c7a3401f9f7e09bc1638f068027007c3c1803b0d0e1ebc10c808d0b9e00b437786f3024a602c3e3938f023e004c0d280c52a1e053c04c953d019607e40308e650abd0316092801f011a00ec34382190f061c1406282390156058c09881d90f8e173c65981fa818b0dbc0aa801f011a00ec34382190f0600b437981253016173c3d786ef271e004c08f87c7034a0d2c06280e1287613f404f8895020d0316092801f03e2023401d86870f061ebc01686ef30161bcc0aa80db00fe24543b281068027047c0f8944d00260312092c03b04fa054400f803b0d0e08642be402d88ce007c3c1803b0d0e1ebc10c808d03e205542e795b72f5e4edc0ef87370e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x451433d805284ff135c2668b2c84b71cbc37a40ed81f216f4287816b0bfe17f42fa81f12922149c2948785091e10549b789d70b2a168c3f1841900b620dc12d80ed0fba09fc321852d072a0d7c0be427f8a524dbc0f880f90bfa16f4247859502d617fca4887e3106e1f7428787850a4e016c360827f0a7a1eda13fc22701c105ae2ff85f502d61dc42de84d3092214a409c416b89220a2c0b586430bfe018c0f885fd0fb619d42f082750bea0e640f281e902ea1ae420484d3064617b41b0859508c214943ee945e82d70a2c03181750732178413a85f50b82134c290849326760d842ca846104fe05ac327864b0c9a1ca4292840901f65e4421f833307360382199c21d03c20694b1e80130bda0ccc9ea90e48e5307c42af825b0fba51b4113805682d70a2c03183990b82134c249859508c20d842f081f10b1e0734af1872902d509fe2fe85f50f0a09fc3bd81e103ce022c070839b24860082394c2750bfa17d40f8891f0c961e4417485ed21d2254c86f428b80c6089c02a40638bc212448f680730a42134c2e083232676018c1b0416b808e17d432a80d302d5018e23085fd043647b42fa8063063e1e343f894cd0515018e23085fd043647b437f8063069e0a2a031c04708c216542cd85ff0bfa17d40f883d322b603ac3ee883f004e5f64031832a8bc30b24ac7416b88221f8c20440638bea09fc3c285ff0832195402c89cd00c60cd40b58409029d00762488015003a11842f08728851717fc2fa837d05160c5239cc401029e112c0f383f513551ae682886b921ba413239bc519062e1c044924735882219d422840ed83e203b43ee922e8e671cb432486d08e63142c37183b08e5710440a74301865a0f9214dc867002e018402e829b05c60c02392c2890e6e09d2391c14f057207e42b893b08e13190c36846f5844e114a377c40700251bb619880128dd7104c02d814e8dcf08940f5858e8dbf0db400946d98d0a09d22ccd6bd002513b627682748b1f266c2c5c73904e9067e0cf80128af3015426586270da10fee27b83fa8adb103c274844c8a37162c2cc43a9863a0ea220dc67904e910562bc86d8871f163c28d42ada3da4264b829496837f1174278410d84ea19e436f4013821a09d41c78afd002606fc156438f82aa1054b4f82ad92862a0a0dfcaff0f7a106c1c78155082a5a7c57e81bf15b623841b782ad15ee2e143aa831111a904360aa841b082a250c54196c906de250c54185af0dd603cc37383cf2e2e20942b1810d0ada2bda375c36f0b5e4fd457b86e7079e21b4438882525164b042c387d50eaa26da373c2691591167e00982d88583138c16080e08b1b13f415c458189fa09d21c3c42508a10c1e2c6859f027106fe1b78943150606fc20a96c715f906fe54184150dce0e1c07f8307170a49ac1e68aff0b0221c400992c104ea06fc4db46e9802609d2373c3071286105457b8ffd25591b7e273840f0895105630584148db3104422546cf881e12fa360c50f06b91a06200840f029d0bce179874f053d13c620784ba82a313c40a844e989d2054203ec07d02a113f627e815080ff01fc0a8407780ee054227bc4f702a113d627a815089c7138c0a844ed89da054206ac0d502a1037e06f815081b303640a840db81b6054206ec0dd02a101ee03d815080eb01d40a840bf817e054205ec0bd02a103360668150819f033c0a8415b869e056a0abc15705710e561bd8394896b1a042554109896a06ea02bc10900ad0c863e48320802306bc008469586b62472193c32703051a2697483aa8bf361ec01940f5a4b603d228ec5630a39048e2e081228af71e1c4c3452b823a0282246c5f905b1008e011876e863f0d6c18f43998b1a12321abc3570731021e92d808688cf119c295441d883a15ea201c41d0805102620e840888a7107434a414f88a6053a225c44b029d1136226814e89cf139c0a744398872053a1fac3f5029d0fe61fc814e89e313c40a744e989d2053a21ec43d029d01f603e814e886b10d40a744318862053a217c42f029d10b6216814e8d0b1a240a746798d0a053a03fc07f029d19d633c814e8ce319c40a743f787ee053a2bcc675029d10de21b814e889311240a744418882053a222c445029d10fe21f814e80ef01dc0a745718ae2053a209c413029d1046208814e880315e40a7416b8ae605aa16dd53b2699024604882da85f30be420041bf8eaa06fa11ccd451a5e0f1c11c46bf880e06941d6915a8d531aa470644a5894a2d840e18a048207040cb9b468b8d16053a032c065033908d637282348d731c5c384905281c303840a845998b3204e2171c2e32d3512362cd825709191ace6e48421084e371a331d033205e108c6e5444f889e053c35986b90cc6376235cc421084e375a359c44f029e41e46ed842320e51aa689f842522551a7e8a5869d9c2a109489a46979d52092475e42978f16010400e829701060852302c60505b114de71d8e1b1a1a38ca1e5c72d203e39c486b905721d6437c01b8473079512de1ff8b532d3e2f9225ac36b15f10f2659084e5096a12dc29b86b907910cf619e8f3489130db424443258c6a56aa14cc35b053105f61928e048037006c3ec904f02fa36b20d2c11f034918067078423225916ae49182b885b316ac30082d88b57260cc23451d8b561472341d0531c9e37447e480ad1d69) (ReplayFast.packedGroup 6 0x17c27e80490c72095c0b4814f0e560384209840f004e026c2d3875d020d017e01e807e80af18e4024803d276225f48f68257272a1a14b1391e902564ff200ac15523da089c045805702d2012431c897d003a4ec4063803d002a008405f841300be038c33a86850872464c061827481c7035439140158c72012400e803d00ae47b411380e109fa09d4274842d0bc6022c4a1816912fa4ec4063825701c6041400a8027149a1cda00ac16904ae18e402491ed12fa00749d8803d0ae2015c4a18227011603842f1842d09d213f407181050b9e005410891a705ea1ddcc4287b928da15ec0f241058b9e027c08f835307bd038e0ae8274818f005c07b82f480af007431c8049007a0c3a00ed1ed003a01d402b83610232168c4ad80c7003a005c31c804912fa47b40b480e3039a0c8c0a88155044e0b04204810530ae0792082c10501160d8c4ad8015032a1c043f8419592b6005c8de836102320d8c24683b9067904160828194839b08ac24380e0832b09d436987a1039a057637f828881c7007402b83610232146c4ad825702aa0354269822501c615040f240e380be004c92185c505360b5a02bc01d267a0fd429480c7002e18e4024897d23da095c0b4812b044e01d4160805701c2018402e812301c61b1411e40e38c7201244be8257064605ac17784890b2a1e04a13405782d247b41138075002e0124160933d07ea1494294827508d218e412b848708fe035402b85570b9e154c03386ff03a60a2202bc075044e022c07185a70d5e05742ff863b083206542af8a4d0446172c02b4223844e022c13a81a302d2353c3ed848b0bda19f4874870b20ad057613a81690eba463c1118fdb0511038e0b4855d0aaa156436985a7149a074c0e786510d5e1dec36340c7803a0fec99e83f50c72012420486cb23da09e404584e102ba007400b897d04ae149406385331286133cac783230b2a117c1ec87030e75031e8f68279003a01d427b80e0803b18e4024897d02d20bd407184090fc6118400e86cb09ee0c8a00ec0490c7225f40b482f501c610243f1806b0dae095c063801d044a039c362822b02d202f4091823d923e088e2e58d4f24c5048e13a808905b63f6c5a840c7809218e44be816905ea038c20485250fc601ac8f68257090e036c09185570ab61574063808b041a05544a1946d29d20796004814786d2004a063c46102d208740738147018e133a091c169009218e44be82f501c610243f1848703ca05a4024863912fa0bd407184090fc6022c106821104ea03dc29286d704ae0b04233812304461bfcc3588b305121d342069426844709d43bb875d2ec6517c14441e5843a039c0638943099d038e0a8822308d247b40f2822b044a1b1418780e30a8a173c2a985cd029e33ac6988cdb03a61be430f40e3809218e44be816905ea0fd436b822303ca08ac18780e1128603ec071979123da095c901839b04561b1411284690346126420793570012067c3f6920f0df61f34920835f0fea489c39c832d059a08f4311863f0126000c40a88111032215c8e78891041213642f7813d05222ea485b430f80fe47b20f2c0490c7225f41fa82230a3e47b40b582ef2676148413a851d03ca1a2c6a7808b061e464c2f686b88a3b089c244c08b2326163a111d1ed04f21b2c11186850e7d0da61b4848887b30bbc070878924850bbe0b5849308be00c2170c1910326049c49c82e105de0f62286c4fd029d0ebe1d7801289cf0b2413a445b8baa0b5a20ec08b0132038210cc21902dd0ede8488e170c3e3a3a1cccdf1057221bc8694395875a004a199c333057103f607e801286b70ae419984970b56127437643338d66198a198c33101c20164aa39453044a163a198d513101e5eb42c7422d845a1094153426f84de0a94281897885af0edc0cfc2d7033d0cbe33c84e70d010b5e16b8a0884b706a44bc416f98661474096416d82de05b41ad8013076e096c16bc331065e406212dc16f02da0d6c0098a09076d07de3ed8675083a517a085c76d0629041e208842d0a19028613c817700a902260b58275014a14941fa846930fe0224324864f0ca62d449ab822b044209fc89f8e891f5e075c81a4089814a1494c3f816b04ea0fd407b850f08d2028432386450c86114c9ab825b034609fc7ff91451ad2157c04480ed80b6490c0704089a1023a244a1800302162054166808881430294292816b04ea0fd424180ed01f2143c0f881070dae1f8c0508b510442009429540a1b0fe09d432680a105d207dc26b84cd12860b5c05e812083ef451c0b88d6905c61902050d87f02d609d4050914702e20aec86f40a18666121411381fd03ee033411280a08667135c87286610e3219745f8822720ad041ec3f827503e2005420c81070c9654ec02d855f0fba17b417490e51be2109c86f41078caa4d5c3c8827f0bda0ba486f40a581da03e42de850f02d617fc0f8848f2a6e3d649b789d72586165422e87e30a9215c419981072bc60e541cc86ff0bc2029411585bb0d7e116a2f0c7f30bc2089465e80f5069e0ba410b45e180ea05e21ccc6cb02d50e560b586cb04ea1aa426b84cd12860b5e5d184ff186a5dac66141078bfe0654083819723fe0b5a199c1f126de1f8c02685bd01da4b0c2b88f59091e1174a9b816b08d2192432186cb0517096c13a8453034609fc8408fff1d12)) (q (ReplayFast.packedGroup 6 0x19fc26682531779002e2e08155001606fc13a80190a0e123c4eb812b0b3611740cf85b10c860034066844f00fa1aa2006c0190a0e1704247845d001606fc2cd812b13ae16c43278643033e0554006827508d20084112806100b601f626684d709fe09a461a40218032141c2e0848f08ba002c0df859b0256275c2d8864b0dfe00843f94079953629ec07f813d177e16cc04e8be680430084077800b037e170400c848f0b36141c09589d70b621174b88800d0d9a533428380a50ee20c52030c28d210d017632181eb0da1016e89f8fff1d1240d477386611e62000a00cc00b001a1a8400a80ef04f6002c006801905b10086005800d0d9a4dbc230830b020e00662ce805a801b06d4248400b82f6083413a800b018600349b786cd00fa0082005c29102f609d406186cd001600541128045003205e400a827501861b3403c829102f60124058807501c24cf4030805d014a26647ed8020803305ec02280b10fc605e4bc897b903ed002e13a80c30d9a05ec02489430042002c00c86d10c8e4d5c06580e1007e0d9200cc0b102f6115c00587e301de09d406186cd00f20a440958049128617040d180190cee1154288930f2406032c070803f004e5ee407581f6803302c40aa817b08ae002c3f1802104ea030c3668291060601244a184691fb618ec323864926ae032c13f867d1dce3a247d780190431002e077802102aa09d406186cd00f20a440bd80490162250c234800b002e013416d807501c20b04a87806100ba0a2c4cc933c85b70084058827501861b34148807902f601241118453267a143c2b980ec8447247c322868e83ef1704247845d0b36275c0aa827500f205ec02480b1044617940fb85ff0ea63f6c2a4855900fe11320fbc1f70c1d088e48f86770fb61a2c9e4840d07b905ee2e081390616141c08f801508ad050620084148033023c00c407d8812143c02d402182aa01241068275046602c42e080c300f2189c14882db044a09ec079812b00fa0fac1fc83f50906110421e80e10e4e0e6c01083e502de01744f4889880fb012410682750186189c14882db04f601e411980b112861704247936f13ae166c35884df028201f40bd40e984ea175c09e8b4880fb01dc03e84370892009c07580e905f2517c927835e82f7250c0709597073605ec07d85710899050616d85c1091e1ac42cd936f0092083413a80c3052209ec1128079046602c44a1807f044619d4065950f1252104c0fa844d028215244bf85b885b7012410682750186189c03c82330162170423480ef002a164c24789d70a5a166c36a95df001219ac1db420d8d961cea091c20d0025016e02386cb04ea18c44a1805b08124cf4a34819f0466032c03c804901c2088c1fe405b802a03bc023812b0d9609d42418631016217041fa8525018e14a416d820d004e0b8c09186910b96268403c805b0d820382171c417017e12ea16dc529008e02c42e080c7002a04ac233920317420c5216cc1b5090618c4083c12b008e06fc0cf953b020d06fe27b82c90ade1b2c0dac01500a9067e0a885c105b6067c283848f09224dbc4eb812b0b3611742d8971101021044321844b057210042b8803f00fe01dc9e9802701d647f418a419f87f20fd40cf851501f60c1a0cfc2f50d420fdc1fa83f92a7605440cf82e3036a0b6418786ff0df606fc066872a861f0bd41fa953b07f20b8c0da83f706c2067c16d85c10f861fa43ce97b92ec50bbe009814b072e12d2171c94305c5067e4a1819f05c7169408f848d05dd067e21f82f50802002421e83f7002a120c1fa83f905b654ec0a885c106c206d4187802504420b8c0df80e706f611c40cf87d30cd10c3ea9d80150d4203bc07083e511324dec9ba831485eb05442e084930a42134c2cd82f485df0b6ca9d815107f2170417786d70b4a134c03b801509f200940df89e108e2190c3e9872a85df0544177852105eb05ac2d842efaa760fdc1fa83f9036a0b6400a83f50b820b8c28f845685c7054401280d9037e05743f686fe85b705440588609004a06fa16cd2410c861fb40b6875c859b0db4004429b88b6004a148c5c10d8a29ca144c2c51dc909e6093885884e71cf413a42578ce209d2024c73d009108f625b84d107fd088e03f80e084370b8c9a3855f0f460ba2108c2170a524e32101c2d91f35073688f91250e0e448a0d9cd7916ba2f020cad0e91be23e2c0d98fea811b023419540a7832a13f40a88015014d065606f801507c2015407786310d4e00f4201800d008e16fc4aa821a82bb3e6c73f8edb223e1f2c7024159802a01544aa86310405053e00a84030d920152083c8950811038e1ab83591129029e06f80550c62184204dc77b0eca00c202fc383041a056c1d680a680af47d4139404996a209d200ec1630e2a02aa00ac6390092007401e91ed002a08ac02f8685087209d4a71805700f335a469887111af1017e0aa8015045600749e58169009218e44be93b1018e00f42b891ed04ae017cb07937f27ee1a8c04d80e3082601e4526829f034a250c009851905ad038e36b88588137538c13a809b0dae47a42e884cf16a1026e2b8841300f203540a7405f802a00749d88639009200f42b8897d23da095c0b4809b00be470c17a815909fa1baa04dc55300fe143202fc12b003a0054361822b02d2012431c897d2762031c01e857123da) (q (ReplayFast.packedGroup 6 0x21683b8ddf084a421a03ec22d057d01ae00580a701b600040a886df0945019e00580a71286036c00084e309ee054427a84c300d6019c042800b02a213dc271800101b6037c053806700fa0dec464808b0d624d148bb408586f61ad47e68407002602142f8856926a2004a042c38106fe02145b440238dfe008a03ec37b1286022403e84070026181c052c39707020ec2044c06b06f6002c053894301be036c00084f502ee07f404482251192117c18f86b081130dec2038317063a0792042c5690c1901f6035837b0016029c27184f7044a034446480450d6245dc04091fc80d7002c053894301be036c00084e309ee054402a80ef0d8a1b34035807d1146019c04282ef0945021600580df01621ddc1bd938e80cf1bfc033407d81624d14033837b126501ae1bd80b103f24d14499806784ea008e004866b205900064a185c10016029c27b827509ea138c234807d02d218b403580db01aa008c045849501a24f6c26e859b0b2a117c358804513c61b5404481a3083e0024000836f00cd00062d480010e16240480640018116250c3418001057602143d0809d09be13aa04ec15b0429022603e80230016029c8ed80d0810b423c76182611fa5019e1dd813d0709008e00580d501b601f44a185c109ee3f340738085027202248ed85c10272278c02280e70d8a1204316816903a615442778321094e24a448d80230fba191c03382788113278c0228fcd02d2029c8ed81d3011201140b480eb237a5e4401387d3292d022600982b105ad021600584f700fa3f34316894302a204ac04287090da217fc2d2811f235e0a6a042c11b023e07a400482a3018901f600580df001603bc02a86a704f6138c4d08943014e13d40a8846901b60354004807d0346029404e81dd010a02b40ee80550c4e02c43bb83030112051a056c00b09ee09d4271866a813b002c05384e301de01544d081a3014a13dc0048627016205440fa86491fb624c404e40a59f7a081c3129136813b19ac13a40898cee068c0fa87ad0f520c74a4b933d28da10342af8cf119d635e466d80ad1a3101f600580db0012035427180ef00aa2684313815108d215e4399863b0eea19f404e80891b36377c130807c813b3f54756824f00f902260448ec5049201f2044c46904c202b403e8e58810b339c6778cd9015a345203ec943001613dc27a814b01d20f42035c0df0015018e3ef9066805b0af415f8245067e0a9a010c353197900669bc8012801b083c009400b80160b2413a85c1001a0064010933b02aa00b413f80b4805b0084248801900160b24315816b044e1b42010c019001a002c164827504c611a435a86cd0042195cc37802d02aa009406c975d0522089c11086d10c06192446b8303025a3a3c7798e171f7a40ec806800303523cc2016c00b044e002c01086cd0d6a006400682c904ea098c4a186d10c8e4d5c0aa805b0011008635a801900160b2413a826312860084031848308ba125c0aa822700b6018c24180210016168c36682210b420d6c1158227071e009422f8461003200341a481a5005a1a340d280eb06b60bcc0cc806b0c1e25fc29e854b1be221bc47d406b8caa512c333402d8b8202943f18199005a1f4c961406380421b3435a8019001a002c164827504c6250c2e08469091e0554012975d0522089c00a822101ce01f403580470256102429281f11296018c0d981f10b82123c292850f1132034c348808880c7018c13a407d8d6a11a44ad806384fe016c114818f036e075c0e3405b80260dac02d84ff074a280c1dd405b8b5e5714235402181b2002a00cc00b00320fdc248862701b20ae200cc0190b82124c24883f500160e3c0b5933d044e067400c8491002a002c11384d30a42170424983f501b20e3c010834907f2117c2ca859b001a0b2413a805b01ca10bc21e82230f2d016e00c8491002a002c11381550b82124c1fa838f01e6008401283eb001a08cc164805b0a7a5af40b78e8f228a3bcc7de896b22a5016e00c8491002a002c11384d30a42170424983f501b20e3c010834907f2117c230800d1286018c07d933d05320c0c0ca835f090a1e1c011402189221ac400a807280330554006800b0592250c2e084690032123c4eb859b0b2a117c06c822704560ae425e80210c0a17540b687f9222a080c7fb825b1c09008600582c90b82055400c848f0b36168c2ca822701b20ae425e82210456009422f89d70a0e00344a18469065a0d2411b81a50a5a0c841af803105ba050405293d3090a43ac86b8df1004225e421d81a9058a3fa2010cf5d1f02082c74c40198b82002c164800d04660fe41fa8019023e009406c813907d611a41488227002a088407980210f8e1f240b78e8f228a3bcc70b8fbd009e126c3b081a9229a53cc8064021a8aa069200cc2cd0025003600582c9033e002c0068019004a048200cc00b05921704006933b08ba123c31886a1044e1c241719547044200540aa953b08d20f1401885130f86480c06c811f0026009413a84a50012016c26b836b0b65003600582c90b821824040971102aa00343218a6b0d56183a006c00b01b2003400582c904ea11a400c8e0d227e3a2432d8661002a000c0428fae8033003400582c904ea133426b8291044e005437e8be70c9e1292006c00b059209d4248822b044211c401280d9044e0ccc35480f1094a) (ReplayFast.packedGroup 6 0xb04074854b219d01f62c084e70a5e01f429e81cf223e04fc6dd947d1b2904fe2128ed728fa3fd203ec07d0a5e0f1c6f88391084a4322016c0151286139c374835f071204fc06695df005a17d40bb87690a7a152c49f402d8082577c273808323fa01fc0e8802c827f05f4143411b87120d7c8674063ab5e1a4c392402d805a24fc1e38062821b139c24b8317089e0f1c6f883990846055a052c15512862a3c000894330e6043405e8943175e046c27685cd0042020427381f115a62d043a28ae70f0e04fc59a850f0b7e15cc09c80ed014a1f8c09195d0827f00043de836f16461d8c2b283db027e53c4553413f80fe0c7a08dc10d15a62cb411a8b408227003408d808a821b1ba459f8001017a5fdcbb58c2e821309941da40d78002095429f40bd82aa06ea052c50f0b9a02f41ae405b88020432010c1551286035c54780d712860554010823b00b6229496088610211016e4a184e72dba515c2b4807f014a0dcc5498a7b06d61ba4132805b04a1042606b84e7128621c4478823306da16bc3df87d70faa1ad4045820106760dcc15483cc81af139c4a181550042036c11d87bf019a044c1cb80d7027e219413e40d780021efc058810930e606ec06b886510c649c429c941316820b5c32c427d86da035a12ac2fb068d035e1cb8113068208040778255059e035a11dca7f15a616bcb4f941115b21ba456b4021928608ec0108a7e84670c6ca3b82328043055411d8ad30002139c11d828f2d3e2b3c0108ad7050e0524281423b800208ec4a1815530e608ec3df836d09ce0554147894306360a1c0a4808b04022a3c089834110ca49c4a0980af0cb213b4070423b8f7e0db4273828f128609f418d823b050e15a40a49457179e21f404588a504022184154833a850f106c18b423b8476250c1b9423b9286139c2d7828f282208ec3748474847708ec143428f814e0054180428780020be211dc31b0dd2016c15e82a7047611b42a7427d800216bc1b681551286139c19e969f28220cd44748b4707d22cc427680ff0602038400a80af04fa0a3c143433da8ee2a4a19ad69f08f10cce8058ffb08ee3922180c30101c10cbe3af8478847b000411e42f98dd22ca2052c0a505f10cb684980ab0f9e423204ec705083d004e04e801285371c14384405d8e0a017213ac32d053505660ac8012829f053c13a405f80be004a082c10500250b86170801286470cb436f43218e0a559218fc32f04e90c6e13a832d0b3d0c6635f80128143028413a43178b1a09d20d2c1a500250c5638286128627186c009415b82b6004a084c32d02110c3e382861083b31c140ec430b879609d20a4c14904e90c1e190801286070c64009415382a609d216ac2d504e9057e382815e810f021c00942f9865a181a17ac32d0c090bce38283d485df132c13a42e58a4609d216dc2750d2a004a16cc4f300250b5e25c82748207040c00942c98bf609d2160c3bd04e90afe25380128563127400942a38e0a278214cca2900250a564958274852724e400940918122004a148c299002504a60948012851b0e9c009428b863e004a11fc0130e0a08fa13fc371002509ee3828a2284f31c1425e42618e0a4cb212dc7050951094e38286d4849f1c1466542498e0a5bfa122c3d3002508deb9a801284670cb434442318e0a30ca116d6490025025e382809684531c14afc42238e0a0f1210cc32d0ba90856196951c841f1c148f4420d92fe004a105c91904e9080e1c9801283ef1c14bfa41f58e0a110a0f2c8ef002507761ba801283af0cb4bc941bfacb609d20dbc955002506ce009885b04e906a63829632833f1c14a39419d8686004a0ccc70527ed065619686b0831f1c14b07417b8e0a589a0b7c335002505b6a6f8274824f049c009416b8636004a0b4c3130025059e9b1801282a3496c009414b8e0a49720a3c455002505063829192827b1c149a2412d865a1c02090c7c90025047e3e3801282371b0c13a41078e4209d207fc6f304e903a6343827481cf1bc413a40e58ce609d2069c66f04e9034638286fc81971c1437d40c58d9209d205ac72d04e902b611880128103047c0094079869e004a035c2950025019e149801280b70cb41dc4023ac42058a010c36b0761006e6c88ebb084a3afa005c4251b190006005802300ce035406d800102ba002c06f802300aa1b1402d86cd128602c406d8001003607e40ff82e50bba0c0c28c401b8016037c01180db0002008400d85c91145008600580a701b600040a88021002611ac1b584a28043002c06f802300aa03bc035805b0902029c4a185c101b6000427b827509ea138c0a883ad06aa272481680210bd203a4697406b9286002c27b827509c6054427a807880b7002c06f802301de250c06d800109ee09d4271815109ea4d140fc88a300d6016c03cc0790a31016e00580df0002008c06d84e301de13dc9a288a303f2015435a80a71286035413a84f502a21bfc251806b075a052c25a805b0cfe09a42e1406b8016000406d8067004603540ae40238016037c011808b014e23240a884f70002036c06a80d108be011413a84e300d6020437e934523fa18ec34f867f01e2068c04489b3116e38a444b8cfe8113421c83b8e5907e6377a035c00b01be008c00087248047002c035895b0046059c27740238016029c06d800109ee09d4271802302a1)))) (q (q (ReplayFast.packedGroup 6 0xa3401f80f7024608940ad87dd012a0a5449b405b872a0b6a02bc001005a250c00b80c50d6a036c27380b100260294010832b010603bc09180310b7e026c0db815900ee1f8a018c3730762130423a83a30ec61f42016c01709ce004c016846b2c2e14f4525402d802e02944a18013005a031406d84e7004201d403d807f006203141af8081016204a402b8225057e05ac0db405781ca090c13940318002174c2b49457114e19b401e835f0162079c0778123004e0a44174803101d60e3c851816d008620ac1e4403180020df412280f30fc605b442f83c8805b1ba41748001014a250c00985d30dd215dc00b802d00fe1344062807b007a068c2f680cd01b6004c27390d1209a39a4765805719fd00b606680db00260294273956703360ca486f802d028a43947f590570bd63b32016c4c709a21b3c28540178002016c01684e700aa00540a180db002602942e9894300620d9400b82e3071e5c143f085670aed00c602d802109ce022c091814300aa036c08980b100ea02840e886e7004e03fc073803105220a5c1af405b805a004c052804300b622a4b04405b814a004c02180db00d2139c440850b2bce10ac36d86570b15010e000849e805b0084273808b0246050c02a80cd01b6044c0588013014a01dc03f8127004e010c0168943066201e4000805b030a15f4202857f016e3aa202dc5ad0bb62294444806300b501e60008515020605fc8fe81330b1e17d4082870280c7176c45280c906e6142cc1f83b080b70e841d98501016e1a5c8b2404380fe139c02a801501b6004c05285d300b600044a1832b0aee1214178402d8002004c05285d3128600b42bb857d080a15fc37482350b0500b6263850a802700040108943014a174c27380b1022600b4031804300fa0384023807900aa022c20e809f021a18b448d8013090a0572009c62d098a074c009409f89ce01e402a806300860cac0f4821e80f3139c0108943005a018c021807d01c2011c03c809f065607a41b78496813f01e411284e70042250c0168063008601f4070804701620204086813f02a2121418380e5041501e606284e70042250c0168063008601f40708047022602c405285d301de048c04f810d066e08e4ade80b9041a085c105807901ca095c11e82f681730004040876d292606749eb85bf271a0d4405f87e2813f0cac04f86d906de02e204fc32b060607e41648146808f0004058801500aa03bc0628123008e0cac04f813328ce05643f186d930c1027e000801500aa03141b18313020e0c0a023c0150102034c0239599013d034e00080c52e56056c108407d819a010c031802d09ce01f404a80412bbe47fc0e8836f0261025627380b1004202040778123012a0cac03a807b004e040c16c80c781ee042a04ac081012a00fc28d809f86c60e3c1268f72812b048c06287dd02b6085c9c685d90eda03dc49b407d80c6139c02a95df043d010e03184e70042044c374807d0086015400a808906de02540a195df23fa163c2fa870300b60d9499e838f05c5025605c82868087000403e8063005a250c27380c50086038404a836f013e053c205831f2b2d027e0a48286812b000427380e106ce03143c380b1004216fc2b98299011206dc146820b0d8203e4069872b2a2200f404d801280870004062807d09ce02c401080950086340401e897d02f2031c03b8123004d025606286b50dd2018c0168943014a0254182808301360dbc4cb809f16762e741e6409b8042139c07781230f0e1e54058850f0b7e15cc14c8f9312e2082c3f187a9059203b46758d0b1ade118c68c4095818a1ad403e802d09ce008408980b101360a6404a80d30415026e03e84e7014a0dbc4cb8aa502122b4204ac787016216fc2b98f9323d60a3404d80f70246004c0cb802680fb0004016878700421ba4052806301d20c7403e80c501c601ec03f803d00fe15a435a836f012a25c4a2b87552dd9038e273810d002a07fa04ac36f0d6a265c03f8569012a2cea03ec4e70162015404580a1098a0054091801303a20432031c02d09ce008408984ed01b6018c374807d01c60ea407487030e49038e03186e90b02029426194d5116221cc276894306de027c1e68311155a29ec55197891531027eabb8a7f071a2a52044c573055901f606d8581014e01f2031c0db0b02029c031807d86de0522031c4e7004200b427680db01aa16040a880a7022602c402a808b0246018c106807d013e068c0bb817505c2183c31d80e50cfe04540788cd10111027e00084850656574c48790ec80fb000404f850f0b7e4ff4a4f94970fc61f742a285470a92038c1168a4d06560bf2031c001013e02049ef876d0c6e051c381889500c61c940f48336805b055c2738021014a250c089802d05d217b42c084c329aa036c03e80150236077c1bd828b0c5a19920abc00100fa005401685ed05d2250c05285d302ae057617888e882af01f400a802d0bda0ba427380c5044a04fc086804123fa01fc1b781b0827f041c185407d805a17b417484e70042044c058894300aa03bc08d80c50246173c08f82db0eee01e40df8217271a0b54ad5852701da1f8a016c4e712861e54374838906be00b403e813f02ae09cc0dc864f2be1055e03e84e701c21e5413993bd037101f606d80d505de0572016c9430dd20d7c1c48015005a036c06a807d027f) (q (ReplayFast.packedGroup 6 0xa8440e812e812f088411281970c320894110804d0cae025c047812f034601c40d581c106120cac29e840101520b141558fd305be4112054c25d04d607b405484350865025e110804d012e062410981ec812f0134110809701b63af204bc22104260b1483f404d8122025c02682210d4e06a483b413d8352113a026c091012e022402681b520e9013604b821d02fa02240268e811f42186409e80cf2a963b747fc808f035604ba09ec0890986195c0b58e06809b089c04b821d02fa022409e8e3d01b2362c3b0804d00a2551c723413d844e025c10e817d027a02240198195011e06c430c8615025e01c40d581c1058a0aac0d9954b086210fc6878fe72012086c7ee41b3838212cc6f790211bc906c60ca808f044e025c10e817d0112195c0d88f032b92205440580d91b5e109cb6b814d07d906c610e8089032a089c0718fb901b2025c10e817d011200cc32b8daf084e293c40a880b2dae072c7c283ed20420abc7ba4195843a02240ca80251d3d0656044803305860b140128e9301c63bba0bec07f0112130c898817d00660b0c1628f4101c645420b5c4270571025e32b83eb0986108415c80d9012e022404886170842141472a40978842185c048807f0442141472b82250d4e088432b83eb0986108415c8091015a042c0b5809702a257c47ea8e591eda06ac239897882d7042c21084c3042a05ac0ca84f0835318c4056410587e204ba04ec631020a03b41024013813a004a0cfc29b0025017602e8012833b0734009401d803a004a061c0c30025000600980010641066e39880128333000420141978026000418a419380260004187419180020764009418f83c6004a0c2c30d0025057e009800102bd05fe4ef801282fb240c009417b9366004a0bbc00111d105d6179801282df1e6c009416d9362004a0b5c2a30025057644e801282b70f5c0094159847e004a0abc00104f6004a0a9c2790025053e1308012829b096c009414b84a6004a0a4c24f0025051e3f28012828b5b5400941438026000412441418462004a09fd6590025025e04b8012827b54540094131a79e004a094c013000208a2093c2230025048669580128237004c000820e822b10a40094113800207dc009410d83ea004a085c013000206a2084d5db0025041e0098001033d04160cc8012820700040c7801281ff004c000817a81ef00049fe40f38992004a078d341002503b600980012a4903a6a03801281cf4a1400940e58296004a071c0010f71035e0a0801281a704f400940d18dba004a065c70f0025031e32f8012818b1b8400940bf8e0e004a05cc715002502de3858012816b1aec00940b18d7a004a057c6b7002502b60009221002502960008b2281430004590409f8002158204dc0010a85025638b801281231c6400940898e26004a03fc70d002501f626a801280f7034400940798e36004a03bc71d002501d690f801280e31984009406b8cb6004a034c4d70025019e0008be280c70004594406180022a2202fc6e30025016e133801280af09a4009404b8e3e004a023c001159d00f600084048063032c009402d8a9a33646b183871ad90086a2681a4802f035c1d240138026250c1b9802d09ce1ba400980170062038405780211f0e11d2010c021002615d2018c001014a00b43748021002613b42c080310ac214042c495e70dca0eca018c581014a130ca6a88a5019213b401686e900260ddc29a983f068900b60108013014a250c19a83a12c060eaa013c39d2f2d00860008017002602942e9802109ce250c0168015004e00c401e8577090a011c2c0831705e2089409f4047802a20ac26085bf036e476c333403d802a004c0528287011200ee021882b098100c6000801500260294195828701121304415849e804f00040168015004202044a1801709ce044c0588013014a174c0bb802703d20c7418b85772c12229495180310076048403580ac807700042e985770c1e06cc172803b2bce179cb4f85de80771424b4f853a8063174c1bd8395077e00c435a832f0fa100c62e983bf0e4a1b6c9d74027805a05d40bb802109ce02c4013878f00bd009e016817502ee00840408943002e139c058803d0116009c0188292804f05d40bb802109ce022c0ad8123012202c400980a5041a1e2c3aa8cbb004e00ec07980f711b2130201ec17502ee0894183820b00630b8407281fc805b005c2738013006256f423581ff01d200b2018c02109ce044c02a80c5002e02c40098031065611ac038820d0eea554c195865305be05bc175899902a60df2018c4e700aa031400b80b100420c74016830303f2064c0a3402d8002008405285d309ce015401680ef024602c40098017128615dc0188027016a039407080470416012c10680f90ed900c6c308191016a041c36c84d11c1a42048a2814d1ffd00b6040810300ce031a00bc017005a00c401e831d03ce025201ec001002e0314018807b00fe00f4273802d1286033406d8013014a174c02b80950aee07ac0e8806109a244fc77385eb1ffd015e00b80c5006201ec05280750042139c016805b0102250c058801300ae0dec031825f0415018e35a8307041a0a6403582250eaa0df407988d90fa2139202bc0c504be051c13f82908063008400b80c5005a016c4a186b500260294018802109ce005c062802d00b6015c05885bf036e) (ReplayFast.packedGroup 6 0x4f7c03a402f805a18a400e93df00ea07a40cb402d805a089c00e876d0b7e58a49ef802d007a065c01885cf005d00f600e80ff0e4900be00e863703c256ac9eb962905d206448d380f4805b0cac00ec7a90f56011400e83250059007601e801d005e18bc08180ed044202b435186a50a36539444a8081023246bc13a402f80121ea400e803d008a01243d187ab009a0bfc0298073005e035c31a8199014e1a02029c2ff03e218dc0b2987904b20db407e404d807a0d8c00e804903e2013431b9879244e17fc10e80fd128609d2026c7a9009900be28d87a90f56089c017404d82fe0b0c7da8fbd017e3eea024c7a9214616fc1b18139023a020408c801500e604b417a82190339011606c801c807b00743d487ab01c6011401e85150a1e60dc0164045ab0e35bc6b28553070e336a01ec01d044e007406c87ab0f46007401e87a9008a18bc071802f82aa037c1768567005e0ae4252806900cd01163d587a3003a00f407187a9008a03b402482ed00e60364252804d06da048c02980e501ea14f2029c1f105fe193407c855f0fba14f2027c56d08a2104403d404d894609ba024c2270039011600e82270f52011405681850f561e8c00e803d05da03642528180808b17f43d587a3003a00f43d48045044e03642528181001101160ea8064803b1ea400e862f01da012405380410c5e02b408194e52b560f9c2df812b023501060b68d30803b015400a87a91d7201043d5872521320bfcc3c83e7009a007402280850172599479f40458f521c943d58044809b1ea4846914b0122450c05387a91d72010439287ab21320f9c34f82ff008b1144207807a8083399475c87a90f461eac0719705111a0104227802f0572024404a86008083055404580450e4a010425684b1035a114433f97b9010a1a7c28b88b702f6023c13840418d5a000439a807a807b0594b8240358c5e02b200dc08b00aa00545058567003605ec74291350c5a02dc89b869b022e004c7718a1f093213a40478a4f009e067c40881d310360a0c199401b803602c4746401b80aa005447f8567141600dc23b801b01aa036c7788a1f149e013c40a8801101600d48a5869f039201ba01acd750c5a00d40a9900a806b06bc02985b7033e454a00dc47700aa00542b385031416022c06d8a1f006a07a487483c7003500d602a80150ace036c50f84771416022c8a587250d3e13a4069900b01aa20e41238ef0803718b40f481d321d217e480582bb1b8a45548a9874b0915004600580e11d12420400d801101de00143538113227d00467068015044a40d4049822f102a204440091cf0022399c7ff9145280200be35482b8803742046b38d691d12002c07091430116015406180b90132005489f81752256159c316814b091603d41f1861d0136000c01e8fff0e82027c05791c5030e17ca005c0db0036036400580551d720b9a00dc0db02e23a2400d82210456033c81a8faf1dce024c01a80a31022473c1629247228e451431780ec8037006c06d8171001600bc89f8627008208947d782c5228e1ea419540418eb603ba017c00501de18cc041401b81b6089c00581e703e603bc002913e80174204744800b00aa030c8a18015017244ac89f84db0c5a0172005c00b019a3b9a005d0df02e2002c15b8fae80173a248408015044a0104895903519fe09048e2885304da068c0bc4005809a0014065801b0c3206f4017813700da025c7448e8f014e3a140b9882f106247c44278d0d00b2392473f80d3029e193c1ca84e92be2002a04bc01b0c3200140de802f026e032c0268281038e029c15a8173105e47c468682d301a613a421280db038901b600d8619000a06f40178137012e01b40c14097844a08840cb406d80360adc00d8619000a06f40178137009a025c74380a700d9025e162801a80db006c30c8005037a00bc09b82c3055638bc7378e611d0603ac0b981d7106239f442780598786092c136402f80b2036c02c80a70036089411080d5005e065c036842505660b14770406d80b2088406a8225032e006c04b818a805f0014065801b037a016405380d500da089411084e901a600bc0c58197012f0b146cc402f8c32516c0178835101a041403780511c3901b632b8d971dbe3ba4710881d0c290166353865700b201b400d8221044a013432b8097092e065c70682c5102d025e35381a880b3006c1128221009a033414e81970511006e353801b035200140658225009a02a47d58e391f3a01647a98125012e3a72092c0cd003501661128221032e0164aa381db08de3e02054c0db0037089400d80a9014e36cc2128fa48153006c11286a7009a383421281a91f39006e3538657003601b60d482b8803700141128221014e13a406a801b01a636d40368d8f1b56360c6d18097806e3fb4911406d8cae362475188f9100e20248f88813244614da00dc0cb1f4636c47508e3f006e07241424005844a08847b6800504420134729801b01b6361200dc221000a013472980a71ca210940e18cd5009e035470f40058d4e088432b8097027a025c30c82250442195c053806d000a186432b8615025e228ca8082c305560b146cf8dcf1bba03ac16f922e800b088404b80a7011e006c00280d51d75006e11081c30151001604780050cae088404b80a7024a035400d412584423354054c0d51b2101b603681a7024a))) (q (ReplayFast.packedGroup 5 0x44007800102a214c4621816f114e221445292a300fa16d40588121255e35349ad94330fa21614088877d0e86034423d847d07c600dc31080a3102a204445a881b000e02ea008c00102de22c4439805707164b92007d69f0003000c0008011001e004c00a85b500fa5624453928b114a4a8c2b588a9114203a40848345046e056400c808702a20ebc10186f702923ffc16883b2802b1d7c008401380fa00442b580b126a1003e00083850b6a01f400780118002250c5b540018002250c54940019286004c03e85b52b1222a4450856b0012000436d91fb06f20db4b7d83ee800301f400480b10b6a562445588d300220db4000401180b6031c0254001895601f400580810b6a562445588d30162089c008801b002a04540ad8001073e03142e6850f0b7e050c1bc854902cd00564538885114a2224274850908b2017c079847d0c7a385a009c5b500fa003eac488a725160422002c10304420c62001c01d0026003c00a8005044e007400780030026007c08580df004a023429e832b0012151c2b9840100e201ac1b68151024e081c25f807f24e60502002c01300060074002801f80664e248aa4005801e004c00e80ef000a00568a78163058a3ed2009c003001e007401480130046421c319822501da020c7459037229a384c0499877045d004e00e800f000600a40098633044a057c07680830d32010400a80ab212634bc00f82c71e3900560658e8f04ee40ec70b8093045e20448e783230411004e0148015065a0244173801301b61a72009c327002a44d401b80290026068c0f381cf095e402c00d816080270c9c0458725029a004c060900b095e0144037801b007100a600a822b043a008c89a83272072292406f82e6802711140464003801e007435a80b50162008c04480b905ce0cb40538003043a0c9c00980290126542421280dd095d00a60c687cf2079004e89c87cf0549000e00e86b5001e008c04482e7014e02e419680b1064e037400184af102a20cc43d945b29ba3e92007c01d001e1ad40588029065a025405b82e700aa029c31681e913c6577c07b808b021a02841e08013033e15b2014c00f01621ad400e81ef005618b44f191ed23fa087407b8029064e02842e391bb1022473c1668f948057003c00e86b5064e07bc19c80b101b2000c19584af001220543d6802b0f9e20cc6be8fbf12ea0bb44f2401f825604cc08d400f803a007c8aa81350216040c08986270d4e1a8c007401f803a00bc08581030226189c35386a30012003e0f8836d01fa0ac416e915b053e007c00781e923f900be01982c5058e3eec4f18f42805b13a4102401d805a18a400e802f03de) (q (ReplayFast.packedGroup 4 0x18c44b8810b267a0684165846b0006586a006c00f0206004c005811f001a0c6200ac11f006a04a400683950041004e04081390b7e00ec007801302260004200800b0f0600d400a4013800e0004200800f0016047c2e786b500fa02042fb86a1001a1a940d28895002600b40b788ab11a6005c131819b00ed005e3c1819330f2005600187b48027001c32b800f0d421a9435a807d005a05bc45588d3033601e2005c00b08e90046200804e801f001c00d80df01e1002e005894302aa001c1d881bb06e6582495280e68017002c000c00702aa0002005c00b02aa001c0dd81210a15002e0aa8007037601f40058007080213a42b6809d01e1001e4a18061027605540038081008607c4001800f02ee02940ab85af00d20dbc2e68401081e011c02b838b027e05140ae83cf00c6161c2b1886d023e1e0c050928b0b7e111c44a87d5036e11943aa80ab01f21ec411387dd02024c5c8fe400f82aa010c1b780a52efe22c4439804700ae5bc2003c00712860182003c043031e055405240018c1600044a1801680030004098800f08f1000600097f7000e00441a58151069a00040b788a5028e07ea008c0070b2e1644000807d0b6a02c40fd839d02de229445380c9110a4d2401385850222043c059847b08fa00dcc2c40078006001c2f684fa800f) (ReplayFast.packedGroup 2 0x120dbc16680bd000e0204000800f0016047c3c18013002a000c1ca859902d21bbc08381dd04fe001407582250c4e18c44b8933d01f600fc0069547114612844158010801b07940ff4003801e002c00087830026005408f800d02be044c05680050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36821 : (runProg 6 (evenMask 217) (s36821,get4 s36821 0) p36821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6711 := (m.poolC false [57, 63] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h26 h62 h64 h70 h76 h78 h80 h87 h90 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have good : Claims4 f s36821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,Z7557,(R u1 Z3 1)⟩,⟨Z1042,(R (R (R Z4750 u8 8) u12 12) u76 76),Z1042,Z1042⟩,⟨Z1775,(R Z5499 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2513 113),Z6857,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3654,(R (R Z7677 u64 64) u128 128),(R Z188 u76 76)⟩,⟨Z1245,(R (R Z4925 u12 12) u76 76),Z1245,Z1245⟩,⟨Z1972,Z5757,Z1972,Z1972⟩,⟨Z2669,(R Z7018 u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u107 Z551 107),(R Z3918 u87 87),Z7782,(R u107 Z551 107)⟩,⟨Z1411,(R (R Z5012 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2097,Z6310,Z2097,Z2097⟩,⟨(R Z2838 u87 87),Z7195,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4392 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1575,Z5265,Z1575,Z1575⟩,⟨(R u45 Z2301 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),Z7447,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,Z7598,(R u65 Z30 65)⟩,⟨Z1125,(R Z4791 u8 8),Z1125,Z1125⟩,⟨Z1849,(R Z5547 u87 87),Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R Z6898 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3739,Z7701,(R Z244 u70 70)⟩,⟨(R Z1305 u90 90),(R (R Z4943 u12 12) u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2020,Z5782,Z2020,Z2020⟩,⟨(R u113 Z2708 113),Z7079,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4056 u12 12) u76 76),Z7812,(R u109 Z657 109)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5030 u12 12) u76 76),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2193,(R (R Z6448 u64 64) u128 128),Z2193,Z2193⟩,⟨Z2867,Z7239,Z2867,Z2867⟩⟩,⟨⟨(R Z988 u87 87),Z4556,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1591,Z5291,Z1591,Z1591⟩,⟨(R u109 Z2325 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,Z7470,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,Z7637,(R u65 Z64 65)⟩,⟨Z1151,(R Z4844 u8 8),Z1151,Z1151⟩,⟨Z1879,(R Z5580 u87 87),Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R (R (R Z6945 u64 64) u70 70) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z335,Z3799,Z7737,Z335⟩,⟨(R u26 Z1323 26),(R (R (R Z4962 u12 12) u22 22) u76 76),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2048,Z5843,Z2048,Z2048⟩,⟨(R Z2757 u22 22),Z7114,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4102 u12 12) u76 76),Z7837,(R Z748 u16 16)⟩,⟨Z1490,(R (R Z5050 u12 12) u76 76),Z1490,Z1490⟩,⟨(R u43 Z2225 43),Z6540,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2893,Z7287,Z2893,Z2893⟩⟩,⟨⟨Z1004,Z4620,Z1004,Z1004⟩,⟨Z1626,(R Z5336 u87 87),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6803,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 Z3121 45),Z7490,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7657,(R u65 Z127 65)⟩,⟨Z1167,(R Z4875 u8 8),Z1167,Z1167⟩,⟨(R u109 Z1925 109),Z5709,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2647,(R Z6990 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R Z402 u70 70),Z3860,Z7759,(R Z402 u70 70)⟩,⟨Z1389,(R (R Z4994 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2078,(R Z6072 u70 70),Z2078,Z2078⟩,⟨Z2796,Z7156,Z2796,Z2796⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4232,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1516,(R Z5223 u87 87),Z1516,Z1516⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,⟨(R u26 Z2962 26),(R (R Z7422 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z1026,Z4720,Z1026,Z1026⟩,⟨Z1678,Z5386,Z1678,Z1678⟩,⟨(R u80 Z2476 80),Z6829,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3234 u64 64),Z7522,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z7562,(R u1 Z18 1)⟩,⟨(R Z1067 u22 22),(R Z4773 u8 8),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1781,(R Z5531 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2517 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3680,Z7682,(R Z192 u76 76)⟩,⟨(R Z1251 u87 87),(R (R Z4929 u12 12) u76 76),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z1983,Z5765,Z1983,Z1983⟩,⟨Z2673,(R (R (R Z7026 u64 64) u70 70) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z3992 u8 8) u22 22),(R (R Z7790 u64 64) u128 128),(R u107 Z558 107)⟩,⟨(R u26 Z1415 26),(R (R Z5016 u12 12) u76 76),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2101,(R (R Z6346 u64 64) u128 128),Z2101,Z2101⟩,⟨Z2843,Z7203,Z2843,Z2843⟩⟩,⟨⟨Z957,(R Z4420 u87 87),Z957,Z957⟩,⟨Z1579,Z5270,Z1579,Z1579⟩,⟨(R u45 Z2312 45),(R Z6724 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),Z7451,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R (R Z7604 u64 64) u128 128),Z35⟩,⟨Z1132,(R (R Z4805 u8 8) u22 22),Z1132,Z1132⟩,⟨Z1858,(R Z5554 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z6910 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3760,(R (R Z7711 u64 64) u128 128),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u26 Z1311 26),(R (R Z4948 u12 12) u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2025,Z5789,Z2025,Z2025⟩,⟨(R u113 Z2718 113),Z7089,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4074 u12 12) u76 76),Z7821,(R u109 Z664 109)⟩,⟨(R Z1464 u76 76),(R (R Z5035 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2201,Z6464,Z2201,Z2201⟩,⟨Z2873,Z7248,Z2873,Z2873⟩⟩,⟨⟨Z992,Z4572,Z992,Z992⟩,⟨Z1605,Z5300,Z1605,Z1605⟩,⟨Z2329,Z6784,Z2329,Z2329⟩,⟨Z3093,Z7475,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7643,(R u65 Z71 65)⟩,⟨Z1155,(R Z4856 u8 8),Z1155,Z1155⟩,⟨Z1883,Z5660,Z1883,Z1883⟩,⟨(R u113 Z2605 113),(R (R (R Z6958 u64 64) u70 70) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3816,Z7741,(R Z351 u87 87)⟩,⟨(R u26 Z1327 26),(R (R (R Z4968 u12 12) u76 76) u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2052,Z5859,Z2052,Z2052⟩,⟨Z2773,Z7129,Z2773,Z2773⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4110 u12 12) u76 76),Z7843,(R u80 Z756 80)⟩,⟨Z1498,(R Z5194 u87 87),Z1498,Z1498⟩,⟨(R u107 Z2229 107),(R (R Z6568 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),Z7398,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1008,Z4636,Z1008,Z1008⟩,⟨(R Z1646 u16 16),Z5362,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6812,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3150 109),Z7502,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7662,Z141⟩,⟨Z1210,(R Z4880 u8 8),Z1210,Z1210⟩,⟨Z1943,Z5714,Z1943,Z1943⟩,⟨Z2652,(R Z6995 u70 70),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R (R Z7765 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z4998 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2082,(R (R (R Z6099 u64 64) u70 70) u128 128),Z2082,Z2082⟩,⟨Z2809,Z7164,Z2809,Z2809⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4244,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1520 26),(R Z5230 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2247 43),(R (R Z6672 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2993 u126 126),Z7428,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z1030,(R (R (R (R Z4736 u8 8) u12 12) u22 22) u76 76),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5399,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),Z6839,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3248,Z7529,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7569,(R u65 Z22 65)⟩,⟨Z1078,(R Z4777 u8 8),Z1078,Z1078⟩,⟨(R u107 Z1818 107),(R Z5537 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z6875,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z199 1),Z3696,(R (R Z7686 u64 64) u128 128),(R u1 Z199 1)⟩,⟨Z1280,(R (R Z4933 u12 12) u76 76),Z1280,Z1280⟩,⟨(R Z1992 u70 70),Z5770,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2677,(R (R (R Z7036 u64 64) u70 70) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u45 Z633 45),(R Z4012 u8 8),Z7797,(R u45 Z633 45)⟩,⟨(R u26 Z1424 26),(R (R Z5021 u12 12) u76 76),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6394,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,Z7218,Z2850,Z2850⟩⟩,⟨⟨Z970,Z4492,Z970,Z970⟩,⟨Z1583,Z5274,Z1583,Z1583⟩,⟨(R u109 Z2316 109),Z6736,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),Z7456,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R (R Z7617 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z1142 u70 70),(R (R Z4815 u8 8) u87 87),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1867,(R Z5562 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z315,Z3764,(R (R Z7726 u64 64) u128 128),Z315⟩,⟨(R u26 Z1315 26),(R (R (R Z4954 u12 12) u22 22) u76 76),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2032,Z5818,Z2032,Z2032⟩,⟨(R u113 Z2726 113),Z7099,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4082 u12 12) u76 76),Z7827,(R u80 (R u78 Z709 78) 80)⟩,⟨Z1468,(R (R Z5039 u12 12) u76 76),Z1468,Z1468⟩,⟨Z2206,(R (R Z6492 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2882,Z7263,Z2882,Z2882⟩⟩,⟨⟨Z996,Z4580,Z996,Z996⟩,⟨Z1617,Z5307,Z1617,Z1617⟩,⟨(R u45 Z2334 45),Z6790,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3100 u128 128),Z7479,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,Z7648,(R u1 Z91 1)⟩,⟨Z1159,(R Z4864 u8 8),Z1159,Z1159⟩,⟨Z1887,Z5666,Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R Z6975 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3826,Z7748,Z386⟩,⟨Z1365,(R (R (R Z4973 u12 12) u76 76) u87 87),Z1365,Z1365⟩,⟨Z2060,Z5984,Z2060,Z2060⟩,⟨(R Z2782 u126 126),Z7139,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z776,(R Z4198 u87 87),Z7849,Z776⟩,⟨Z1505,Z5199,Z1505,Z1505⟩,⟨(R u107 Z2234 107),(R (R Z6597 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),Z7404,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1018,Z4680,Z1018,Z1018⟩,⟨(R (R Z1650 u16 16) u64 64),Z5373,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6819,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7508,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3618,Z7667,(R (R Z166 u8 8) u12 12)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4894 u8 8),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z1955,Z5743,Z1955,Z1955⟩,⟨Z2660,(R (R (R Z7000 u64 64) u70 70) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z455,Z3878,Z7770,Z455⟩,⟨Z1398,(R (R Z5003 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2088,(R (R Z6168 u64 64) u128 128),Z2088,Z2088⟩,⟨Z2819,(R (R Z7169 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z883,(R Z4356 u22 22),Z883,Z883⟩,⟨Z1547,Z5248,Z1547,Z1547⟩,⟨(R u107 Z2270 107),Z6694,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7435,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1034,(R (R (R Z4741 u8 8) u12 12) u76 76),Z1034,Z1034⟩,⟨Z1755,Z5409,Z1755,Z1755⟩,⟨(R u49 Z2500 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3258 u128 128),Z7536,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R (R Z7587 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1093,(R Z4783 u8 8),Z1093,Z1093⟩,⟨(R u107 Z1830 107),(R Z5543 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3713,Z7694,(R u65 Z232 65)⟩,⟨Z1299,(R (R (R Z4938 u12 12) u76 76) u87 87),Z1299,Z1299⟩,⟨Z1996,Z5776,Z1996,Z1996⟩,⟨Z2681,Z7072,Z2681,Z2681⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4036 u8 8),(R (R Z7807 u64 64) u128 128),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1444,(R (R Z5025 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2175,(R (R Z6400 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2859,Z7233,Z2859,Z2859⟩⟩,⟨⟨(R Z983 u87 87),Z4532,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1587,Z5281,Z1587,Z1587⟩,⟨(R u109 Z2321 109),Z6746,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),Z7466,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R (R Z7629 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z1146 u70 70),(R (R Z4822 u8 8) u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1875,(R Z5574 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R Z6940 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3774,Z7733,(R Z321 u8 8)⟩,⟨(R u26 Z1319 26),(R (R (R Z4958 u12 12) u22 22) u76 76),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2043,Z5831,Z2043,Z2043⟩,⟨(R u62 Z2742 62),Z7110,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4096 u12 12) u76 76),(R (R Z7832 u64 64) u128 128),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1484,(R (R Z5044 u12 12) u76 76),Z1484,Z1484⟩,⟨(R u43 Z2221 43),Z6518,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2889,(R (R Z7277 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z1000,Z4596,Z1000,Z1000⟩,⟨(R Z1622 u87 87),(R Z5329 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2357 109),Z6797,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3104 u128 128),Z7484,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,Z7652,(R u65 Z117 65)⟩,⟨Z1163,(R Z4869 u8 8),Z1163,Z1163⟩,⟨(R u45 Z1892 45),Z5682,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2636,(R (R (R Z6981 u64 64) u70 70) u128 128),Z2636,Z2636⟩⟩,⟨⟨(R u80 Z396 80),Z3833,Z7754,(R u80 Z396 80)⟩,⟨Z1383,(R (R (R Z4978 u12 12) u76 76) u87 87),Z1383,Z1383⟩,⟨(R Z2071 u8 8),(R (R Z6026 u64 64) u128 128),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R Z2786 u126 126),Z7149,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4216,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1510,Z5204,Z1510,Z1510⟩,⟨(R u107 Z2238 107),Z6612,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2949,Z7408,Z2949,Z2949⟩⟩,⟨⟨Z1022,Z4696,Z1022,Z1022⟩,⟨(R u80 Z1659 80),Z5377,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6823,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u62 Z3183 62),Z7516,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨Z177,Z3633,Z7673,Z177⟩,⟨Z1240,(R Z4902 u8 8),Z1240,Z1240⟩,⟨Z1963,Z5753,Z1963,Z1963⟩,⟨Z2664,(R Z7006 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z503 78),Z3882,Z7776,(R u78 Z503 78)⟩,⟨Z1407,(R (R Z5007 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2092,Z6218,Z2092,Z2092⟩,⟨Z2834,Z7191,Z2834,Z2834⟩⟩,⟨⟨(R Z930 u90 90),(R Z4380 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5257,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2276 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3009 43),Z7442,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1038,(R (R (R Z4745 u8 8) u12 12) u76 76),Z1038,Z1038⟩,⟨Z1770,(R Z5473 u22 22),Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z6851,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3263,Z7548,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,Z7558,(R u1 Z4 1)⟩,⟨(R Z1063 u22 22),(R Z4768 u8 8),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1778,(R Z5521 u87 87),Z1778,Z1778⟩,⟨(R u113 Z2514 113),Z6858,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3656,Z7678,(R Z189 u76 76)⟩,⟨Z1246,(R (R Z4926 u12 12) u76 76),Z1246,Z1246⟩,⟨Z1975,Z5760,Z1975,Z1975⟩,⟨Z2670,(R Z7020 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z3974 u8 8) u12 12) u76 76),Z7784,(R u107 Z554 107)⟩,⟨Z1412,(R (R Z5013 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2098,Z6316,Z2098,Z2098⟩,⟨(R Z2839 u87 87),Z7198,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z936,(R Z4400 u87 87),Z936,Z936⟩,⟨Z1576,Z5267,Z1576,Z1576⟩,⟨(R u45 Z2309 45),(R Z6716 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3031 107),Z7448,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3447,Z7599,(R u65 Z31 65)⟩,⟨Z1126,(R Z4795 u8 8),Z1126,Z1126⟩,⟨Z1850,(R Z5548 u87 87),Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R (R (R Z6900 u64 64) u70 70) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3756,Z7702,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u26 Z1308 26),(R (R Z4945 u12 12) u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2021,Z5783,Z2021,Z2021⟩,⟨(R u113 Z2712 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4062 u12 12) u22 22) u76 76),(R (R Z7814 u64 64) u128 128),(R u109 Z659 109)⟩,⟨(R Z1461 u90 90),(R (R Z5031 u12 12) u76 76),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2195,Z6450,Z2195,Z2195⟩,⟨Z2869,Z7240,Z2869,Z2869⟩⟩,⟨⟨Z989,Z4557,Z989,Z989⟩,⟨Z1592,Z5293,Z1592,Z1592⟩,⟨(R u109 Z2326 109),Z6779,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3082,Z7471,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,Z7638,(R u65 Z65 65)⟩,⟨Z1152,(R Z4846 u8 8),Z1152,Z1152⟩,⟨Z1880,(R Z5585 u87 87),Z1880,Z1880⟩,⟨(R u113 Z2602 113),(R Z6950 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3800,Z7738,(R Z347 u87 87)⟩,⟨(R u26 Z1324 26),(R (R (R Z4963 u12 12) u22 22) u76 76),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2049,Z5844,Z2049,Z2049⟩,⟨Z2764,Z7116,Z2764,Z2764⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4104 u12 12) u76 76),(R (R Z7839 u64 64) u128 128),(R Z749 u16 16)⟩,⟨Z1493,(R (R Z5051 u12 12) u76 76),Z1493,Z1493⟩,⟨(R u107 Z2226 107),(R (R Z6565 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2895 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z1005,Z4624,Z1005,Z1005⟩,⟨Z1627,(R Z5339 u87 87),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6805 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),Z7492,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R (R Z7659 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1201,(R Z4876 u8 8),Z1201,Z1201⟩,⟨(R u109 Z1930 109),Z5711,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2649,(R (R (R Z6991 u64 64) u70 70) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z406,Z3861,Z7760,Z406⟩,⟨Z1390,(R (R Z4995 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2079,(R Z6094 u70 70),Z2079,Z2079⟩,⟨Z2797,(R (R Z7157 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4236,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1517,(R Z5224 u87 87),Z1517,Z1517⟩,⟨(R u43 Z2243 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7424,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z1027,Z4728,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5392,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u80 Z2479 80),Z6834,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3235 u64 64),Z7523,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R (R Z7563 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1068,(R Z4774 u8 8),Z1068,Z1068⟩,⟨Z1782,(R Z5532 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2518 113),Z6869,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3684,Z7683,(R Z193 u76 76)⟩,⟨(R Z1252 u87 87),(R (R Z4930 u12 12) u76 76),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z1986,Z5767,Z1986,Z1986⟩,⟨Z2674,(R (R (R Z7030 u64 64) u70 70) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z3996 u8 8) u87 87),(R (R Z7793 u64 64) u128 128),(R Z559 u76 76)⟩,⟨(R u26 Z1417 26),(R (R Z5017 u12 12) u76 76),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6348 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,Z7209,Z2844,Z2844⟩⟩,⟨⟨Z958,Z4470,Z958,Z958⟩,⟨Z1580,Z5271,Z1580,Z1580⟩,⟨(R u109 Z2313 109),(R Z6727 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3041 107),(R (R Z7452 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R (R Z7611 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1134,(R (R Z4806 u8 8) u22 22),Z1134,Z1134⟩,⟨Z1862,(R Z5555 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z6911 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3761,(R (R Z7717 u64 64) u128 128),(R (R Z272 u14 14) u22 22)⟩,⟨(R u26 Z1312 26),(R (R Z4949 u12 12) u76 76),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2026,Z5792,Z2026,Z2026⟩,⟨(R u113 Z2719 113),Z7091,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4076 u12 12) u76 76),(R (R Z7822 u64 64) u128 128),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z5036 u12 12) u76 76),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨Z2202,Z6476,Z2202,Z2202⟩,⟨Z2876,Z7249,Z2876,Z2876⟩⟩,⟨⟨Z993,Z4576,Z993,Z993⟩,⟨Z1610,Z5303,Z1610,Z1610⟩,⟨(R u45 Z2330 45),Z6786,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3094,Z7476,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3525,Z7644,(R Z87 u70 70)⟩,⟨Z1156,(R Z4858 u8 8),Z1156,Z1156⟩,⟨Z1884,Z5662,Z1884,Z1884⟩,⟨(R u113 Z2612 113),(R (R (R Z6970 u64 64) u70 70) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3817,Z7743,(R Z352 u87 87)⟩,⟨(R u26 Z1330 26),(R (R (R Z4969 u12 12) u76 76) u87 87),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2054,Z5863,Z2054,Z2054⟩,⟨Z2776,Z7131,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4112 u12 12) u76 76),(R (R Z7845 u64 64) u128 128),(R u80 Z758 80)⟩,⟨Z1499,Z5196,Z1499,Z1499⟩,⟨(R u107 Z2230 107),Z6569,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),Z7399,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1009,Z4640,Z1009,Z1009⟩,⟨(R Z1647 u64 64),Z5363,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6813,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3151 109),Z7503,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3614,Z7663,(R (R Z162 u8 8) u12 12)⟩,⟨Z1219,(R Z4882 u8 8),Z1219,Z1219⟩,⟨Z1944,Z5716,Z1944,Z1944⟩,⟨Z2653,(R Z6996 u70 70),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R (R Z7767 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z4999 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2083,(R (R (R Z6100 u64 64) u70 70) u128 128),Z2083,Z2083⟩,⟨Z2810,(R (R Z7166 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4252,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 Z1523 62),(R Z5232 u87 87),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u43 Z2248 43),Z6682,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z2994 u90 90) u126 126),Z7429,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z1031,(R (R (R (R Z4737 u8 8) u12 12) u76 76) u87 87),Z1031,Z1031⟩,⟨Z1731,Z5402,Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6842,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3250,(R (R Z7530 u64 64) u128 128),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R (R Z7577 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1089 u87 87),(R Z4779 u8 8),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1819 107),(R Z5539 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3707,(R (R Z7687 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1292,(R (R Z4934 u12 12) u76 76),Z1292,Z1292⟩,⟨(R Z1993 u70 70),Z5771,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2678,Z7049,Z2678,Z2678⟩⟩,⟨⟨(R u45 Z634 45),(R Z4016 u8 8),Z7798,(R u45 Z634 45)⟩,⟨(R u26 Z1426 26),(R (R Z5022 u12 12) u76 76),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6397 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z7222,Z2852,Z2852⟩⟩,⟨⟨Z971,Z4512,Z971,Z971⟩,⟨Z1584,Z5276,Z1584,Z1584⟩,⟨(R u109 Z2317 109),Z6739,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,Z7458,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z7618,(R u1 Z40 1)⟩,⟨Z1143,(R (R Z4816 u8 8) u87 87),Z1143,Z1143⟩,⟨Z1869,(R Z5566 u87 87),Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R Z6932 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z317,Z3767,(R (R Z7729 u64 64) u128 128),Z317⟩,⟨(R u26 Z1316 26),(R (R (R Z4955 u12 12) u22 22) u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2035,Z5819,Z2035,Z2035⟩,⟨Z2731,(R (R Z7106 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4084 u12 12) u76 76),Z7828,(R u80 (R u78 Z710 78) 80)⟩,⟨Z1471,(R (R Z5041 u12 12) u76 76),Z1471,Z1471⟩,⟨(R u43 Z2212 43),Z6498,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2885,(R (R Z7264 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z997,Z4588,Z997,Z997⟩,⟨(R Z1619 u87 87),Z5309,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6792 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3101 u128 128),Z7480,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,Z7649,(R u1 Z100 1)⟩,⟨Z1160,(R Z4865 u8 8),Z1160,Z1160⟩,⟨Z1888,Z5667,Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z6976 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3829,Z7749,(R u80 Z387 80)⟩,⟨Z1371,(R (R (R Z4974 u12 12) u76 76) u87 87),Z1371,Z1371⟩,⟨Z2061,Z5994,Z2061,Z2061⟩,⟨Z2783,Z7142,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4200 u87 87),(R (R Z7850 u64 64) u128 128),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1506,Z5200,Z1506,Z1506⟩,⟨(R u107 Z2235 107),(R (R Z6598 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,Z7405,Z2942,Z2942⟩⟩,⟨⟨Z1019,Z4684,Z1019,Z1019⟩,⟨(R (R Z1651 u16 16) u64 64),Z5374,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2435,Z6820,Z2435,Z2435⟩,⟨(R (R u62 Z3180 62) u64 64),Z7510,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3619,Z7668,(R (R Z167 u8 8) u12 12)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z4895 u8 8),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z1956,Z5744,Z1956,Z1956⟩,⟨Z2661,(R Z7001 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z459,Z3879,Z7771,Z459⟩,⟨Z1399,(R (R Z5004 u12 12) u76 76),Z1399,Z1399⟩,⟨Z2089,Z6186,Z2089,Z2089⟩,⟨Z2821,(R (R Z7171 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z906 u22 22),(R Z4374 u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u78 Z1548 78),Z5250,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2271 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7436,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z1035,(R (R (R Z4742 u8 8) u12 12) u76 76),Z1035,Z1035⟩,⟨Z1756,Z5414,Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6848,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3260 u128 128),(R (R Z7538 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z7588,(R u65 Z27 65)⟩,⟨(R Z1094 u87 87),(R (R Z4785 u8 8) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1833,(R Z5544 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z6886 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,Z7695,(R u65 Z233 65)⟩,⟨(R Z1301 u90 90),(R (R Z4940 u12 12) u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2006,Z5778,Z2006,Z2006⟩,⟨(R u49 Z2682 49),Z7075,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4040 u8 8),Z7808,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1446,(R (R Z5026 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2176,Z6414,Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z7236,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z4540,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1588,Z5282,Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3074 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R (R Z7631 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R Z1147 u70 70),(R (R Z4823 u8 8) u87 87),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1876,(R Z5576 u87 87),Z1876,Z1876⟩,⟨Z2575,(R Z6941 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R Z323 u8 8),Z3793,Z7734,(R Z323 u8 8)⟩,⟨(R u26 Z1320 26),(R (R (R Z4959 u12 12) u22 22) u76 76),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨(R u62 Z2745 62),Z7111,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z724,(R (R Z4097 u12 12) u76 76),Z7833,Z724⟩,⟨Z1487,(R (R Z5046 u12 12) u76 76),Z1487,Z1487⟩,⟨(R u43 Z2222 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2890 u128 128),Z7278,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z1001,Z4604,Z1001,Z1001⟩,⟨(R Z1623 u87 87),(R Z5330 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6798,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3105,(R (R Z7485 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z7653,(R u65 Z118 65)⟩,⟨Z1164,(R Z4871 u8 8),Z1164,Z1164⟩,⟨(R u45 Z1899 45),Z5697,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2640,(R Z6983 u70 70),Z2640,Z2640⟩⟩,⟨⟨(R u80 Z397 80),Z3854,Z7755,(R u80 Z397 80)⟩,⟨Z1385,(R (R Z4991 u12 12) u76 76),Z1385,Z1385⟩,⟨(R Z2075 u8 8),(R (R Z6028 u64 64) u128 128),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2787,(R (R Z7151 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4220,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1513,Z5207,Z1513,Z1513⟩,⟨(R u107 Z2239 107),Z6624,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u26 Z2956 26),(R (R Z7410 u64 64) u128 128),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z1023,Z4700,Z1023,Z1023⟩,⟨(R u80 Z1663 80),Z5378,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6824,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7517,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨Z179,Z3635,Z7674,Z179⟩,⟨Z1241,(R (R Z4921 u12 12) u76 76),Z1241,Z1241⟩,⟨Z1964,Z5754,Z1964,Z1964⟩,⟨Z2665,(R (R (R Z7008 u64 64) u70 70) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3883,Z7777,(R (R Z509 u76 76) u90 90)⟩,⟨Z1408,(R (R Z5008 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2093,(R (R Z6230 u64 64) u128 128),Z2093,Z2093⟩,⟨(R Z2835 u87 87),Z7192,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4382 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1572,Z5258,Z1572,Z1572⟩,⟨(R Z2294 u76 76),(R (R Z6709 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u43 Z3011 43),(R (R Z7443 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1039,(R (R (R Z4746 u8 8) u12 12) u76 76),Z1039,Z1039⟩,⟨Z1771,(R Z5477 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2509 113),Z6853,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,(R (R Z7551 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R (R Z7560 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z1064 u22 22),(R (R Z4769 u8 8) u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1779,(R Z5522 u87 87),Z1779,Z1779⟩,⟨(R u113 Z2515 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z190,Z3672,Z7679,Z190⟩,⟨(R Z1248 u87 87),(R (R Z4927 u12 12) u76 76),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1980,Z5761,Z1980,Z1980⟩,⟨Z2671,(R (R (R Z7021 u64 64) u70 70) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z3976 u8 8) u12 12) u76 76),Z7785,(R u107 Z556 107)⟩,⟨Z1413,(R (R Z5014 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2099,Z6320,Z2099,Z2099⟩,⟨Z2840,Z7200,Z2840,Z2840⟩⟩,⟨⟨Z941,(R Z4408 u87 87),Z941,Z941⟩,⟨Z1577,Z5268,Z1577,Z1577⟩,⟨(R u45 Z2310 45),(R Z6719 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3033 107),Z7449,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z7602,(R u65 Z32 65)⟩,⟨Z1128,(R (R (R Z4799 u8 8) u22 22) u87 87),Z1128,Z1128⟩,⟨Z1853,(R Z5550 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z6902 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3758,Z7703,(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1309 26),(R (R Z4946 u12 12) u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2022,Z5785,Z2022,Z2022⟩,⟨(R u113 Z2713 113),Z7086,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4064 u12 12) u22 22) u76 76),(R (R Z7816 u64 64) u128 128),(R u109 Z660 109)⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R Z5032 u12 12) u76 76),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2196,Z6458,Z2196,Z2196⟩,⟨Z2870,Z7246,Z2870,Z2870⟩⟩,⟨⟨Z990,Z4560,Z990,Z990⟩,⟨Z1599,Z5294,Z1599,Z1599⟩,⟨(R u109 Z2327 109),Z6781,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3087,(R (R Z7473 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,Z7641,(R u65 Z69 65)⟩,⟨Z1153,(R Z4849 u8 8),Z1153,Z1153⟩,⟨Z1881,Z5653,Z1881,Z1881⟩,⟨(R u113 Z2603 113),(R Z6952 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3810,Z7739,(R Z349 u87 87)⟩,⟨(R u26 Z1325 26),(R (R (R Z4965 u12 12) u22 22) u76 76),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2050,Z5846,Z2050,Z2050⟩,⟨Z2770,(R (R Z7117 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4106 u12 12) u76 76),(R (R Z7841 u64 64) u128 128),(R u80 Z752 80)⟩,⟨Z1496,(R (R Z5053 u12 12) u76 76),Z1496,Z1496⟩,⟨(R u107 Z2227 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2916,(R (R Z7291 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z1006,Z4628,Z1006,Z1006⟩,⟨Z1630,Z5353,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6809,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z7500 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z7660,(R u65 Z130 65)⟩,⟨Z1206,(R Z4878 u8 8),Z1206,Z1206⟩,⟨(R u109 Z1931 109),Z5712,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,(R Z6992 u70 70),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R (R Z7762 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1391,(R (R Z4996 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2080,(R (R (R Z6097 u64 64) u70 70) u128 128),Z2080,Z2080⟩,⟨Z2807,Z7161,Z2807,Z2807⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4240,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1518,(R Z5225 u87 87),Z1518,Z1518⟩,⟨(R u43 Z2244 43),(R (R Z6652 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2975,Z7425,Z2975,Z2975⟩⟩,⟨⟨Z1028,(R (R (R Z4734 u8 8) u12 12) u76 76),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5394,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u128 128),Z6835,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3236 u64 64),Z7526,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R (R Z7565 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1076,(R Z4775 u8 8),Z1076,Z1076⟩,⟨(R u43 Z1789 43),(R Z5533 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3688,(R (R Z7684 u64 64) u128 128),Z194⟩,⟨Z1254,(R (R Z4931 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1990,Z5768,Z1990,Z1990⟩,⟨Z2675,(R (R (R Z7033 u64 64) u70 70) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z618,(R Z4004 u8 8),(R (R Z7795 u64 64) u128 128),Z618⟩,⟨Z1418,(R (R Z5018 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6366,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2846,Z7210,Z2846,Z2846⟩⟩,⟨⟨Z959,Z4480,Z959,Z959⟩,⟨Z1581,Z5272,Z1581,Z1581⟩,⟨(R u109 Z2314 109),(R (R (R Z6730 u64 64) u70 70) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3042 107),Z7453,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z7612,(R u1 Z37 1)⟩,⟨Z1136,(R (R Z4810 u8 8) u22 22),Z1136,Z1136⟩,⟨Z1864,(R Z5558 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R Z6912 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3762,Z7718,(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u26 Z1313 26),(R (R Z4951 u12 12) u76 76),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2028,Z5798,Z2028,Z2028⟩,⟨(R u113 Z2720 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z4078 u12 12) u76 76),Z7823,(R u80 (R u78 Z700 78) 80)⟩,⟨Z1466,(R (R Z5037 u12 12) u76 76),Z1466,Z1466⟩,⟨Z2203,Z6486,Z2203,Z2203⟩,⟨Z2878,Z7255,Z2878,Z2878⟩⟩,⟨⟨Z994,Z4577,Z994,Z994⟩,⟨Z1611,Z5304,Z1611,Z1611⟩,⟨(R u45 Z2331 45),Z6788,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3098,Z7477,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7646,Z88⟩,⟨Z1157,(R Z4859 u8 8),Z1157,Z1157⟩,⟨Z1885,Z5664,Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R Z6971 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3818,Z7746,(R u80 Z384 80)⟩,⟨Z1360,(R (R (R Z4970 u12 12) u76 76) u87 87),Z1360,Z1360⟩,⟨Z2055,Z5865,Z2055,Z2055⟩,⟨Z2779,(R (R Z7136 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z764,(R (R Z4118 u12 12) u76 76),(R (R Z7847 u64 64) u128 128),Z764⟩,⟨Z1501,Z5197,Z1501,Z1501⟩,⟨(R u107 Z2232 107),Z6580,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2930 113),Z7401,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1016,Z4648,Z1016,Z1016⟩,⟨(R (R Z1648 u16 16) u64 64),Z5367,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3153 u126 126),Z7506,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3615,Z7664,(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4885 u8 8),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨Z2654,(R Z6997 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R Z7768 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5001 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2085,Z6140,Z2085,Z2085⟩,⟨Z2815,Z7167,Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4312,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5234 u87 87),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u43 Z2250 43),(R (R Z6686 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R Z7433 u64 64) u128 128),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z1032,(R (R (R Z4739 u8 8) u12 12) u76 76),Z1032,Z1032⟩,⟨Z1742,Z5407,Z1742,Z1742⟩,⟨(R u49 Z2497 49),Z6843,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3252,Z7533,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7581,(R u65 Z24 65)⟩,⟨(R Z1090 u87 87),(R Z4780 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),(R Z5541 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,Z7688,(R u1 Z206 1)⟩,⟨Z1293,(R (R Z4936 u12 12) u76 76),Z1293,Z1293⟩,⟨(R Z1994 u70 70),Z5773,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2679,(R (R Z7052 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u45 Z638 45),(R Z4020 u8 8),(R (R Z7802 u64 64) u128 128),(R u45 Z638 45)⟩,⟨(R u26 Z1428 26),(R (R Z5023 u12 12) u76 76),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6398 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R (R Z7226 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z972,Z4520,Z972,Z972⟩,⟨Z1585,Z5278,Z1585,Z1585⟩,⟨(R u109 Z2319 109),Z6740,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,Z7459,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R (R Z7622 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1144 u70 70),(R (R Z4819 u8 8) u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1870,(R Z5567 u87 87),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R Z6934 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z318,Z3769,(R (R Z7731 u64 64) u128 128),Z318⟩,⟨(R u26 Z1317 26),(R (R (R Z4956 u12 12) u22 22) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2038,Z5825,Z2038,Z2038⟩,⟨Z2734,Z7108,Z2734,Z2734⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z4088 u12 12) u76 76),(R (R Z7829 u64 64) u128 128),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1477,(R (R Z5042 u12 12) u76 76),Z1477,Z1477⟩,⟨(R u43 Z2213 43),Z6504,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2887 u128 128),(R (R Z7271 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z998,Z4589,Z998,Z998⟩,⟨(R Z1620 u87 87),(R (R Z5313 u22 22) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6794,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3102,(R (R Z7482 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,Z7650,(R u65 Z115 65)⟩,⟨Z1161,(R Z4867 u8 8),Z1161,Z1161⟩,⟨Z1889,Z5669,Z1889,Z1889⟩,⟨Z2626,(R Z6978 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u80 Z388 80),Z3830,Z7750,(R u80 Z388 80)⟩,⟨Z1381,(R (R (R Z4975 u12 12) u76 76) u87 87),Z1381,Z1381⟩,⟨Z2063,Z6012,Z2063,Z2063⟩,⟨(R Z2784 u126 126),(R (R Z7144 u64 64) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4210,(R (R Z7851 u64 64) u128 128),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1507,Z5202,Z1507,Z1507⟩,⟨(R u107 Z2236 107),(R (R Z6599 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,Z7406,Z2946,Z2946⟩⟩,⟨⟨Z1020,Z4690,Z1020,Z1020⟩,⟨Z1656,Z5375,Z1656,Z1656⟩,⟨(R Z2456 u64 64),Z6821,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7511 u64 64) u128 128),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨Z173,Z3620,Z7669,Z173⟩,⟨Z1238,(R Z4897 u8 8),Z1238,Z1238⟩,⟨Z1959,Z5746,Z1959,Z1959⟩,⟨Z2662,(R Z7002 u70 70),Z2662,Z2662⟩⟩,⟨⟨(R u26 Z469 26),Z3880,Z7774,(R u26 Z469 26)⟩,⟨Z1403,(R (R Z5005 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2090,Z6204,Z2090,Z2090⟩,⟨Z2827,(R (R Z7172 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z921,(R Z4376 u87 87),Z921,Z921⟩,⟨(R u78 Z1553 78),Z5253,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2273 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,Z7440,Z2999,Z2999⟩⟩,⟨⟨Z1036,(R (R (R Z4743 u8 8) u12 12) u76 76),Z1036,Z1036⟩,⟨Z1768,(R (R Z5421 u22 22) u87 87),Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z6849,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3261 u128 128),Z7539,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,Z7592,(R u65 Z28 65)⟩,⟨Z1122,(R Z4789 u8 8),Z1122,Z1122⟩,⟨Z1837,(R Z5545 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z6887 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R (R Z7696 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R Z1302 u90 90),(R (R Z4941 u12 12) u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2017,Z5779,Z2017,Z2017⟩,⟨(R u49 Z2688 49),Z7076,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4048 u8 8),Z7809,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1448,(R (R Z5028 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2177,Z6420,Z2177,Z2177⟩,⟨(R Z2864 u64 64),(R (R Z7237 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z4544,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1589,Z5284,Z1589,Z1589⟩,⟨(R u109 Z2323 109),Z6750,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3075 u64 64),Z7468,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R (R Z7632 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1149,(R Z4838 u8 8),Z1149,Z1149⟩,⟨Z1877,(R Z5577 u87 87),Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R Z6942 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z330,Z3794,Z7735,Z330⟩,⟨(R u26 Z1321 26),(R (R (R Z4960 u12 12) u22 22) u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2046,Z5839,Z2046,Z2046⟩,⟨(R u62 Z2748 62),Z7112,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4099 u12 12) u76 76),Z7834,(R Z746 u16 16)⟩,⟨Z1488,(R (R Z5047 u12 12) u76 76),Z1488,Z1488⟩,⟨(R u43 Z2223 43),(R (R Z6532 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2891 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z1002,Z4608,Z1002,Z1002⟩,⟨(R Z1624 u87 87),(R Z5333 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2360 109),Z6801,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7487 u64 64) u128 128),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7654,(R u65 Z125 65)⟩,⟨Z1165,(R Z4872 u8 8),Z1165,Z1165⟩,⟨(R u109 Z1918 109),Z5699,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,(R Z6986 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z398,Z3858,Z7756,Z398⟩,⟨Z1387,(R (R Z4992 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2076,(R Z6034 u70 70),Z2076,Z2076⟩,⟨Z2789,Z7154,Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4224,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1514,(R (R Z5208 u22 22) u87 87),Z1514,Z1514⟩,⟨(R u107 Z2240 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z2958 62),Z7413,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z1024,Z4708,Z1024,Z1024⟩,⟨(R u80 Z1668 80),Z5379,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6827,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,Z7518,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z180,Z3639,Z7675,Z180⟩,⟨Z1242,(R (R (R Z4922 u12 12) u22 22) u76 76),Z1242,Z1242⟩,⟨Z1967,Z5755,Z1967,Z1967⟩,⟨Z2666,(R Z7014 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z512,Z3884,Z7779,Z512⟩,⟨Z1409,(R (R Z5009 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2094,(R (R Z6232 u64 64) u128 128),Z2094,Z2094⟩,⟨(R Z2836 u87 87),Z7193,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z932,(R Z4384 u87 87),Z932,Z932⟩,⟨Z1573,Z5263,Z1573,Z1573⟩,⟨(R u45 Z2299 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3016 43),Z7444,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z1040,(R (R (R Z4747 u8 8) u12 12) u76 76),Z1040,Z1040⟩,⟨Z1772,(R Z5483 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,Z7552,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z7561,(R u1 Z10 1)⟩,⟨(R Z1065 u22 22),(R (R Z4770 u8 8) u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1780,(R Z5527 u87 87),Z1780,Z1780⟩,⟨(R u113 Z2516 113),Z6865,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3677,(R (R Z7681 u64 64) u128 128),(R Z191 u76 76)⟩,⟨(R Z1250 u87 87),(R (R Z4928 u12 12) u76 76),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z1981,Z5763,Z1981,Z1981⟩,⟨Z2672,(R Z7025 u70 70),Z2672,Z2672⟩⟩,⟨⟨(R u107 Z557 107),(R Z3984 u8 8),(R (R Z7786 u64 64) u128 128),(R u107 Z557 107)⟩,⟨(R u26 Z1414 26),(R (R Z5015 u12 12) u76 76),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2100,Z6332,Z2100,Z2100⟩,⟨Z2841,(R (R Z7201 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z954,(R Z4412 u87 87),Z954,Z954⟩,⟨Z1578,Z5269,Z1578,Z1578⟩,⟨(R u45 Z2311 45),(R Z6722 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3035 107),Z7450,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7603,(R u65 Z34 65)⟩,⟨Z1130,(R (R Z4804 u8 8) u22 22),Z1130,Z1130⟩,⟨Z1856,(R Z5551 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z6905 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3759,(R (R Z7704 u64 64) u128 128),(R (R Z270 u8 8) u22 22)⟩,⟨(R u26 Z1310 26),(R (R Z4947 u12 12) u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2023,Z5787,Z2023,Z2023⟩,⟨(R u113 Z2714 113),Z7087,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4068 u12 12) u76 76) u87 87),(R (R Z7817 u64 64) u128 128),(R u109 Z663 109)⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R Z5033 u12 12) u76 76),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2197,Z6460,Z2197,Z2197⟩,⟨Z2872,(R (R Z7247 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z991,Z4568,Z991,Z991⟩,⟨Z1602,Z5299,Z1602,Z1602⟩,⟨(R u109 Z2328 109),Z6783,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3092,Z7474,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R (R Z7642 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1154,(R Z4854 u8 8),Z1154,Z1154⟩,⟨Z1882,Z5657,Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z6955 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3813,(R (R Z7740 u64 64) u128 128),(R Z350 u87 87)⟩,⟨(R u26 Z1326 26),(R (R (R Z4967 u12 12) u76 76) u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2051,Z5857,Z2051,Z2051⟩,⟨Z2772,(R (R Z7127 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4108 u12 12) u76 76),(R (R Z7842 u64 64) u128 128),(R u80 Z755 80)⟩,⟨Z1497,(R (R Z5055 u12 12) u76 76),Z1497,Z1497⟩,⟨(R u107 Z2228 107),(R (R Z6567 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1007,Z4632,Z1007,Z1007⟩,⟨Z1636,Z5358,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6811,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3147 109),Z7501,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z139,Z3596,Z7661,Z139⟩,⟨Z1208,(R Z4879 u8 8),Z1208,Z1208⟩,⟨Z1939,Z5713,Z1939,Z1939⟩,⟨Z2651,(R Z6994 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z417 1),Z3866,Z7763,(R u1 Z417 1)⟩,⟨Z1392,(R (R Z4997 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2081,(R (R (R Z6098 u64 64) u70 70) u128 128),Z2081,Z2081⟩,⟨Z2808,(R (R Z7162 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4242,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1519,(R Z5226 u87 87),Z1519,Z1519⟩,⟨(R u43 Z2245 43),(R (R Z6670 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2986,Z7427,Z2986,Z2986⟩⟩,⟨⟨Z1029,(R (R (R Z4735 u8 8) u12 12) u76 76),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5398,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z7527,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R (R Z7566 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1077,(R Z4776 u8 8),Z1077,Z1077⟩,⟨(R u107 Z1815 107),(R Z5534 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3690,Z7685,(R u1 Z195 1)⟩,⟨(R u26 Z1255 26),(R (R Z4932 u12 12) u76 76),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z1991 u70 70),Z5769,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2676,(R (R (R Z7035 u64 64) u70 70) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R u45 Z631 45),(R Z4008 u8 8),(R (R Z7796 u64 64) u128 128),(R u45 Z631 45)⟩,⟨Z1420,(R (R Z5020 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6386,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R (R Z7214 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z960,Z4484,Z960,Z960⟩,⟨Z1582,Z5273,Z1582,Z1582⟩,⟨(R u109 Z2315 109),Z6733,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3044 107),Z7455,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7613,(R u1 Z38 1)⟩,⟨Z1139,(R (R Z4814 u8 8) u87 87),Z1139,Z1139⟩,⟨Z1866,(R Z5561 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z6915 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3763,(R (R Z7722 u64 64) u128 128),Z300⟩,⟨(R u26 Z1314 26),(R (R (R (R Z4952 u12 12) u22 22) u76 76) u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2029,Z5802,Z2029,Z2029⟩,⟨(R u113 Z2725 113),Z7098,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4080 u12 12) u76 76),(R (R Z7826 u64 64) u128 128),(R u78 Z703 78)⟩,⟨Z1467,(R (R Z5038 u12 12) u76 76),Z1467,Z1467⟩,⟨Z2204,(R (R Z6490 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2879,(R (R Z7256 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z995,Z4579,Z995,Z995⟩,⟨Z1614,Z5306,Z1614,Z1614⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6789,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3099 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,Z7647,(R u1 Z89 1)⟩,⟨Z1158,(R Z4861 u8 8),Z1158,Z1158⟩,⟨Z1886,Z5665,Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R Z6972 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z385,Z3825,(R (R Z7747 u64 64) u128 128),Z385⟩,⟨Z1362,(R (R (R Z4971 u12 12) u76 76) u87 87),Z1362,Z1362⟩,⟨Z2057,Z5972,Z2057,Z2057⟩,⟨(R Z2781 u126 126),Z7138,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z767,(R (R Z4120 u12 12) u76 76),(R (R Z7848 u64 64) u128 128),Z767⟩,⟨Z1503,Z5198,Z1503,Z1503⟩,⟨(R u107 Z2233 107),Z6590,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),Z7402,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1017,Z4676,Z1017,Z1017⟩,⟨(R (R Z1649 u16 16) u64 64),Z5372,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6818,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u62 Z3176 62),Z7507,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3616,(R (R Z7666 u64 64) u128 128),(R Z164 u8 8)⟩,⟨(R Z1223 u22 22),(R Z4891 u8 8),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1953,Z5731,Z1953,Z1953⟩,⟨Z2659,(R Z6999 u70 70),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z449 65),Z3875,Z7769,(R u65 Z449 65)⟩,⟨Z1397,(R (R Z5002 u12 12) u76 76),Z1397,Z1397⟩,⟨Z2087,(R (R Z6166 u64 64) u128 128),Z2087,Z2087⟩,⟨Z2818,Z7168,Z2818,Z2818⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4340 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5247,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u107 Z2269 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2996 u90 90),Z7434,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z1033,(R (R (R Z4740 u8 8) u12 12) u76 76),Z1033,Z1033⟩,⟨Z1754,Z5408,Z1754,Z1754⟩,⟨(R u49 Z2499 49),Z6844,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3255,Z7534,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z7583,(R u65 Z25 65)⟩,⟨(R Z1091 u87 87),(R Z4781 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),(R Z5542 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3712,Z7689,(R u65 Z231 65)⟩,⟨Z1296,(R (R (R Z4937 u12 12) u22 22) u76 76),Z1296,Z1296⟩,⟨(R Z1995 u70 70),Z5774,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2680,Z7070,Z2680,Z2680⟩⟩,⟨⟨(R Z639 u14 14),(R Z4032 u8 8),Z7803,(R Z639 u14 14)⟩,⟨Z1431,(R (R Z5024 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2155,(R (R Z6399 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2856,Z7232,Z2856,Z2856⟩⟩,⟨⟨Z982,Z4524,Z982,Z982⟩,⟨Z1586,Z5280,Z1586,Z1586⟩,⟨(R u109 Z2320 109),Z6745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,(R (R Z7460 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R (R Z7626 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R Z1145 u70 70),(R (R Z4821 u8 8) u87 87),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1873,(R Z5573 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2557 113),(R Z6939 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3773,(R (R Z7732 u64 64) u128 128),Z320⟩,⟨(R u26 Z1318 26),(R (R (R Z4957 u12 12) u22 22) u76 76),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2041,Z5828,Z2041,Z2041⟩,⟨(R u62 Z2736 62),Z7109,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4092 u12 12) u76 76),(R (R Z7831 u64 64) u128 128),(R u78 Z716 78)⟩,⟨Z1483,(R (R Z5043 u12 12) u76 76),Z1483,Z1483⟩,⟨(R u43 Z2214 43),Z6506,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2888 u128 128),Z7273,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z999,Z4592,Z999,Z999⟩,⟨Z1621,(R Z5328 u87 87),Z1621,Z1621⟩,⟨(R u109 Z2356 109),Z6795,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3103 u128 128),Z7483,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,(R (R Z7651 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1162,(R Z4868 u8 8),Z1162,Z1162⟩,⟨Z1890,Z5671,Z1890,Z1890⟩,⟨Z2628,(R Z6979 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z389,Z3831,(R (R Z7753 u64 64) u128 128),Z389⟩,⟨Z1382,(R (R (R Z4976 u12 12) u76 76) u87 87),Z1382,Z1382⟩,⟨Z2066,Z6022,Z2066,Z2066⟩,⟨(R Z2785 u126 126),Z7145,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4212,(R (R Z7852 u64 64) u128 128),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1509,Z5203,Z1509,Z1509⟩,⟨(R u107 Z2237 107),(R (R Z6600 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z2947 62),Z7407,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z1021,Z4692,Z1021,Z1021⟩,⟨(R u80 Z1657 80),Z5376,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R Z2457 u16 16),Z6822,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7515,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨Z174,Z3632,(R (R Z7672 u64 64) u128 128),Z174⟩,⟨Z1239,(R Z4898 u8 8),Z1239,Z1239⟩,⟨Z1962,Z5749,Z1962,Z1962⟩,⟨Z2663,(R Z7003 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z492 78),Z3881,(R (R Z7775 u64 64) u128 128),(R u78 Z492 78)⟩,⟨Z1404,(R (R Z5006 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2091,Z6206,Z2091,Z2091⟩,⟨Z2830,Z7190,Z2830,Z2830⟩⟩,⟨⟨Z922,(R Z4378 u87 87),Z922,Z922⟩,⟨(R u78 Z1559 78),Z5255,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2274 107),(R (R Z6706 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3005 43),Z7441,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1037,(R (R (R Z4744 u8 8) u12 12) u76 76),Z1037,Z1037⟩,⟨Z1769,(R (R Z5426 u22 22) u87 87),Z1769,Z1769⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3262 u128 128),(R (R Z7545 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3388,(R (R Z7596 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1123,(R Z4790 u8 8),Z1123,Z1123⟩,⟨Z1847,(R Z5546 u87 87),Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R Z6889 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7699,(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),(R (R Z4942 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2018,Z5780,Z2018,Z2018⟩,⟨(R u49 Z2694 49),Z7078,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4054 u12 12) u76 76),(R (R Z7811 u64 64) u128 128),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1457,(R (R Z5029 u12 12) u76 76),Z1457,Z1457⟩,⟨Z2178,(R (R Z6446 u64 64) u128 128),Z2178,Z2178⟩,⟨(R Z2866 u64 64),Z7238,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z986,Z4550,Z986,Z986⟩,⟨Z1590,Z5287,Z1590,Z1590⟩,⟨(R u109 Z2324 109),Z6752,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3078 u64 64),Z7469,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z7636,(R u65 Z63 65)⟩,⟨Z1150,(R Z4839 u8 8),Z1150,Z1150⟩,⟨Z1878,(R Z5578 u87 87),Z1878,Z1878⟩,⟨(R u49 Z2579 49),(R Z6943 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z333,Z3795,Z7736,Z333⟩,⟨(R u26 Z1322 26),(R (R (R Z4961 u12 12) u22 22) u76 76),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2047,Z5842,Z2047,Z2047⟩,⟨(R u62 Z2751 62),Z7113,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4100 u12 12) u76 76),(R (R Z7836 u64 64) u128 128),(R Z747 u16 16)⟩,⟨Z1489,(R (R Z5048 u12 12) u76 76),Z1489,Z1489⟩,⟨(R u43 Z2224 43),Z6534,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2892 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z1003,Z4612,Z1003,Z1003⟩,⟨Z1625,(R Z5335 u87 87),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6802,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7488 u64 64) u128 128),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,Z7655,(R u65 Z126 65)⟩,⟨Z1166,(R Z4873 u8 8),Z1166,Z1166⟩,⟨(R u109 Z1924 109),Z5708,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2646,(R Z6987 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u80 Z399 80),Z3859,(R (R Z7758 u64 64) u128 128),(R u80 Z399 80)⟩,⟨Z1388,(R (R Z4993 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2077,(R Z6058 u70 70),Z2077,Z2077⟩,⟨Z2795,Z7155,Z2795,Z2795⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4230,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1515,(R Z5221 u22 22),Z1515,Z1515⟩,⟨(R u107 Z2241 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u26 Z2959 26) 62),Z7418,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z1025,Z4712,Z1025,Z1025⟩,⟨(R Z1673 u128 128),Z5381,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u80 Z2474 80),(R (R Z6828 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3232 u64 64),(R (R Z7521 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z186,Z3641,Z7676,Z186⟩,⟨Z1243,(R (R (R Z4923 u12 12) u76 76) u87 87),Z1243,Z1243⟩,⟨Z1970,Z5756,Z1970,Z1970⟩,⟨Z2667,(R (R (R Z7015 u64 64) u70 70) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u43 Z531 43),Z3885,(R (R Z7781 u64 64) u128 128),(R u43 Z531 43)⟩,⟨Z1410,(R (R Z5011 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2096,Z6304,Z2096,Z2096⟩,⟨(R Z2837 u87 87),Z7194,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4388 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1574,Z5264,Z1574,Z1574⟩,⟨(R u45 Z2300 45),(R (R Z6711 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3018 43),Z7445,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1041,(R (R (R Z4748 u8 8) u12 12) u76 76),Z1041,Z1041⟩,⟨Z1774,(R Z5484 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z6856,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,(R (R Z7556 u64 64) u128 128),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36821 ok36821)
