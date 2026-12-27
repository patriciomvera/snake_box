import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s36261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 792721505279934484) (lf 57349)) (node (lf 3959676955) (lf 900819991971561526) (lf 9003056057440805912656) (lf 3959676955)) (node (lf 1144019321196298398) (lf 1135023662652096540) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14832804045) (lf 116011228725310) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869320014209030) (lf 3440955) (lf 1062942981286101034) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 7379382255796850196496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560226109437932765320) (lf 927833887450071080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 129756533555308) (lf 1892455) (lf 1892455))) (node (node (lf 43432789794827) (lf 3342701) (lf 1044936279626416164) (lf 43432789794827)) (node (lf 24741897609229) (lf 756688302966538264) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 139652204838996) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438291535) (lf 8707655911099364409352) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1946361877) (lf 548892) (lf 9003083058147849257002) (lf 1946361877)) (node (lf 135802102669491) (lf 900806791724777500) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023647) (lf 9372081006510169096264) (lf 2023647) (lf 2023647)) (node (lf 1693418338862825560) (lf 8560036924712169029644) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1597579) (lf 3375389) (lf 828755799856988180) (lf 1597579)) (node (lf 10551960982613777399830) (lf 1144016570873266234) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 102265185058846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 116010826104868) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 6198790635083801870468) (lf 3408201) (lf 104465953980478) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 86871082516496) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 113261241024556) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274569) (lf 720652915320127496) (lf 7047274569) (lf 7047274569))) (node (node (lf 9346855575561) (lf 3391869) (lf 8707628905994274553894) (lf 9346855575561)) (node (lf 11879686285) (lf 9297870665461944008728) (lf 11879686285) (lf 11879686285)) (node (lf 14027432081) (lf 9298086854736732602422) (lf 14027432081) (lf 14027432081)) (node (lf 16040730801) (lf 9002893888271801679880) (lf 16040730801) (lf 16040730801))) (node (node (lf 1677910035) (lf 123158389325852) (lf 8560226095687728234544) (lf 1677910035)) (node (lf 101717107875993) (lf 1144006672784883740) (lf 101717107875993) (lf 101717107875993)) (node (lf 729113) (lf 1004392885984198664) (lf 729113) (lf 729113)) (node (lf 16980598971) (lf 8560081960708442816524) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 7674701299961603538964) (lf 10000343173)) (node (lf 123705863954585) (lf 1135017068199903304) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172895966150788) (lf 9371783745845017919518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1044957720237375526) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3490133) (lf 1062977066146562152) (lf 11476885643)) (node (lf 97318121808009) (lf 102264245534736) (lf 97318121808009) (lf 97318121808009)) (node (lf 8117504253868195217548) (lf 138550679928886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960491) (lf 9002677715489687502856) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059469) (lf 13087408144) (lf 8560172046994641551398) (lf 114908697059469)) (node (lf 11879686313) (lf 139648178307096) (lf 11879686313) (lf 11879686313)) (node (lf 121510599237829) (lf 9298077849736501100602) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662515) (lf 6051198665889813790732) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 13087637548) (lf 9002947954557074407474) (lf 1253401)) (node (lf 12550824107) (lf 1008906378532012060) (lf 12550824107) (lf 12550824107)) (node (lf 614427) (lf 950352989259120652) (lf 614427) (lf 614427)) (node (lf 2072813) (lf 8781505939988143390732) (lf 2072813) (lf 2072813)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 1062939682751217700) (lf 13355786375)) (node (lf 1351717) (lf 1135023662652096579) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 9371954882630858309662) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 950367285326413872) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017453136398098436) (lf 3539297) (lf 9002776810074652622884) (lf 81000834017453136398098436)) (node (lf 10994736881380184383522) (lf 1008885487811166224) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8781650092566125297862) (lf 112163608428616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845393964) (lf 8560027915313891016712) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7674638247921714299016) (lf 89620398735384) (lf 855785095679164458) (lf 7674638247921714299016)) (node (lf 8929061901273685835922) (lf 7822320290746845429784) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 1008919572671742016) (lf 729111) (lf 729111)) (node (lf 134706416615636) (lf 1062937482385784844) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 119309428007061) (lf 13690830883) (lf 1098992670636671056) (lf 119309428007061)) (node (lf 35738356244511) (lf 139646432968732) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 950356288330924052) (lf 2056347) (lf 2056347)) (node (lf 2089185) (lf 101165808336910) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 1062937482922655764) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 954870335600754742) (lf 9003083094431732973676) (lf 12550627475)) (node (lf 175926223028272) (lf 1144052852273938460) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 129756533358700) (lf 794719) (lf 794719))) (node (node (lf 110510650499207) (lf 3375425) (lf 855780696961564720) (lf 110510650499207)) (node (lf 127005875298439) (lf 9371630615761105649680) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 1144006672785080360) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1044957721847988286) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 3482023) (lf 7674701308757696561188) (lf 87420906365067)) (node (lf 59926672416805) (lf 83567178907672) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858316945) (lf 837769590544482358) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040943823) (lf 8707664918298619166728) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946329093) (lf 102265520603164) (lf 8781451916583824146480) (lf 1946329093)) (node (lf 135802102669479) (lf 1008893184392282140) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 9372081008709192351820) (lf 2023575) (lf 2023575)) (node (lf 206715971502168) (lf 6567806579146423091212) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 1089541) (lf 3490077) (lf 8707655917696434176020) (lf 1089541)) (node (lf 88521357615247) (lf 112161125400640) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907840344261) (lf 113260301500446) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101206689) (lf 950373881590972452) (lf 15101206689) (lf 15101206689))) (node (node (lf 7379454317793767399558) (lf 3457357) (lf 129754721419372) (lf 7379454317793767399558)) (node (lf 57727649128457) (lf 8264852992934283558928) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551661581) (lf 139649520484396) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 7674476113383164837896) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898505) (lf 3539325) (lf 7010555472807673069606) (lf 44531361898505)) (node (lf 15906218149) (lf 94568200896536) (lf 15906218149) (lf 15906218149)) (node (lf 15101206673) (lf 9298167919530025418806) (lf 15101206673) (lf 15101206673)) (node (lf 1941713) (lf 9002947931467330224136) (lf 1941713) (lf 1941713))) (node (node (lf 2080563219) (lf 139651063988252) (lf 9003083061446384140336) (lf 2080563219)) (node (lf 12416516248) (lf 524316) (lf 12416516248) (lf 12416516248)) (node (lf 15101272265) (lf 116010825875464) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 7674647252368028483596) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 8707800032884510294036) (lf 11074117765)) (node (lf 123156108132504) (lf 927853686511222860) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503794375) (lf 1008893184392560670) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 116010826154026) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 3424599) (lf 1099008062188847212) (lf 15944059559947)) (node (lf 128104447385737) (lf 123154966773776) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898083468) (lf 113262180548666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 792721504474628104) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773263) (lf 107212047908880) (lf 9003074048749571244070) (lf 97317584773263)) (node (lf 1466419) (lf 9297978751853001097240) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 918844280247222336) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275853246472) (lf 12214255651) (lf 882809992917844030) (lf 1261056275853246472)) (node (lf 105015911276715) (lf 900822184887795740) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810643) (lf 950367282910494732) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 8707800028486463782924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 792724804620124198) (lf 11208417415)) (node (lf 95119098552453) (lf 1135030259721961539) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135164195684672269221896) (lf 11274813480) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 116010826219570) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3260771) (lf 7231916400593078714404) (lf 95117487743109)) (node (lf 102815948431499) (lf 9298059812248247402512) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 139651399532616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726061) (lf 828753600028393480) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 1008895936929988632) (lf 1062950678538584106) (lf 1204243)) (node (lf 7852040213) (lf 8265060162915189489688) (lf 7852040213) (lf 7852040213)) (node (lf 581655) (lf 1135023662652096576) (lf 581655) (lf 581655)) (node (lf 974963) (lf 6493992581253686394892) (lf 974963) (lf 974963))) (node (node (lf 119309428007049) (lf 14228676692) (lf 1071986466035187820) (lf 119309428007049)) (node (lf 69823350956063) (lf 1008916274136809500) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 1062965520469164052) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 828755799454334990) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 6493992585651732906004) (lf 1335429)) (node (lf 10478164980977407000588) (lf 1144014371850010678) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 21475369008) (lf 756691603112132638) (lf 21475369008) (lf 21475369008)) (node (lf 1843423) (lf 1004393987374891044) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432581) (lf 3506497) (lf 1062946279820984368) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 837748699420655632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893214411) (lf 9371900844932887904296) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 1098994320709419076) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3424633) (lf 9002866882067200196644) (lf 113810124972175)) (node (lf 97318390292621) (lf 954846689523630104) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206735) (lf 918834384642506806) (lf 15101206735) (lf 15101206735)) (node (lf 1144045712696983758) (lf 1044936277747367944) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117108257235077) (lf 109962102112284) (lf 936849889374634032) (lf 117108257235077)) (node (lf 105015642742935) (lf 819747494782369820) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 9371954912317672259668) (lf 5973385289) (lf 5973385289)) (node (lf 8389615723) (lf 7674611223571009454092) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 7674647256766074994708) (lf 4630585349)) (node (lf 105014166282383) (lf 123156241842240) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 139648580960286) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 1062965521542905892) (lf 942181) (lf 942181))) (node (node (lf 2885804043) (lf 3457359) (lf 1062953976402378814) (lf 2885804043)) (node (lf 128104447402149) (lf 756683906530738192) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 9371954890327439704108) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241481) (lf 6493893499862860808200) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398541) (lf 3441023) (lf 828760199111524390) (lf 44533509398541)) (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 918836583665762362) (lf 1728707) (lf 1728707)) (node (lf 1908913) (lf 720654015100207116) (lf 1908913) (lf 1908913))) (node (node (lf 10671562903) (lf 1144021518340046878) (lf 1044936280565940274) (lf 10671562903)) (node (lf 11585104751532957909034) (lf 14227767324) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761939) (lf 1062965519663857672) (lf 761939) (lf 761939)) (node (lf 1711436586065756268) (lf 855785093665898508) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 765702107344224292) (lf 13221798021)) (node (lf 303139) (lf 1135019267223158860) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 7600959365160463040542) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 1062965521945559082) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3490139) (lf 8560036937906308562980) (lf 42333143965709)) (node (lf 6789194545579406164104) (lf 9297978747454954586128) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100949364644900102929465358) (lf 139650460008506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 1044923083607834632) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 89620398440472) (lf 7010555475006696325162) (lf 114908697043081)) (node (lf 102816619585683) (lf 9297996766251510611992) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 1135017065582231616) (lf 134704470204565) (lf 134704470204565)) (node (lf 958565) (lf 765699906978791436) (lf 958565) (lf 958565))) (node (node (lf 88520954929289) (lf 12483584058) (lf 1098982775032021054) (lf 88520954929289)) (node (lf 1523884) (lf 1008908577555300380) (lf 1523884) (lf 1523884)) (node (lf 1827019) (lf 1062972117002059788) (lf 1827019) (lf 1827019)) (node (lf 14093884494345342271550) (lf 9003056020057410568204) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 22541666230281) (lf 3522869) (lf 1062940782262845478) (lf 22541666230281)) (node (lf 1026915284316102818) (lf 1144052856904466556) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128106595147913) (lf 138549740404776) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 950373882530496562) (lf 15638241445) (lf 15638241445))) (node (node (lf 774698310208405636) (lf 3211625) (lf 9002803831672416895012) (lf 774698310208405636)) (node (lf 1053944578930204834) (lf 9371864802941729341456) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535523155985) (lf 138552156323916) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676909) (lf 828755799051681800) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 1144003925751349272) (lf 8560172049193664806954) (lf 12013707411)) (node (lf 169332575600660) (lf 9371900836136794882072) (lf 169332575600660) (lf 169332575600660)) (node (lf 1827033) (lf 1144052852273938496) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 7231862344203410636812) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822186296669536392) (lf 16912769148) (lf 9002947961154144174142) (lf 7969822186296669536392)) (node (lf 69823216672799) (lf 1008918473160097820) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 122606687879206) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 8781451897892126474254) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 7674584206371291693076) (lf 1335431)) (node (lf 1279072873654419468) (lf 954870335869190202) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1663171) (lf 94568603549726) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1004399484933111844) (lf 1843297) (lf 1843297))) (node (node (lf 92919001391241) (lf 3195205) (lf 855781796473192498) (lf 92919001391241)) (node (lf 22542605918217) (lf 927820693310242832) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197963) (lf 102266124582956) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 1099005866588143720) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764490) (lf 3539321) (lf 9003074047650059616292) (lf 927828394321764490)) (node (lf 15906218155) (lf 86871619387416) (lf 15906218155) (lf 15906218155)) (node (lf 14027432137) (lf 1135007169977516086) (lf 14027432137) (lf 14027432137)) (node (lf 16040927441) (lf 7674701293364533772296) (lf 16040927441) (lf 16040927441))) (node (node (lf 954846693886673028) (lf 113254932701212) (lf 8707718983484380266544) (lf 954846693886673028)) (node (lf 9076653869361651925142) (lf 918826688060915740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794713) (lf 950336496316022792) (lf 794713) (lf 794713)) (node (lf 8523833403) (lf 6567833600744187363340) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 936849887495585812) (lf 2483200005)) (node (lf 8191210140627843104910) (lf 918844288233209928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172896167502018) (lf 9297978755151535980574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1099000915631702052) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3375445) (lf 1062957274937262148) (lf 13624254603)) (node (lf 101716168335497) (lf 9371702673355143708688) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724033677) (lf 112162400469046) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 6567707497755597504520) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035389090457605750796) (lf 878285499884830736) (lf 1044936279760633894) (lf 10035389090457605750796)) (node (lf 11215908654132547092496) (lf 113259898847256) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 1144016568389730362) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 7674485122781442850828) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 1134999476013858856) (lf 7674701316454277955634) (lf 12282159251)) (node (lf 12819325107) (lf 837769590141796380) (lf 12819325107) (lf 12819325107)) (node (lf 680011) (lf 122606285062156) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 1062950676525318156) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 855774099891798052) (lf 2617319431)) (node (lf 1351843) (lf 1008922871206674467) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 9298077834343338311710) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 950357389721616432) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 7010528450110397169700) (lf 81000833945388945089052676)) (node (lf 8560118009301034123400) (lf 9297996761853464100880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405532717255) (lf 14227767360) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792233005) (lf 6493992579054663139336) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97317584773257) (lf 819744752580083736) (lf 9002803834970951778346) (lf 97317584773257)) (node (lf 837769598262853778) (lf 954846689523925016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9002984002601856041108) (lf 1008918473160097856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 855771899526365196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715631349909) (lf 1597504) (lf 1098986073566904388) (lf 101715631349909)) (node (lf 16912957612) (lf 113254932676636) (lf 16912957612) (lf 16912957612)) (node (lf 2056403) (lf 122606285127700) (lf 2056403) (lf 2056403)) (node (lf 17114718399) (lf 738678309348737038) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 79790579942186610048679940) (lf 3506487) (lf 101166479573034) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 83572547584016) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 837761893963087912) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 122608298688574) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891447050372) (lf 3178861) (lf 8707664933691781955620) (lf 918828891447050372)) (node (lf 1417261) (lf 9298167898639304491024) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 138552290541646) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 828759097586614280) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 107212987154460) (lf 9002947950159027896362) (lf 1220629)) (node (lf 11437512784544503480342) (lf 10603446300) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728711) (lf 8265096218100487585864) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 6272640659568023879692) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080612379) (lf 17046986878) (lf 8781587035567761784900) (lf 2080612379)) (node (lf 140200551866527) (lf 1008919572671741980) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369885) (lf 122607358967856) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 9002947934765865107470) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 801728704534691860) (lf 90117)) (node (lf 10671579283) (lf 918834390481076278) (lf 9003074071839315427408) (lf 10671579283)) (node (lf 139650796044446) (lf 1144030862041055260) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980353237) (lf 122608298491966) (lf 16980353237) (lf 16980353237))) (node (node (lf 79791760605869320014209028) (lf 3211583) (lf 1098971778305130538) (lf 79791760605869320014209028)) (node (lf 100616656707719) (lf 7526956208386795044880) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262138234951729288) (lf 954855485616947240) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 129757338861676) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794823) (lf 3162479) (lf 1062950678135930916) (lf 43432789794823)) (node (lf 59926403964965) (lf 10200776728) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644407632368042000) (lf 138553498501216) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1648386740300103782) (lf 828760197098258440) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 46731190542357) (lf 1597468) (lf 828760199782613040) (lf 46731190542357)) (node (lf 105015777091751) (lf 918821190502694940) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 9298086866831360507980) (lf 1826967) (lf 1826967)) (node (lf 206716105818216) (lf 8707610877302113878028) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 1335443) (lf 3391773) (lf 8707628896098669903892) (lf 1335443)) (node (lf 10551960982613777399822) (lf 1144021520219095098) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 10603724830) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 122607895871524) (lf 15101305041) (lf 15101305041))) (node (node (lf 7379382255801213173892) (lf 3424585) (lf 107764488863812) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 6715326490739862650896) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 116559775957036) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274537) (lf 6272523563778688778248) (lf 7047274537) (lf 7047274537))) (node (node (lf 26939175854093) (lf 3416479) (lf 9002776811174164250662) (lf 26939175854093)) (node (lf 15906250925) (lf 9371657641756916432920) (lf 15906250925) (lf 15906250925)) (node (lf 15101206729) (lf 8265096208204882935862) (lf 15101206729) (lf 15101206729)) (node (lf 1941737) (lf 8560226073697495678984) (lf 1941737) (lf 1941737))) (node (node (lf 2080579607) (lf 138549404860444) (lf 8707908134668730171440) (lf 2080579607)) (node (lf 101717040758936) (lf 11543085084) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101272277) (lf 1004393985495842824) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 8707655913298387664908) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 9002866873271107174420) (lf 11074084997)) (node (lf 123705863954577) (lf 1135017065582231619) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 900806791725056030) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1062965521677123622) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3539285) (lf 1071984265401319528) (lf 13624500363)) (node (lf 128104984289445) (lf 9664200720) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707800064226900869260) (lf 139650191573046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 738678308946083848) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417992841) (lf 878301992559493136) (lf 9002893904764476096550) (lf 88520417992841)) (node (lf 11879686289) (lf 819738699360550936) (lf 11879686289) (lf 11879686289)) (node (lf 134705007239381) (lf 8265096210403906191418) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880243) (lf 6272559594774731063308) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261021641035644936) (lf 878301994438541356) (lf 8781695112063214223410) (lf 1261021641035644936)) (node (lf 12550824091) (lf 1135007169977434140) (lf 12550824091) (lf 12550824091)) (node (lf 1007643) (lf 1004396184787566604) (lf 1007643) (lf 1007643)) (node (lf 2072797) (lf 8560172032700990390284) (lf 2072797) (lf 2072797)))) (node (node (node (lf 10134610055) (lf 3195187) (lf 1071946882005975076) (lf 10134610055)) (node (lf 3020234789) (lf 1144030866671910996) (lf 3020234789) (lf 3020234789)) (node (lf 57729259970569) (lf 9372080983420424912926) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1044957720908464176) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743115) (lf 3162467) (lf 6567833613938326896676) (lf 95117487743115)) (node (lf 10994736873683535806474) (lf 1134986279256588304) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8191291231262545068174) (lf 116561655005256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824868412175078228012) (lf 9002749773083725561864) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7674638256168252850316) (lf 107212584779800) (lf 882806693443436586) (lf 7674638256168252850316)) (node (lf 3422855189) (lf 9298059816646293913624) (lf 3422855189) (lf 3422855189)) (node (lf 974931) (lf 1135020364117164096) (lf 974931) (lf 974931)) (node (lf 1135041812513980628) (lf 1071944681640542220) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101715631349897) (lf 13690830915) (lf 1062977067757174888) (lf 101715631349897)) (node (lf 69823350956091) (lf 918844280247222300) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 116010825973780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072801) (lf 936836692953399310) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 1071944682177413140) (lf 1106053)) (node (lf 12550627467) (lf 1008906383028650038) (lf 12550627467) (lf 12550627467)) (node (lf 21475369022) (lf 92369580261406) (lf 21475369022) (lf 21475369022)) (node (lf 778319) (lf 129757338665068) (lf 778319) (lf 778319))) (node (node (lf 92919001325703) (lf 3408193) (lf 882802294725836848) (lf 92919001325703)) (node (lf 819747502366670982) (lf 711647907975233552) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302231115) (lf 7822320299542938452008) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 1098994320306765886) (lf 7449927719) (lf 7449927719))) (node (node (lf 113809185431691) (lf 3252619) (lf 8560145024297365651492) (lf 113809185431691)) (node (lf 59926672416781) (lf 900803493189877784) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 8264979114614571089974) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 9002812823478508863496) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704491029) (lf 107214866432028) (lf 9002812845468741419056) (lf 5704491029)) (node (lf 105015642841255) (lf 1134993975837704220) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 9298113889528636407886) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056315) (lf 828755799320117260) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3522845) (lf 9002803822876323872788) (lf 872488965)) (node (lf 105014166282395) (lf 112163272884288) (lf 105014166282395) (lf 105014166282395)) (node (lf 112713432342661) (lf 116558836432926) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 1004417077119418404) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454317793767399556) (lf 3359055) (lf 130854233047150) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 9297870661063897497616) (lf 97318121824421) (lf 97318121824421)) (node (lf 59929625468941) (lf 7527172396562072010796) (lf 59929625468941) (lf 59929625468941)) (node (lf 15638257865) (lf 8707493781512778776584) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 3359103) (lf 8560081975002093977638) (lf 44533509398543)) (node (lf 130303739076749) (lf 6862963498122637312024) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9371954895824997842998) (lf 1728595) (lf 1728595)) (node (lf 1941681) (lf 9003056017858387312648) (lf 1941681) (lf 1941681))) (node (node (lf 2080563207) (lf 10940039198) (lf 855785096216035378) (lf 2080563207)) (node (lf 1531963) (lf 13422362652) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 122607895642120) (lf 15101272217) (lf 15101272217)) (node (lf 16846250171) (lf 8560090967907697573900) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 9002947938064399990804) (lf 13221601413)) (node (lf 123156108132496) (lf 954875282128011340) (lf 123156108132496) (lf 123156108132496)) (node (lf 13490512007) (lf 1134993975837982750) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 950367284923760682) (lf 1925315) (lf 1925315))) (node (node (lf 42332338626571) (lf 3490135) (lf 6272640672762163413028) (lf 42332338626571)) (node (lf 101716705222793) (lf 138548129792016) (lf 101716705222793) (lf 101716705222793)) (node (lf 61028331806735) (lf 116560715481146) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 101165808287752) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817679) (lf 1008913528579162128) (lf 9003083055948826001446) (lf 114909770817679)) (node (lf 3959873587) (lf 9371765728147973521432) (lf 3959873587) (lf 3959873587)) (node (lf 134705007206597) (lf 927851479636181056) (lf 134705007206597) (lf 134705007206597)) (node (lf 958579) (lf 8707529812508821061644) (lf 958579) (lf 958579))) (node (node (lf 88520954929301) (lf 12214362166) (lf 936853188446388286) (lf 88520954929301)) (node (lf 138001528610995) (lf 918836583665713180) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810635) (lf 950373879980359692) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529118) (lf 9002947933666353479692) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 101166211137574) (lf 13356032135)) (node (lf 125905692598437) (lf 1135030264486920288) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527523827993837576) (lf 113260972589096) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906709733) (lf 122607895986226) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 3309923) (lf 7674638258362913259556) (lf 112709673787525)) (node (lf 129205167038635) (lf 9371846788543219826704) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 113263388508236) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 7674593206973476683784) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422724115) (lf 1008913529116033048) (lf 1098979475557613610) (lf 3422724115)) (node (lf 169328146415636) (lf 9298077831044803428376) (lf 169328146415636) (lf 169328146415636)) (node (lf 974871) (lf 1144030862041055296) (lf 974871) (lf 974871)) (node (lf 1040503) (lf 6567779557548658819084) (lf 1040503) (lf 1040503))) (node (node (lf 6789122479188201341064) (lf 15033720928) (lf 1099008063799459948) (lf 6789122479188201341064)) (node (lf 34638576148511) (lf 1135017065582231580) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389402717) (lf 1098994317488193556) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 828759097989267470) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 828752501322055700) (lf 1597573)) (node (lf 1279072873654468628) (lf 102265520652346) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 565315) (lf 7822176178857304195102) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 950352990869733412) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454789) (lf 3522881) (lf 1071953479075741744) (lf 92918464454789)) (node (lf 1035927981061849222) (lf 79169132396560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772262603) (lf 9371954888128416448552) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1062965524495695952) (lf 16577847527) (lf 16577847527))) (node (node (lf 711647915559436422) (lf 3449251) (lf 8707745998485074772004) (lf 711647915559436422)) (node (lf 11611234469) (lf 1008889885857382424) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573265) (lf 927841584031465526) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958125) (lf 1062950676256882696) (lf 1958125) (lf 1958125))) (node (node (lf 83572884127876) (lf 112161125400604) (lf 1044936280431722544) (lf 83572884127876)) (node (lf 135802505322663) (lf 837761893560287260) (lf 135802505322663) (lf 135802505322663)) (node (lf 729173) (lf 9372081013107238862932) (lf 729173) (lf 729173)) (node (lf 8389615675) (lf 8560054939110678544396) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 8707664924895688933396) (lf 1409392645)) (node (lf 105014032031887) (lf 123158389325888) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 6863008537417445982238) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 1062972118612672548) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 3539279) (lf 1071961175657136190) (lf 9597722763)) (node (lf 101716705222823) (lf 7527028265980833103888) (lf 101716705222823) (lf 101716705222823)) (node (lf 130305886871749) (lf 102266795671606) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241449) (lf 7674485120582419595272) (lf 15638241449) (lf 15638241449))) (node (node (lf 44533509398537) (lf 3473791) (lf 8560090982201348735014) (lf 44533509398537)) (node (lf 35737416605737) (lf 102264782405656) (lf 35737416605737) (lf 35737416605737)) (node (lf 1990867) (lf 954865381221597242) (lf 1990867) (lf 1990867)) (node (lf 15638077617) (lf 6493893502061884063756) (lf 15638077617) (lf 15638077617))) (node (node (lf 10268893319) (lf 819747502097350696) (lf 1062950679075455026) (lf 10268893319)) (node (lf 11585104751532957909018) (lf 15033171996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761931) (lf 1062972116733624328) (lf 761931) (lf 761931)) (node (lf 1711436586065756252) (lf 882806691430170636) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 7231862348606289805445) (lf 3244331) (lf 792723705108496420) (lf 7231862348606289805445)) (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 7822320294045380313118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 1062972119015325738) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3318163) (lf 6494019616045590200356) (lf 42334217707533)) (node (lf 8560118009301034123428) (lf 9371765723749927010320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929432590) (lf 13422362688) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 1062937482117349384) (lf 15772246187) (lf 15772246187))) (node (node (lf 97317584773261) (lf 107212584484888) (lf 7231916403891613597738) (lf 97317584773261)) (node (lf 133603213631667) (lf 9371783742546483036184) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406084) (lf 1144024264971190336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958549) (lf 792721504743063564) (lf 958549) (lf 958549))) (node (node (lf 101715631349911) (lf 12482797626) (lf 936856486981271620) (lf 101715631349911)) (node (lf 16912957612) (lf 1144016568389681180) (lf 16912957612) (lf 16912957612)) (node (lf 2056415) (lf 1098994316951322636) (lf 2056415) (lf 2056415)) (node (lf 17114816703) (lf 9003074034455920082956) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 1098969579281874982) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 684626310076760080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 139649252048936) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1044951123972915250) (lf 16443613413) (lf 16443613413))) (node (node (lf 918813498284261508) (lf 3228009) (lf 828760198977306660) (lf 918813498284261508)) (node (lf 1053936882281627786) (lf 9298086833846011674640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 139651667968076) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484301) (lf 7674611221371986198536) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 1143997876692082712) (lf 8707746001783609655338) (lf 12013723795)) (node (lf 1499191) (lf 9371954879332323426328) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 7822338331533634011208) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 7674584201973245181964) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969822190145161576584) (lf 16912449603) (lf 8781695118660283990078) (lf 7969822190145161576584)) (node (lf 11732696719070832541726) (lf 1135019264605519900) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6241820701) (lf 116009886548010) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 936849887092932622) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 8707601874500905631764) (lf 1597575)) (node (lf 1302559) (lf 1008908582051905594) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 6715389548831227346974) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 950357388916310052) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187435657) (lf 3227973) (lf 936846589766008882) (lf 110511187435657)) (node (lf 57727112241189) (lf 1008885487810871312) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246155) (lf 11543248940) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 1099005867393450088) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394321764486) (lf 3187075) (lf 6494019617145101828134) (lf 927828394321764486)) (node (lf 11879686309) (lf 6862900447727854010392) (lf 11879686309) (lf 11879686309)) (node (lf 114912724066449) (lf 1144014369366474806) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040927409) (lf 8707718961494147710984) (lf 16040927409) (lf 16040927409))) (node (node (lf 116558232961156) (lf 116559171977244) (lf 7674728336952530599984) (lf 116558232961156)) (node (lf 9076626847213796245654) (lf 954855485616750620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 1004379691844468744) (lf 6510288921) (lf 6510288921)) (node (lf 17114833147) (lf 828759097855049740) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 1062950677062189076) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 927851487487967304) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7822338331541218279556) (lf 9371765731446508404766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 950352991003951142) (lf 1990885) (lf 1990885))) (node (node (lf 10403045515) (lf 3391829) (lf 1044949473497514064) (lf 10403045515)) (node (lf 128105521160359) (lf 94567664025616) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629957) (lf 113261912113206) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 828743704423596040) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 107212047613968) (lf 1062950678270148646) (lf 79724190736521)) (node (lf 1369129474381414440) (lf 116558433779736) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102762974726248130400632900) (lf 8265042167208377647162) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 8707502790911056789516) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546503) (lf 1144006675268616232) (lf 8560145031993947045938) (lf 10671546503)) (node (lf 12819325099) (lf 100059853537308) (lf 12819325099) (lf 12819325099)) (node (lf 1007699) (lf 950349690724188172) (lf 1007699) (lf 1007699)) (node (lf 16980599029) (lf 1071957875780075532) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2617368583) (lf 3211569) (lf 882795697656070180) (lf 2617368583)) (node (lf 1368227) (lf 1008922871206674499) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 9298086841542593069086) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 116010826203184) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 7231889378995314442276) (lf 81000834017446539126980612)) (node (lf 8560118009301034107016) (lf 900799095143661584) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113813078204559) (lf 15033172032) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590604) (lf 6567779555349635563528) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114909770817673) (lf 878301993096364056) (lf 828760199379959850) (lf 114909770817673)) (node (lf 1089973376620322978) (lf 1008889885857677336) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002017000365523092) (lf 1135019264605519936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 882793497290637324) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119307817394325) (lf 13422362659) (lf 1044949475108126800) (lf 119307817394325)) (node (lf 2064556) (lf 116553870213148) (lf 2064556) (lf 2064556)) (node (lf 1728667) (lf 950349691261059092) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 765699907113009166) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760533807327459983364) (lf 3522871) (lf 882798996190953514) (lf 79791760533807327459983364)) (node (lf 10846928731713944436742) (lf 6715299469142098378768) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107668906121) (lf 9371783751342576058408) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 116011631575108) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401540) (lf 3195245) (lf 855785095276511268) (lf 918828891648401540)) (node (lf 26941055131685) (lf 9371954874934276915216) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388905489) (lf 139651802185806) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 7010555456314998652936) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1677893651) (lf 107213658325020) (lf 8707908131370195288106) (lf 1677893651)) (node (lf 105015777091763) (lf 819741997224149020) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023635) (lf 9298113886230101524552) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 6494001588452941152268) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378259) (lf 17046683715) (lf 9002947964452679057476) (lf 1946378259)) (node (lf 140200551833759) (lf 1135020364117164060) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 116010423418930) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 9003083042754686468110) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 101165808386068) (lf 90119)) (node (lf 10671579275) (lf 918841538581725238) (lf 9003074085033454960744) (lf 10671579275)) (node (lf 139650796011678) (lf 1135030259721961500) (lf 139650796011678) (lf 139650796011678)) (node (lf 16980353229) (lf 116011631378500) (lf 16980353229) (lf 16980353229))) (node (node (lf 84122371432583) (lf 3244351) (lf 801737501433020464) (lf 84122371432583)) (node (lf 127005875314855) (lf 8264825971336519286800) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769480) (lf 1008898681950699560) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986815079) (lf 134154580066420) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961376916589078724614) (lf 3244399) (lf 1071957877390688292) (lf 9961376916589078724614)) (node (lf 59926403964941) (lf 819738698689249304) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 139653010145376) (lf 123709085573325) (lf 123709085573325)) (node (lf 1648378493627318350) (lf 7674647250169005228040) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1677893637) (lf 100066497314844) (lf 8560090987698906873904) (lf 1677893637)) (node (lf 135802505339063) (lf 927828389891653660) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023623) (lf 9298167931624653324364) (lf 2023623) (lf 2023623)) (node (lf 206716105818200) (lf 9002758782482003574796) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 1597587) (lf 3440925) (lf 6567833605142233874452) (lf 1597587)) (node (lf 10551960982613777367054) (lf 109962102112320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 109961766567966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101304993) (lf 950363985986175012) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379454313395251101828) (lf 3457353) (lf 114361558630480) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 6862900443329807499280) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 123156845821996) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258185) (lf 6493884492663606050824) (lf 7047258185) (lf 7047258185))) (node (node (lf 44531361898509) (lf 3441021) (lf 6567833615037838524454) (lf 44531361898509)) (node (lf 130304007577741) (lf 756688304577249304) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 9298113876334496874550) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906709713) (lf 8707800026287440527368) (lf 15906709713) (lf 15906709713))) (node (node (lf 1677910023) (lf 138551552344092) (lf 9003056039848619868208) (lf 1677910023)) (node (lf 12416630952) (lf 12214255644) (lf 12416630952) (lf 12416630952)) (node (lf 14564368585) (lf 950352988990685192) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 9002803818478277361676) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 8707745989688981749780) (lf 13221568645)) (node (lf 123705863905425) (lf 1144024267454660680) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302198343) (lf 918821190502973470) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 950356289807319082) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 1099005863165591656) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 113259361976336) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132620) (lf 12482773050) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 747685508200841224) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015049) (lf 878304191582781456) (lf 8560226090190170095654) (lf 97316511015049)) (node (lf 11879653521) (lf 7379517368183718068248) (lf 11879653521) (lf 11879653521)) (node (lf 134704738771141) (lf 9371954898024021098554) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 6493920523659648335884) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261056275853262868) (lf 918828892922937388) (lf 9003056040948131495986) (lf 1261056275853262868)) (node (lf 16845856947) (lf 1144014369366392860) (lf 16845856947) (lf 16845856947)) (node (lf 104576584825608356753915930) (lf 950357387305697292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549869) (lf 8707745985290935238668) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 1098968479770247204) (lf 11208351879)) (node (lf 2751766533) (lf 1135030259721961507) (lf 2751766533) (lf 2751766533)) (node (lf 57729796874249) (lf 94569274638376) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 1062965522348212272) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 3195235) (lf 828759099465662500) (lf 112709673787531)) (node (lf 90068884532266470469812234) (lf 1143993478645547024) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297806) (lf 123158724870216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944442740780) (lf 6494001586253917896712) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7674638256168252850312) (lf 918841536568459288) (lf 936849888971980842) (lf 7674638256168252850312)) (node (lf 7852154917) (lf 9371846792941266337816) (lf 7852154917) (lf 7852154917)) (node (lf 778263) (lf 1144027563506122816) (lf 778263) (lf 778263)) (node (lf 138554908639444) (lf 1098966279404814348) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 119307817394313) (lf 13691805772) (lf 1071984267011932264) (lf 119307817394313)) (node (lf 35738356211743) (lf 927851479636181020) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 950367283447365652) (lf 1810525) (lf 1810525)) (node (lf 17047716064) (lf 1062937482520002574) (lf 17047716064) (lf 17047716064))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 1098966279941685268) (lf 1138821)) (node (lf 837756402512576650) (lf 1008913531129298998) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028272) (lf 6715371534432717832222) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 134154579869812) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370119) (lf 3440961) (lf 936845490254381104) (lf 110511187370119)) (node (lf 1035927981128999074) (lf 756683904920027152) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7181295691) (lf 7822338313941447966760) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 950373883738456132) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 3375481) (lf 8707718976887310499876) (lf 87420906365063)) (node (lf 59926403915789) (lf 918817891967795224) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 9371783759039157452854) (lf 14027448521) (lf 14027448521)) (node (lf 16040911055) (lf 855785093397463048) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704425477) (lf 10939269148) (lf 855785096081817648) (lf 5704425477)) (node (lf 135802505322675) (lf 1144001175226662940) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 9372081009808703979598) (lf 1777753) (lf 1777753)) (node (lf 8523849851) (lf 7010528436916257636364) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 828760197903564820) (lf 1409359877)) (node (lf 88521357582479) (lf 113260637044800) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377215173) (lf 123155906297886) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 1044951123033391140) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3408207) (lf 134152767930484) (lf 1006739467)) (node (lf 101716168335525) (lf 9371657637358869921808) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344237589254090412032012) (lf 7822320301741961707564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 9002641686692668473352) (lf 15638257833) (lf 15638257833))) (node (node (lf 26939175837705) (lf 3383707) (lf 8707655927592038826022) (lf 26939175837705)) (node (lf 15906218125) (lf 8264916047727113371672) (lf 15906218125) (lf 15906218125)) (node (lf 696403) (lf 9372080996614564446262) (lf 696403) (lf 696403)) (node (lf 15906513073) (lf 9003074032256896827400) (lf 15906513073) (lf 15906513073))) (node (node (lf 3691241495) (lf 13087522846) (lf 882806693980307506) (lf 3691241495)) (node (lf 34638576115755) (lf 13690830876) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 1044951121154342920) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 8707664920497642422284) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 9003074038853966594068) (lf 11074183301)) (node (lf 1008894837821472912) (lf 954875284275494988) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503843527) (lf 1144001175226941470) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 950373881993625642) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932939) (lf 3359067) (lf 6494001601647080685604) (lf 42333143932939)) (node (lf 128105521225897) (lf 139647641436176) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644900102929465414) (lf 123157785346106) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 855771899257929736) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417976457) (lf 1135014318145765392) (lf 6567833617236861780010) (lf 88520417976457)) (node (lf 7717969971) (lf 837753097870065688) (lf 7717969971) (lf 7717969971)) (node (lf 121510330671253) (lf 954873077803057216) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 738678309214519308) (lf 8389566549) (lf 8389566549))) (node (node (lf 84122774184073) (lf 13087719478) (lf 1044939579503476798) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 927843783054671900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 1044951121422778380) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 8707908114877520871436) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 855775199403425830) (lf 7305658333200028598407)) (node (lf 125905424130181) (lf 1144037461594194016) (lf 125905424130181) (lf 125905424130181)) (node (lf 99135754527527676485877768) (lf 116559507521576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 950363986925699122) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552868493) (lf 3342691) (lf 8560081973902582349860) (lf 112711552868493)) (node (lf 129204227498123) (lf 8265060158517142978576) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535523156041) (lf 116561923440716) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484325) (lf 8560036922513145774088) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 1134996726496591896) (lf 8707718980185845383210) (lf 10134659219)) (node (lf 169332575715364) (lf 8265096191712208519192) (lf 169332575715364) (lf 169332575715364)) (node (lf 103367511432038938879508502) (lf 1135030259721961536) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 974951) (lf 828752500785184780) (lf 974951) (lf 974951))) (node (node (lf 7969714099905612644488) (lf 15033983072) (lf 1099009163311087726) (lf 7969714099905612644488)) (node (lf 69823216705591) (lf 1144024264971190300) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321693) (lf 116009483894820) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 7674638246268285353998) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 7010501419716539875348) (lf 1138823)) (node (lf 1279072873654468620) (lf 900827140340645946) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1614019) (lf 8264898036627138740254) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 1004396186398179364) (lf 2089183) (lf 2089183))) (node (node (lf 110510650499205) (lf 3547567) (lf 1098975076840013872) (lf 110510650499205)) (node (lf 1384489) (lf 900799095143366672) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 9372080988917983051816) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1098994321514725456) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600770206283894702214) (lf 3473785) (lf 8707800041680603316260) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 1134990677302804504) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448465) (lf 954863182198341686) (lf 14027448465) (lf 14027448465)) (node (lf 16040960209) (lf 1071957875511640072) (lf 16040960209) (lf 16040960209))) (node (node (lf 954846693886673028) (lf 112163272884252) (lf 1062950678941237296) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 92363272028188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 9372081019704308629600) (lf 5973385241) (lf 5973385241)) (node (lf 8523833459) (lf 8707628891700623392780) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 855785094202769428) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 138551552344128) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840311429) (lf 819741997895434270) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 1071972720797663268) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3211601) (lf 1098982773421408318) (lf 10403029131)) (node (lf 97318121824393) (lf 7600815242275805528080) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 12214337590) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108474212521) (lf 720657313366704136) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035244958226898321416) (lf 3506559) (lf 8781451911086266007590) (lf 10035244958226898321416)) (node (lf 35737416605713) (lf 10201071640) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728659) (lf 1008908577555349562) (lf 1728659) (lf 1728659)) (node (lf 1712305) (lf 6567680478356856487948) (lf 1712305) (lf 1712305))) (node (node (lf 12282175639) (lf 92369916002344) (lf 1071957878330212402) (lf 12282175639)) (node (lf 11585104751532957843482) (lf 16912449564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007709) (lf 950340894631034892) (lf 1007709) (lf 1007709)) (node (lf 1711436586065690716) (lf 936849886958714892) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1105927) (lf 3309867) (lf 801730904363253796) (lf 1105927)) (node (lf 352291) (lf 1144026466477916236) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 9371846796239801221150) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1071972721200316458) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3375457) (lf 6567806592340562624548) (lf 42334217805837)) (node (lf 8560081976655523119240) (lf 837748699823554576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644899552838074382) (lf 13690830912) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 1098966279136378888) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817677) (lf 878288798956634136) (lf 8560081977201117233194) (lf 114909770817677)) (node (lf 133602945163411) (lf 900803493190172696) (lf 133602945163411) (lf 133602945163411)) (node (lf 8117540287063797563540) (lf 927853678659469376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566549) (lf 801728703997820940) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462601) (lf 13087752250) (lf 1044942878038360132) (lf 101715094462601)) (node (lf 2064570) (lf 109955995140124) (lf 2064570) (lf 2064570)) (node (lf 1826971) (lf 950352989393338382) (lf 1826971) (lf 1826971)) (node (lf 17114783983) (lf 9003083041655174840332) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 40134926016521) (lf 3408183) (lf 792727003643379754) (lf 40134926016521)) (node (lf 1026913085091496068) (lf 5829855753602429288464) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912455598217) (lf 819747495453573160) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 1044957721042681906) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 7010564478907416199204) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 9371873810140984098832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523123217) (lf 116562057658446) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980484269) (lf 8707628889501600137224) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013756563) (lf 1144021517937393688) (lf 9002893906963499352106) (lf 12013756563)) (node (lf 34638307680295) (lf 9372080980121890029592) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 9298077857433082495048) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 8707601870102859120652) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969822190145161560200) (lf 16913031292) (lf 9003056047545201262654) (lf 7969822190145161560200)) (node (lf 105015911309471) (lf 1144026463994478620) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369933) (lf 122606956314666) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 1098979473678565390) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 828753600833699860) (lf 1204363)) (node (lf 34636696838159) (lf 1008913531397734458) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 7822194193255813709854) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 1004400584444756004) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261177481) (lf 3293509) (lf 1062947379332612146) (lf 110512261177481)) (node (lf 26940786663433) (lf 1134986279256293392) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 109962706092076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 1099008065611399276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394254614662) (lf 3219847) (lf 6567806593440074252326) (lf 927828394254614662)) (node (lf 97318390243469) (lf 711652308303462424) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206733) (lf 8265060179407863906358) (lf 15101206733) (lf 15101206733)) (node (lf 1958097) (lf 8781505937789120135176) (lf 1958097) (lf 1958097))) (node (node (lf 116558434312324) (lf 116561319460892) (lf 8560172052492199690288) (lf 116558434312324)) (node (lf 9076653869361651826838) (lf 1008898681950502940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729161) (lf 122606285029384) (lf 729161) (lf 729161)) (node (lf 16980599027) (lf 7231916387398939181068) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 1071957876316946452) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 954873083104755784) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 837756396404949022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1004399485067329574) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3424597) (lf 1062963872007028816) (lf 11476787339)) (node (lf 128104447402121) (lf 7527046280379342618640) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 116560447045686) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 7674512142180183867400) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992845) (lf 9663963152) (lf 1098979475289178150) (lf 88520417992845)) (node (lf 1369121227708629008) (lf 123155503644696) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762089264516544363790356) (lf 9371846811632964010042) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 9002650696090946486284) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 1144021519011135528) (lf 9002866889763781591090) (lf 12282224791)) (node (lf 12819325083) (lf 900819985864507420) (lf 12819325083) (lf 12819325083)) (node (lf 679963) (lf 1004392886252634124) (lf 679963) (lf 679963)) (node (lf 16980599021) (lf 1098979473544347660) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 936838893184614436) (lf 9597689991)) (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 9298113863140357341214) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 122607895969840) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017453136398098442) (lf 3490145) (lf 7674611236765148987428) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 918813493921579024) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 16912449600) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788191944845590572) (lf 828752500516749320) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6493974569610265067656) (lf 837759151089598488) (lf 8560090984400371990570) (lf 6493974569610265067656)) (node (lf 1089971177395601554) (lf 1143997876692058136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729159) (lf 1144026463994478656) (lf 729159) (lf 729159)) (node (lf 138554908754148) (lf 936836692819181580) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 101715094446217) (lf 13422362691) (lf 1062963873617641552) (lf 101715094446217)) (node (lf 1564735) (lf 123151745286172) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1004392886789505044) (lf 2056395) (lf 2056395)) (node (lf 2089213) (lf 792721504877281294) (lf 2089213) (lf 2089213)))) (node (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 936842191719497770) (lf 79791760605864921497911300)) (node (lf 10847144912192706764834) (lf 6862873421732043227152) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560262142083443769540) (lf 900812289283194920) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 127557510299752) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3244397) (lf 882806693040783396) (lf 1171471)) (node (lf 26941055131661) (lf 9372080975723843518480) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395921) (lf 123159530176596) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298226494919463764140) (lf 7674638242969750470664) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946329107) (lf 286748) (lf 9003056036550084984874) (lf 1946329107)) (node (lf 101717107957927) (lf 837756396002066460) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728663) (lf 9371900862525073948744) (lf 1728663) (lf 1728663)) (node (lf 1144050111280365750) (lf 6567788564747913576460) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1946378251) (lf 17047249022) (lf 9003074065242245660740) (lf 1946378251)) (node (lf 105015844192414) (lf 1144027563506122780) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305037) (lf 122607493185586) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 738678309751390228) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 936836693356052500) (lf 548871)) (node (lf 12550660251) (lf 954863187500105782) (lf 9003083092232709718120) (lf 12550660251)) (node (lf 175926223028272) (lf 1144037459110920220) (lf 175926223028272) (lf 175926223028272)) (node (lf 1135030266232471756) (lf 114359947386960) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 92918464454791) (lf 3350935) (lf 101166882226224) (lf 92918464454791)) (node (lf 127004935774343) (lf 9297843639466133225488) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443753096) (lf 1134999473396121640) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274567) (lf 134155385372788) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961593089371192508422) (lf 3342703) (lf 1098979475154960420) (lf 9961593089371192508422)) (node (lf 26941055082509) (lf 837753097467166744) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 139654889193596) (lf 14027448525) (lf 14027448525)) (node (lf 17114718443) (lf 8560090965708674318344) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704458261) (lf 107214597963804) (lf 8707664940288851722288) (lf 5704458261)) (node (lf 101717107859607) (lf 954849988058529820) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 9371954907919625748556) (lf 1630359) (lf 1630359)) (node (lf 206716105719896) (lf 6494019602851450667020) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 828759098391920660) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 109964249595968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 112160789856286) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272225) (lf 1004407181514620964) (lf 15101272225) (lf 15101272225))) (node (node (lf 7379454317793297612932) (lf 3391821) (lf 127555698163816) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 711647910256951312) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 138550008840236) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047028777) (lf 828739306377019400) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175854089) (lf 3506557) (lf 828759099599880230) (lf 26939175854089)) (node (lf 11611185293) (lf 9371702677753190219800) (lf 11611185293) (lf 11611185293)) (node (lf 14027399313) (lf 9371900852629469298742) (lf 14027399313) (lf 14027399313)) (node (lf 15906709681) (lf 8781587002582412951560) (lf 15906709681) (lf 15906709681))) (node (node (lf 3691192343) (lf 139648916504604) (lf 9003074054247129382960) (lf 3691192343)) (node (lf 12416630936) (lf 12482723868) (lf 12416630936) (lf 12416630936)) (node (lf 14564368537) (lf 1004399483054063624) (lf 14564368537) (lf 14564368537)) (node (lf 17114816699) (lf 828760197366693900) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 9002893894868871446548) (lf 10000375941)) (node (lf 88521290481808) (lf 1144024269602144328) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893181639) (lf 954849988058808350) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 950357389318963242) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3408215) (lf 1071986464424575084) (lf 1155085)) (node (lf 128105521160357) (lf 116557896908816) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854107422429315212) (lf 112162668904506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 765699906710355976) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 89619861864464) (lf 9003056034351061729318) (lf 114908697059465)) (node (lf 97318323159184) (lf 8264961083723387158552) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307415701) (lf 9372080998813587701818) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 828743704692031500) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056275853262856) (lf 1008913530458210348) (lf 9003074055346641010738) (lf 1261056275853262856)) (node (lf 12550758555) (lf 102258876825628) (lf 12550758555) (lf 12550758555)) (node (lf 1827037) (lf 116010825908236) (lf 1827037) (lf 1827037)) (node (lf 16980484317) (lf 9002893890470824935436) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 765703206855852070) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 1135030262339436640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 100066832859176) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 1098994319367241776) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 3228003) (lf 7010555471708161441828) (lf 112711552835723)) (node (lf 10994736881380117200906) (lf 7527172381168909221904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 138551887888456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484331) (lf 6567788562548890320904) (lf 16980484331) (lf 16980484331))) (node (node (lf 7674638256168252833928) (lf 954870333587488792) (lf 1044936280029069354) (lf 7674638256168252833928)) (node (lf 7852154901) (lf 7822338305145354944536) (lf 7852154901) (lf 7852154901)) (node (lf 974919) (lf 1008922871206674496) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 6272631652368769122316) (lf 2023543) (lf 2023543))) (node (node (lf 119309428072601) (lf 13826023502) (lf 1099005864776204392) (lf 119309428072601)) (node (lf 69823350956087) (lf 954873077803057180) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 950373880517230612) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 1098966279539032078) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 6272631656766815633428) (lf 1204357)) (node (lf 1279038238836817932) (lf 1135014320695902262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 6862945487022662680606) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 134155385176180) (lf 778271) (lf 778271))) (node (node (lf 110512261111943) (lf 3473729) (lf 1044931881311469616) (lf 110512261111943)) (node (lf 1035920284480454790) (lf 9663905808) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214667) (lf 8265096200508301541416) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 1062965523690389572) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3408249) (lf 8781505953182282924068) (lf 113809185431687)) (node (lf 11879686315) (lf 927825091356753944) (lf 11879686315) (lf 11879686315)) (node (lf 114912858284177) (lf 900819985864589366) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718415) (lf 936849886690279432) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235091) (lf 13086752796) (lf 882806693846089776) (lf 117108257235091)) (node (lf 135801968418983) (lf 11274616860) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 9298167936022699835476) (lf 6510288981) (lf 6510288981)) (node (lf 8389615731) (lf 7231889365801174908940) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 7010564470111323176980) (lf 2483101701)) (node (lf 105014166282391) (lf 116561319460928) (lf 105014166282391) (lf 105014166282391)) (node (lf 117111478853765) (lf 138549069316126) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 1044957720103157796) (lf 876645) (lf 876645))) (node (node (lf 2885787659) (lf 3440975) (lf 936853186835775550) (lf 2885787659)) (node (lf 92919941079177) (lf 92368640737296) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 7822338316140471222316) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 720654014831771656) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361882121) (lf 3408255) (lf 9002803832771928522790) (lf 44531361882121)) (node (lf 8707655931444491223180) (lf 9371720692151699734552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 900822184887844922) (lf 1745107) (lf 1745107)) (node (lf 1908945) (lf 5460875833932270125068) (lf 1908945) (lf 1908945))) (node (node (lf 10268893331) (lf 1008913529518686238) (lf 936849889508851762) (lf 10268893331)) (node (lf 11584834533905444192282) (lf 13825064988) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1008925627771322520) (lf 1044957718224109576) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 14020088513050675347548) (lf 8781451896792614846476) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 747687708834709540) (lf 13221666949)) (node (lf 123156108083344) (lf 1008918479804039244) (lf 123156108083344) (lf 123156108083344)) (node (lf 13893165191) (lf 7527172388865490616350) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 1044951123436044330) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3391835) (lf 828753601907441700) (lf 24740957921293)) (node (lf 128105521160329) (lf 819734301314039824) (lf 128105521160329) (lf 128105521160329)) (node (lf 100948774286038799349235726) (lf 138550948364346) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 936836692550746120) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 1144021517400522768) (lf 828759099868315690) (lf 97316510998665)) (node (lf 92487031319406406267060242) (lf 8264979098121896673304) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134705007206549) (lf 1008916274136809536) (lf 134705007206549) (lf 134705007206549)) (node (lf 1024117) (lf 747685508469276684) (lf 1024117) (lf 1024117))) (node (node (lf 101715094462613) (lf 12482723875) (lf 1071961177267748926) (lf 101715094462613)) (node (lf 16980074669) (lf 954865381221548060) (lf 16980074669) (lf 16980074669)) (node (lf 1810587) (lf 1062965519932293132) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 8781695091172493295628) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3506485) (lf 1044926383753330726) (lf 1122313)) (node (lf 774711505958748292) (lf 1144037463741677664) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595147973) (lf 123156577386536) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 950367285460631602) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3178857) (lf 8707655926492527198244) (lf 112711552835717)) (node (lf 837764100167843978) (lf 9298077826646756917264) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412365) (lf 123158993305676) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 6494019600652427411464) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 1135014318682636312) (lf 7674728333653995716650) (lf 10403094675)) (node (lf 169332575715348) (lf 9298113859841822457880) (lf 169332575715348) (lf 169332575715348)) (node (lf 1777875) (lf 1144037459110920256) (lf 1777875) (lf 1777875)) (node (lf 974903) (lf 7010501415318493364236) (lf 974903) (lf 974903))) (node (node (lf 7969822190145161576596) (lf 16912449571) (lf 8707746012778725933118) (lf 7969822190145161576596)) (node (lf 69823216705567) (lf 954875276826345500) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 122606553661476) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 8707655914397899292686) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 7231862348601457147924) (lf 1204359)) (node (lf 10478164980977407000588) (lf 918841538850160698) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 9371702681051725103134) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 950356289404665892) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370117) (lf 3178821) (lf 101167016443954) (lf 110511187370117)) (node (lf 26940786663461) (lf 918813493921284112) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 100067101294636) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 1062977069569114216) (lf 16040911015) (lf 16040911015))) (node (node (lf 927820697673220230) (lf 3506553) (lf 9002947946860493013028) (lf 927820697673220230)) (node (lf 11611234445) (lf 1143997876691763224) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556937) (lf 1008906378532094006) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958121) (lf 1098979473275912200) (lf 1958121) (lf 1958121))) (node (node (lf 116558434312338) (lf 113254932439068) (lf 1098979475960266800) (lf 116558434312338)) (node (lf 9076653869361651925158) (lf 900812289282998300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 116009886015530) (lf 6510288969) (lf 6510288969)) (node (lf 8523833451) (lf 9002776796880513089548) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 882806691967041556) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 139648916504640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 7822239229252087496734) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 1098994318561935396) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3293521) (lf 936856485370658884) (lf 11476770955)) (node (lf 128104984289447) (lf 8264898028930557345808) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323589) (lf 109963377180726) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638012073) (lf 6051198663690790535176) (lf 15638012073) (lf 15638012073))) (node (node (lf 10035389073414974177288) (lf 3539327) (lf 936849888703545382) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 109961363914776) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 1135009369000771642) (lf 1744981) (lf 1744981)) (node (lf 1071986469257216176) (lf 828740406157099020) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10671546515) (lf 1008913530189774888) (lf 1098979476094484530) (lf 10671546515)) (node (lf 11585104749883086422042) (lf 17046683676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761883) (lf 116009215295500) (lf 761883) (lf 761883)) (node (lf 1711436585663037532) (lf 1044936278015803404) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 101166076919844) (lf 1006706695)) (node (lf 417827) (lf 1144026468625399884) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 8265060166213724373022) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1098994318964588586) (lf 7315726437) (lf 7315726437))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 828755800930730020) (lf 80999653353768227677749252)) (node (lf 8560118005452542083208) (lf 8264979093723850162192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 131405666967695) (lf 13825065024) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 6125057697579801018376) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559501) (lf 13087473688) (lf 8707655929791062081578) (lf 114910844559501)) (node (lf 133603213598867) (lf 927825091357048856) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406036) (lf 954875276826345536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 101165808320524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88520954912905) (lf 1335360) (lf 1062957276547874884) (lf 88520954912905)) (node (lf 16912957612) (lf 112155286831132) (lf 16912957612) (lf 16912957612)) (node (lf 1728715) (lf 116009215361044) (lf 1728715) (lf 1728715)) (node (lf 17114783935) (lf 720657313769357326) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 40134926082057) (lf 3424567) (lf 801734202898137130) (lf 40134926082057)) (node (lf 1026915284114751620) (lf 6346364587667236257808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 9371765736944066543656) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1062965522482430002) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891648401546) (lf 3342697) (lf 7674647265562168016932) (lf 918828891648401546)) (node (lf 1053944578863022218) (lf 9371900831738748370960) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 123159127523406) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906480301) (lf 9002776794681489833992) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 89620801110044) (lf 8707800044979138199594) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 756691601501437980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777815) (lf 9371864833728054919240) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 9002749775282748817420) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 17046683683) (lf 8707800059272789360708) (lf 1269787)) (node (lf 140200551866551) (lf 954876376337989660) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241755165) (lf 116010289201200) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 8781505941087655018510) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 6494019607249497178132) (lf 1335435)) (node (lf 10551960965571011592206) (lf 1135014320964337722) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943860034904130) (lf 100066161770526) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348688) (lf 101166076289060) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261243017) (lf 3342661) (lf 1098976176351641650) (lf 110512261243017)) (node (lf 57727649128487) (lf 1143993478645252112) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 112161729380396) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 5239505895649074839560) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3375485) (lf 828755801064947750) (lf 1187857)) (node (lf 130304007577765) (lf 8264852997332330070040) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 9298077847537477845046) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958065) (lf 7674728314962298044424) (lf 1958065) (lf 1958065))) (node (node (lf 1237015) (lf 123156241842204) (lf 8707746005082144538672) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1134999473395925020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 950349690455752712) (lf 5973286937) (lf 5973286937)) (node (lf 16980599019) (lf 7674638245168773726220) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 1098979474081218580) (lf 9463472261)) (node (lf 88521357598865) (lf 1135017065582231587) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412670170696942895236) (lf 9297996769550045495326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 122607895887910) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3473749) (lf 1098992669026058320) (lf 13624270987)) (node (lf 101716705222821) (lf 100065222246416) (lf 101716705222821) (lf 101716705222821)) (node (lf 8707854109071898132676) (lf 123157516910646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 8707529810309797806088) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015053) (lf 9664225296) (lf 7674728331454972461094) (lf 97316511015053)) (node (lf 97318390276241) (lf 138548666662936) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400632852) (lf 8265060181606887161914) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 720657313635139596) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 11544059948) (lf 8707746006181656166450) (lf 12282159239)) (node (lf 16845889723) (lf 954863182198259740) (lf 16845889723) (lf 16845889723)) (node (lf 1007691) (lf 950350790235832332) (lf 1007691) (lf 1007691)) (node (lf 2072821) (lf 8707718963693170966540) (lf 2072821) (lf 2072821)))) (node (node (node (lf 11208302727) (lf 3309873) (lf 1044925284241702948) (lf 11208302727)) (node (lf 1466531) (lf 1135023662652096547) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 9371900839435329765406) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 1004407182319927344) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 8707628904894762926116) (lf 81000834017453136196747268)) (node (lf 10994520700901422022666) (lf 927820693310537744) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405532684431) (lf 17046683712) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429720636300764741676) (lf 7674584199774221926408) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7674566190327676371080) (lf 878304192119652376) (lf 8707664936990316838954) (lf 7674566190327676371080)) (node (lf 1089973376418857106) (lf 7527172385566955733016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974937) (lf 954876376337989696) (lf 974937) (lf 974937)) (node (lf 138554908754132) (lf 1044923083876270092) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 119307280490633) (lf 13423370312) (lf 1071971072872398928) (lf 119307280490633)) (node (lf 35738356244535) (lf 138546787123228) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 950352989795991572) (lf 1663131) (lf 1663131)) (node (lf 17114833121) (lf 801728704132038670) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 1044928582776586282) (lf 79791760605869319544422404)) (node (lf 10847144904496058220550) (lf 684626312492679184) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7969930299079227113608) (lf 918826688061112360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 127558315606120) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789811215) (lf 3309933) (lf 936849888569327652) (lf 43432789811215)) (node (lf 59926672416811) (lf 711652306021744664) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750363153) (lf 138552693194836) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 8560081958509419560968) (lf 1957999) (lf 1957999))) (node (node (lf 5704425491) (lf 1335324) (lf 9003074050948594499626) (lf 5704425491)) (node (lf 101717107957911) (lf 86865713807388) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827015) (lf 9371954905720602493000) (lf 1827015) (lf 1827015)) (node (lf 7986913385) (lf 828753600296828940) (lf 7986913385) (lf 7986913385))) (node (node (lf 3959660571) (lf 100066497396790) (lf 9003083072441500418116) (lf 3959660571)) (node (lf 139650796044470) (lf 1008922871206674460) (lf 139650796044470) (lf 139650796044470)) (node (lf 16980386013) (lf 14966784160) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 765699907515662356) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p36261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104c01b84a9084a1d5437146c79e4a0964942826f1e3e012455e8ea8869b3c9412c86bb0d7e3bcc189922b04dd09b679282590cf609c413a8029009201440268ea91e3e3af41a686bf04d90d3679286610952104c36f88fd11fe1fbc3fa889b101210940c580df015e09b61898ef2800f3c3c136831304da21241638f23055a3bac34486c71e0a0a5477992b1255e0d3442887ed108a09fc00386c91e4a195c79346c9865209b642482c71e460ab477586890d8e3c1414a92891dfa09644e2800d001e00a4024805104da01347548f1f1d7a104c32d83671e521b2477992a9254e49fc1a68853093e12a43f78f2511ce1f1431a86bb0df91b260b58f1f0cb6104c34492790d921f1417a86fd0776127c78c837504fa210c42287e90fda225c4318425069e14dc39c8760a4f33c7c7548f25157b130c2548c9e938b21241638f23055a3bac34486c71e0a0a549448efd04b209dc31c86550cee19f433d8f251e3e3ca4209873b1e4e3bcc4e280b705ea03c41dd811f1e320cf41ba885d04fa211e3f78846938b096413b867d1e3e19dc79292891dfa3aa426184a9138a2af2793d2770d7e215c476c6350fee23b2424d2891dfa096417c884925663bca424c2f9058e3c8c1568eeb0d121b1c782829504b24aac93c8f27109209dc31c86550cee19f433d82f51e4a3c7c79486bd08261cec31a83bb11ca3c643f683752545212695582f9058e3c8c1568eeb0d121b1c782829525123bf412c804904da01347548ebd06160d9c0b58f251e521b243e282f507763c641ba875d04fa1ce442487f1069d49e695582f904b249e2955c2f925123bf412c800d016e09dc754867706163c9226fc41700ce137c34a8452a4ef1afc17046c7a4ee3af412c804d0d8e09dc31d920f06e605c41af83c125563bca363d2771d7a0c4c78792b106e63b3c0ec83a68d8b1b1436385e2a55f0be494492af1df94ac677982f9052a4a249588efca57f0cec95ec8431236216295dc653004e0a2432980270ef64ae60df839ca4ef49dc77992b786264ad612c92b50c7218ec1e0835f003a0bd295ac25904ee003400783c106be192417a5277a5123bf412c92b524ee4ace17e82ff1d523c94024867704ed49de9598373256a3c3c1638f2325120ab477582951dfa096495b863b0cee19f4136927706ba3c9478f849f003a1afc25482e11d52213c07a87e9023e216419e52b7a56e3ca432c868904b209dc0078029009201441ae8ea91e3e1924209927f093e12a479287c10df94ade12c867b0e8209dc007835ca56b0be41358f0f058e3c8c1948f250d7e195c170884f0fd223e491687ad0e9e3ca43a0875ca5670a549448efd25560be478792b1855a0b1c7758f230d1209f442287ed10a24abe95382e11d521afc1958f24a55b1efc3ae52ab9e1e4aa614a92891dfa096415682c71dd63c8c344827d108a1fb442892a71d52012413b86771e4a1afc17f82e0a54f02bc17e82dea5130c6c9448f0ea54b2114433c91d10a11fc63f88866a547211413e52a1a536200a94fc41500a219f421e529d882a014433e843ea537246c42744c98aee0e72261c4c90b96130a94cc49509894a5e00b844b033216b4242529591fe4a4e4698808a523201c947c90b11354a3642782e2a5171d041af5289857e09649428f1f251209c40268ebd00923aa4014800d0826096431c86550cee19ec7928f29095214e4212889711361fa43f7884f11fa0bcc77982550d7e02bc18282e50dc60eac3d683d8a5130afc943c25904dd4a1612c80510cfa09ca941c8fd107b242c41e52818da6030c17a49c5817a271413b863905e549fe057927d0fd2210c427827d05be0dcc1a583ab06b23c1293ec803112e037c0c58424a4f71fbc4738634a4f31b3c17952778caa19dc79286bf05c249d636f8eb3909e246c47c4abd9d520cc4759816102462af2939c5fb0b4618aa938c25500b609fa408c811023724b441641198232005408d526f8e9e35d2936c0590d1209fa935c0c30bc53b8e05f85e2922b103c48889131119229648a89091149149630885a90a4a18aa770c6110a5e168c2c54ec1853e0a5c7704eb79d6e3b041b18ee29d6f0d9c1b28eb6a483184c92050eba1de128c87550cb84a6094412a90ca88ef02dc18880f088df11dc237858aa4d31b4417952678f561ea432952658df208f4931c205004d121e224844b0525120624385730901498620a85510cf2110292fc6cd0d96178a92ec5ad03e1496e2d681f2a4b3235c92bc9231175495610280c4a4a722f44898824a4a317b4108861b249f208c926c92311ad492e24584aca493416c15f908aa48f3d3415f8f52a48b1adc24245658ad615943e652438c22142c920c44709cd48fe24884bea47b1b3c17b523b905a24b440b52398ef2100a91bc7cd246b20d446f8934a4671dec329523183fe0eca0fac6d30bc507ae0fa857703d548be1e380c105e922d623084210a06226448e88b4a45b1afc36e522b801a0bca382c6830d821c1237cc1b7040608f2375c6eb0df2194a914c60f03f24872913c207046d48961a58376a44716142ba9221813e120a90fc5a10f0948761f29214a43707b40f7921981320e9290bc6090b1e179c30e5215835a088205cc5e909fa12b205ac0b50172178a909c64d0c7248460268276a41f05c41ae520d84a2099a905c04701e5) (ReplayFast.packedGroup 6 0x4c9630b9324a68b17e42d0874d26894ede3b583e326414d7641a8220a5c74b8c206533d81fa4d722e3c5cf0b8e4cf29dac09b24b54ece92b890ea76302440428026a75f1d4c3c253ad8ed64c1a97bc6090b3217ac97b53ab86ee0ecc43ac8752753248c43f53a78a5a107429d4873925a21ca9d2c90f0f094e8e995890c918b24b4462856ca7431dcc3bb8652a73f4cc420753278b864c9a2abc5a70aad4e763a4878491272254449539b926622c648488b0a7331bcc29084c4a72f060c3a69300a72b060c0e252358c1e0fc491a53938e9e1e129c8c76f24494e3e2cc85ed0c394e36304876f0f320fb43e6932d0c394e2e1ef840aa4630d2c91853898c2e0fe491353878a66178a9c2c0b5004d4e0e28a84e6a703159c236537f8f1a4c9a9bec18104254bee3388270a5b7084c96d92faa46b1e3491a9214a68f24b44959328a64717b4991482d9112224449688df105a23749a38220a56314bc958537ba646068c4708221106f225441b53798bfa147c3154877922621da9bbc5ed0b364c8c0e2937591b2206e489881aa46b48d499352e7a5ce08829b9c78d263d4dc64448891125a237c41688dd044216dc30e531f87ce4c7c99452e3a5c624aa9aac60d0bda4d5299fd33f10594dbe3d287a30ca54cbe29987a30e8d20d641a932f08194db630a87a707f21f6a9b5c11109c54d9e2979366a6d3110c2c553678c02155a9b2c52f0aad4d8e2138552a6c3031c10a535f842a4d76063815ca6b714bc2a9535991be23729abc17106b14d562cd9353a66618729a8c1ff04254d3e109934d904620629a5d23b03894d260dd80ab8896162a054c0a9001602aa9a3c5610c394d160c192f98a5a4be29a1c7930f654d06383870b0ca54cee306933aa67f24b446a52fb8c1a4bea99ec1bd046d4cee30e88d5125a4bee416892b25f54bf62fc92fca673237c4148212a66f08140848234a6031654296930090f7225443d5335a42e4cce205933191ba4cbe46f8890a65b2354995c92d12554ca6306877107ce1f32985c18b26154c9e306877107e21f32992c3f5037a489a97ec3e925f94c8e2cd861ca6431f3498fc92b125a4c76444840aa6371dc41f39306a6331dc49835317888e1212926d24d0f654c564918920a627183c1f0820104414c4649288bd0a7d4c3e46b9216917722ec986c923114122f648988bca61717cc984c52d0b1e14fc92c9216a60f18343c692df0f9a4c164909303924624ba980c53f038a4bfe45d892310314bf6306878d25be2484491882f125e4bee110856b0f994be629f88bd1226209410952f78f661874926d24d12414bd62e187b2a5e71d243d952f191be20d2977c3dd0441208e4918822a5db1e14975c8dd11be245a974c3e524524b9e20592e5905a4b8e4968888a5c306d43bc8398a5bf1e343d952dd905a4b6e4968820a5b306c491352738c2249ca96bc44508d1099e01e8266a5ab18042138554a5a716840e3484380fa210c48d87fa8d331a6c34c858aa55f096c1d283890b161a6c95752d18c9219340ba835ea59f011c07c52cd922e207646f881c88df19bc23786b8a597097405b831705e94b2609f80f084db0ce4136883a938b1a444e240fb8f8a19cc37e40f781ee003407d52c78f7e0f6a1c6c68d0e860e343eb877ca56b097c95a52c58cf21d7215bc691056e1b1a961c0bf09b64b0608980630b154ad60b8928aa56702c417152b18bf6155a957c06b051d4aae05e82f2a553127c06d52a78bc602d425a80f8a5474a6c41c528d84be1d041ae489d91a62272944c809107149fe0ec83a8a4f305c4930c047032548ae25a85e2a4230c4405b82ee9e531a343294f278896009a791c0af01bd3c66209853908453c1612f801706b90d8612f86410c920a4c00b83609dfb097c00a801d0526190c1b04ef38d7a1b72775c5a50b153af637486529d53013c93048f3921623ca55ec20b0412009a4e2c0650525201648e8804920324b448648e790a6211c93847e78fce00223f5c7eb00111b4636885e290c7242c47e4861809209de12c827690a3104c3328539084912ee12c9210896712ec25985e2903f246c43047f98ff2207a427c6bd0d061b7431a88f91236238a424c0670b15110620a84408feb01ac2c547ef84da23ea137c25900920c9c13747e98d7e095442446c780ca0a3a1a6c80504db247442d40078fd2001c17c834d1e520ca4136434d8fd209643638275009a3af40248ea90052001c17c87391e3e104c3fa866506260ca47798f25069a02bc25482e3253649f2363c0070fde001c17c87e90cee1b1c7798f25069a195439c8f1f0fea212605784a910a11fa63f480078fea001c1d583d08fd31fd400383ab04b20be41898ef310c63c1478782c71e460c9c1948ea91e4a02bc35f865710920b8c1b9884f06b61fa43a088f91e521d3c916486386263bcc17c87f5000e0d2c19383291d523c9405786bf10923c3a428c6df11f21fa494648499de60a5415682c71dd63c8c344827d254a0b8a3fbc7f71201202648d88428feb0954779831304ae3c1412a92b51de51b1e18986c6800f4a2477e8259000e1fd417c827104de19dc0248f2506163aa23fac00704b21fd433b832904e11fd6003826d1e521b1c1898ef3069a3c9432f87391e3e1fb43f7c3271d511fb605784a924ea0b9239cc25900a219f413a46c98cbe)) (q (ReplayFast.packedGroup 6 0x4a5a928c61724c93bce30492509d8316b4a18492d8bce4c22491c599271924762fc937c8fd30c143f4491b8c264e0a489c33327bd099e3348266922317e496f49098c124e3a483c6172691240e32b8ef291f7094c95948f7853a3b0246fc2a124d9225612a92768447183c111427b84a609ea310c6090c410d3e12b834e84ff094c13f427d84a609f2171c25505c50b7e12a82de85cb095417242e184aa0b82173c25505cd108620984208847104c211441f8826107a212c4130849133e30584ce8a7f14b429f453b8a5a14ea30fc6090c3d1f3630687cc844f183c113421f8c1e087a112c60f04491f3e30687ce8f9718343e544d58c161352269c60b09a5133630584cc89a3182c2684871912a21c22e2c8df0b89232e46f88ca9053237c41448cf923a233a3f5c91d0fd5226648e88989077247441d48eb923a23ea454c9091151204e48488128adb244c2b648e992262442436c91310d9232649188c8914f248c453486b924621aa466c92d119921f6496887c910f221c48348d3910e23da44fc887113d22de46988b6901b234c40647ff91a61ffa471c91b11c51f9e48d87e691cb246c481463591d218d2471c8e30c6923464758634919f239431a45c591a21712466c8cd0b89232646785c48adb23242b648cb919615b2463c8c70ad94f563cc820127a95176344828184a60a02956c66d2559516e0d682218c1e0882a2cc59b0c37182430d53638b4a18049b15457836208da3e8c60d0fa151563b7921ea43b183c90e45538c06154a9bcc61126f1507e2d6941ea6af097c9ab52d98c2e4b62428c03b10a1271612d89c4a557097495546c784b61b1a945c25f2515121e12d8486a4d30974934523d84ba48f213ac25904e910e620a8438887f105421f47478a661d1a917c25d245d05de29a817684e30964138427384b209ca148c25b05210a4e12d829285df0974177462b8c2218aa147c25b051d0a3612d828c8517096c145455b8a5e156a2aac52f0aa915662978558893b106424e443b882a10ea21ec4150879138e30984e288a7105c22942f784ba0bda178c25d05e10bd612e82f485e7097417944e58c261392270c61309c1139e30984e689d3184c27447db8c2a1f6a76fc0071dbd0d7e12f835e86bb097c1ae435984be0d621adc25f06b5483e12f920e8477185c11d42358c2e08d2913c617244d08de30b82368473185c11c45178b52145a9e7c3f5279d4cbe3b9932e856f096c15b528184ba4a0237cc6170df1514e0d781ec847b185c11e5451a3d614e48eb544f8892162aa26c4910989512e9d18784a89300fc05045538a5e1d642a9540b830e502aa23c68d0d71511630984470b15510e0f781f3031e4ec299bc617266d51061fa81bd073150fe29c8e66a87b1b5c26153118eaa4c4244dc69f08f9145e30885fd0a2e18aa431c863113550ee2fc9350a86b1d54a1a53118a5a17e498854399182249a986c445249611a498688a6a6231ecc0c59310a647182499154378212043401353b98b4217e49dc54358bf24be2a19c1b127111876304861ca863149c04d81ed0b0e1212a17c79325ed0e5e1cb87b2a85b4d3c0e145058bfa141425f542b84824c92a14c61104824b62a13c76b0f1a17e43a789210f6550964878780a7b7183c0d18220a5f717cc0c19350a4a7096497d49018c124f6a455c17926c91e7e48088aa8f3b1e7c3ce86529147244c451453d8a5a060c9a892530a791bb69ba81c28dcf1bb43735423911a102a415c895105550862f9818303864d349a846e78dce194aa0fc1b1047e026c0f653b78c1a1e649db541d8ed61e641f1941b8f0e2434495c92d0c1a24ac3e653538b3217b4485c60907c64d4a432c90b10c950669758786a6071e6430683ed0ee21f3243fd30310fd505e2f6879903fe0fbc99dd33b0ac2157c91b536b8f320fb4918450f8c2e111c287936aa82b1dbc3c3541381d6009aa08c52d0a79503e0688214a81b06049f58410a8171d4c980535d8c1e4d72a04c82311154be60c592f88fe7062c10940098012234c3f954078bda07e49bdc60f26f550160d181c48aaf14bc3018556a5df183c977540387d24f82a00c09b0a4e0592977c7670ad64bbc1cc53ff818e05829fec071038d4fee0bc8212a42b183c1f89214a7f307ac0f681b507494fde0638210a7eb16b404d816702ca02cc07c804b008e4fce23f93f18b0e07b2460c8df1181205644a8814a7df24b445541c9807e03c20e1c1c90ac2070a9f6c5c30b6a084a9f5c1c527d3206c44653e78a5a164c0c587530be614fa9b1c52f26c54b5629792d4a7cb012c07853e387ce102a9f0c60926664e3a9efc33715754f7621484c2a73f18249cf4553885a154a894c1f704253bee77d91290532439a9cac59527294f6e9c788dd91ba237c4488410a4831434920539fa73e4e3a973c60f25cd24863c28397872e2482972c3e10346102c9729312a7b34c5444553d78bf206049be934d03894f561f792378c1a48da9e9d3b30f094c863069320a7a31e349e653b98a5a060c9dc53cf8c2e06f4103823ca79b1d3c97b53cb83fe4df29e4c4910bc54f1e2cc92170ea64bb2966d2cd0f094f160c585f30ea64be21cbc923121d0e561ca8589072d4f0e41488df124d4f063c993bf8e9e1eca9c0d3810f0148de91b8220a77b06d42d381eea77714b49dcc74d0a7d) (q (ReplayFast.packedGroup 6 0x518c16a55ed8b361872af5c63b06b557a604e8164abcf1aa44698840abcb1e6449555e3840e08e2af0c5770b0e120aaefc51b09015776227810f09c5576e18490d88ec319243b055a9813a56a2aecc76b2b21575e10181b7046d5756a968420aba7149c0b3546b840651aaad8c3eb035a56c4100887925e2089aae8c1a32a9918260d18608ab9f1bec26355cd8d5201f43ff88f4ab97069caa655c98406178aae3c1a70c11571601f80f2ab8713bcae0c48b09a152c62c994b0ab7f4f9c68055ad830e56b2a3fc1bb28fd4dae9b593a9125e4c0a5b0c5930b3a2d82adec76f0ed62f12addd57d06dd56e63a693d2ab6f23a43c353d3a7a614eaad8c1ad2b6156d624e85e2ab671d3ca1755b187d64e42ad7c5eb2aed56b62f89300aaf714fcabd836eab5720f440355a98d6e149c24055a78ede1dac69655778e9e55daad2c04d2b4719ec13b55a1801a00740cc55978b32565a9a5c1a326964f6aacfc04f088156762da861cab371f44accd32d0c35565e2c985a116d91a36347868d0b15565612a82fb04cd24ae495861aab271dac3b78ad2ab23179ca6b558f834e0712ac6c5932b171d4c2f794d6a8231074a085439a8724b7aa25c74f0f1a512c3e655898f0a4bac30d4b4b8ed61dbc5a555878b4223a440d87870ad60712ac2c00d05e522fe20e88beab0716dc2da9236ab030bac329487b90f624daabfc5930e9a17c4a6b557d90e22462abdc8c110dd55e69d19302aaef24849e04875834e0d2c1f6877126d621d41bb486790ce216aabac1ff0bf20852ab9cf311d5e04b47ee5571888e1434242556f8bda55b62cc951caa1717b4a85556b87ca06b4ab4d26d0815559e2f68909249e542aab2c09f074206d492d553daa7a11f2ab1c7f70dbd3ace36f8eb305c5558694d82e2aabf06040e2523f8de648fa982c78d07de519c98287ccaabb1c3c3b2555b90460852495c92b11a9496692c93e6aab301c40e1530f90464c3a0cec6050de612fa0cbc19d001e065aaabd32b292d555627e80d11de5554e3a68784aaa31a44149554f8a420582aa6c1810c11552e02480f0aa9302f401355478f1a4c42aa2c8230425550e3a488e928a9550605b82f2a42b485446a553f8a0e1392a24c05f289154f60228440aa7710642f155398bce186aa9bc70f09c154d636980c305e554ce3b587848d6b1abc35a8652aa634a4421054e381fe538c268552f81fe087aa96c89f108154ae0fc8220aa53114c2c5552781fe524245fc5ef249622fc29d55258a764ecc3c054e79042046c9f794e7043d548e321875caa43027c29186b70b5654842408ea929e9548635b85230909547ea85951da49e1872a8dc9172a334d6430e473f8e7e1d72a8bc0b301e154564748784aa271e9c3ed5511888e1382a87d337252d543604581b303d951e6411931528f1542e0fc8212919b122c46655098aea16240f65507809610eaa82c5df0989540e33c843eaa031114a2154818bce163c27c841d290153fe21f8675098953f60328292a9f71a9ca0a523f8a0e48fa9c0c0750d4e4e02a7cc09903d553de1a98746a9eb15cc2c381f0a9e71dc4a3d54f1833e087aa77c6b70a4e0d1424082db009e53b633e8440a9d71dbc9e348db9162236aa74c1b103e5539e2b484cea9cb13bca21545b87d60804a2d54e38b82087aa70c05f05a5537e20d874926b553764118210a96b169430186f30a324b5421394b4a9b7069c9ca54d987f608daa6bd3d30a7d5356025843ca9a74dc416d54d1a4ae14faa67c8a308d153360de877907f60e62a65c59f0e92156c20d9499a93211a242fc77907f61f6a004c00910bd53264548826a98f017405154c58146530e00b81928157018c05554c18f3a178aa5fc1c5297b15ac3c254bb8d3e120aa5cc045007e130a9f2c0b327c952de2fb8823114e08442e084aca96b12fc26184952967011c07852ffa5fe070aa58d3e70ea64f4a375c6eb092612faa57c5c30f994c9e05a80f4a42b046c9959327242952b63a49364a957194ca54c4970e121382a53c92f262a519aa52c5a1284d528e3c6876b0f95116622c8780918f14b424284810886106c46392570a755286103823ca93f0104051549d803a064aa4dc41b08f922ee45d853aa93315a40e354978f3252563b587cc91571d2445544dda4be137424e5493883a522aa48c445099d523e46788f0a91b124c2f152b3837e4acaa45c5e70e9a485ca44d2590a75521e2f6861d03f2235408d821e917f22a445f548590e64e42a36c5e70ea651b2a41c0fd09a15206a08925711ae186aa3bd4770fb551fe0db8026a8fb1daca3dc78d0f9951e69f687b2a8ef1bfc26954758cf210f2a39d3b30a751d9624884e08ebf1d9431d875ea74b16543a685f10a7e4c0492b856b274909b6136920ca8e3122c267546f8cba4832a36c61b24b214faa35c1b702ed234600488d0a8d316949b254678bf24d0aa32c1430126494295cc2832571517ea2f81c6a8c70144a30c67d04ed517e40d88d90c41516646a8620a887122c26654318bda51629efd35b271f013c21e538d8cde10e29c1c495004d4df63f587fca6ef111c23e5371808201142aa5349837e4c26030858aa5f31d240bc8558a56706e4013527d882649f294bc5a728851fb633087ec916b104c45a52778be64be2304c60926ed49b63049370905b182441652658016) (ReplayFast.packedGroup 6 0x5bb247bced71dfe23dc86882a31dd95bfe20a84170b5a120ab7ec3ef0f9a5bee2b58220adf314840ce56f7adea45a4184914eadeb0bec1819194ade7061c81f52218b5a105420b86b724415bc630a8531082e5ba63bc96e8addf1e842f14a498a0e067251dca4909de13e451d4a49949213cc51c419d882a10640ce56ed882a105c04d85ad08fd5bae28a90ecaa6f105420c86050de6131a895cf9b1f720bfc7c550ed8832105ca9b4eff9dae3bfc876829922555ba60da858aa86350c49e5d24f27955b6e0de839ca007400c1b28ffca6f7295c523841d14c54dde3b593c68217042c24c84e2a57b14349bb43b18bf615521d7c3b10b860eba3dbc00b03251ec63d885b50f6d39062da85c326f538beb6d8da69c2313ec6a749f193e227d43294daf8daa194a6d1c05b2579237e12988de9b431cc46d18e111c5e0a846d04da39c82368c14d8dae9c830a641538e40a893053ca244e6380be02826d3ce631b4d5b9e00880f8adcb18e41394e53816e0bba6e8cdef1c160c246fc4dc39ca6370c1818dd09ca70c041868e52adc736f470a83051c655b8630a86110f821f92b6fc14902315b761c18404adb71a4414656d9854a0c1c63256d78d220e0c146427ba51209eab6ac66d0d715b4e37f8736ada308049ed56c78ce25b1ab67c80501b55b1e164804304e50af615e96c6ad9b026412456c580fa1ffc41f566785fa599a655c4a91955398e7318daf054638ba731c2a52d89369e70c8da7054e398ab65c69105215a7eb4f8c4cad930fbc68447e98cc21fa2b63c69100be0a42b53c6bf05c5397672e96a6ad8b0aa46d056c38d2e0a32ab0c6c12ac15b06032828a9c7b5b0471e8da705323862b60d6c1052e0a746d056c19b460a8c70856bf9846335c07f8ac2ad7b1af436f56b787d20fc465a4e5d8c2a185c72e8cd107d2308272ec6150c2e38fe1f083e3186136ae73f8e231cba0a5414b82a31c7e5adc6d556bb80be0a3ab5cc05f05155ade02f96b58d220a3ab59c05700f901e6090805700f15ac6b558e02ad5f165c6a64c3387d20f9c1f18c32ad5b56ac06b56ab8c22185c1254c0f8c2a185c60786150c2e5aac60883ef19115aae30a861707c20f8c60b56a987e20fb461e56a78c2a185c66296a598460fbc66f56a388060e62b50c0592d155a7e1f58d38ad3b1a5c147569b80b20a02b4cc4650d515a5e02e811cad2b1b0417156938d061aa2b48c0b30239567e099833c98f71544acf4c0f98f2303c1f48c7aad1f016c13f42e190724a6c170568d8c2a18443f2568b8d1609fab44c05b0d1209fab43c0bd247908460fc85ed04215a160958aaead07187c31085b30aba133ab40c5990c4154e62c79538acff4cac3e7567d8d52234c426486780ba045219cc867067159ee34b86c6acf3184c30b9677817a019408e4e7f9cfe39741528e22aceb441c8f382a5232d59ce15282a71df1036601b842125220362b38c02f241959be331966b25061b7ab36c6832cd9599e0579666acdb1974af3966b806a4832b34c475253d599e360833d10cf219c171566580b659921a6c33d069a036ab32c689257b0cf495e827e8c5b18b431986deacc701f4b30c89f1001597e05782e2a6f316ac1229378acbb111427984ce949729345258026acb740e487f8363235d5966386844d09c11bbe30084910a0e1bbc21884bea9831814a60565788f219bc022843eacab165c279861aaca705bc05d8026ac2b165cb0a56518b2e1882427c657109d593e0329618ac9b236c26656078b4e02440c881eca19b17b4837d3330c393b963b596069db3180c30284409daf3b64152829f05523b5a76cced9054e0a6c7724ed9a19a3b62783c00f01e53b46768906f0532417a773cf07054e0a6c7734f07a2660a64783564b8082029ab17c6772c5e09ca7a4c039007a00d47a45649902a2382b23c67b04e1591613188718ea621c2b21c049250d556eaad882eac832064411820eac7f493c10a4871a7ce062c461887106e14386870911905fe43c2367c6cf05e1433615090cca833506430e563d85824a1a86ad0d52c7a0c0c1808facac7b43e41828f6aa1ab457c86a830d1f1158ee1b7933910dd58deb1b963b230e0bec87c563b85fe0c0c8715639803a066ab1bd15f229a0c2486a5635816a57d4078502da36e40b41b490f2a78b164c9e256338cee09c2b18c047033558be0088013274153f62fb80d5042d086634b94fc841f083c2db8218ac5b166430e562b89a216cc30d56298d6e55c2b13c5e90c35589602580b301e5588e47a86a8ac43096c12c82d4ac3f01342ad561d809a01442aa561b8c7e004432881930eba4d92b0cc2930eee1a5c3ed5617884e56a2ac1c1ad0ede16641f89583242b485430e48ab91d2206c45556158bd6186a2dcc833116220c430780ff088a15b42dc84ceac2716840e248ab8b42515445581c4ac1f168c2fd960d0e82483cb0756118ce61d72b05d35b2c164d92b07c75d0cf21552b06d36526b605c4b05c04f032558262939244ac0f1e149d187caac0b1e7439f56038d320a4ab00c0d109f604daaffc6f92bfa08f492885df089e138aafec5870376138cafdc499004d57e627384e50b0e177c11e52d58b4a4b5222dc45b118957de34f8786abeb011c0258554a86f575ca1b9263abae08ec11c81bb24c557ce0498087004d57c60598116abdf)))) (q (q (ReplayFast.packedGroup 6 0x60463878cf6a89f1deca27580f866e31bac06c2f9264d602e3f2871d30131de41fb9512b00f19d421c5805836a0e840f8580387ca06b4be958018686574aa8ac3e90ed65b4420585612a2a2232bffc1b5013e0e8492e57fd874253e2bfdc74f0ea6363abfcc20107c25fe42b092e6aff30f84100840b25ce5fc444655258b265492921c76b26565d4c92187d0922b24543c257f787d22d02bfac6d30939492e278924aafe7499c2f157eb8b3a17d407f9527115e5facbf8c8e929795fbe27884ceaa4f13ec2459526a7b30cd49ec52b18b464ac29ecc6d927b21042793c4171e4d5fb619a8ca8aeaf168cafa97a6aa7b1dacb684ac5a8862b12285c50b088e16a4a9e9756a9bf0b341d4446791d2228c3c494df08cd52be2d0876b07d252babf5c8ad11664c5441b93bf0b86087a921c0fd0dfe490a408c81102715fa628995dcafcf05e43a492b0afcb1d2486857e38d6e1cdabf0c52924e55f7e1f483e51a555f7646f805910855f6e3ff807c8ed31da446857d987d23412bebc7770fb55f561f28cbe8d3b114434e57d38bea5c6a1bbc76f0b422224446887311d2206c1bb945506ce0712be8d7d11a6a0fa46a257d187c20fbc6b757cf8c7e5f36328875caf97336cbe4c3e119995f1e31c86f105ee0cbabe2c6f10cf60cbaa91c6372a455f0e31e864f0eb95f06322864f0efa5d2a4e2c2d1138a0b6aa6bc59329ad5efe274871d09c55ef605997bb80ba044abdcc39d072a1dd41af55d38136574aa76c05129d95ede3b5879907de506abdac04d04e952be3c2890d02364caca5793daaf670134bbc57b18166044abd7c17106bd5eb694f90d0af571cf43ae86370ef95ea6145828d00d21a62bd3c5a3256251d41d857a5a566162abd1c0c305ed5e862258eeaaf3f4a042f1579d810e0a0c16852bb84be0d4495d57978f325e5abcdd32b29295e662ba857707355e5e9d19494af2b19f425d57938cee09d2bc8c5750aee0e62bc7c6390c921d72bc6c64905ed5e2e02e80a098ef1dbc3b58c76af13478c88182a71e255e1e1ca839d03720d7abc2c2d32ebe0b6abc1c1a32a5d5e062b885e2aeff1d04bb24d798b2616746bc44a189424dfabbec74f2ed15dee2779626a9df0274a7757798cee09dabbbd76104c624944368370aeeb19ec13a44a1894224baa25c76b289534363b58d0caee7184c2238eeaaee31a9c2f7841d28e55dbe9d1947caedb19f443040a381460b6aa70c5990bd21d4ca4444c98aea1322051d4e101455dae1f79496aed3166430e88d911d2206ca5f57678ede1e12250d31524ae17d42c9874d0a761284464548989f21074a44861aaecb19ec3ae5763a65651f2bb0c6d90f61128625087aeaebf017c149575d89f224aa3b0c6390ec15d6e3a9853eabdb17a4af655e587de57929ead37103d934360d193d498770f941f08d0c986730cc61d8c40ae37102c973888b0b864c549df53d9a7b21ec2a05d71b0ad6502abacc00b001a044ababc5a90a164c5a98ec3e9263a4b4e08d932b25a55d5619a8410ada30fa497385c3264147de10083e126b9412690190490a7247daa05c5ef28154b4e1f494950b864f6a91dc3e103465b4491d92d2aea7046c99582230b865252ba8c5a10f0d5d3e3b7876b1a3535a63a787531ad15d3617a863904ed5d2e20b85310b155d16ba284ef17c95d2630a852f0c061e6c05a574781c603a401354538b4e063ca29574589da13e45fc54738b2651caba1c72f0e52468aba0c56f0afa07b2870d0e12e820c2417d917eae83469c1819158ae7f466c7ce919d094e1c8c8cf573d9f4a14e47a25153a2a60c2c17e9172a2a7467c1829152ae7718e432086b8ae7306bc0bb5737836601b2b9ac25f04b60e6ab99c57b0a660d7c1cd53f18ae64fc2b7fc44b00d95bb604d96ed2dfd30ee1f08c3aae63121423f866f08815cbe2d681ed03de027c1d2572d8b264eba4cec92f27520eca4cdc5230c55232629685ef119122ee4cd899d004d1fc64c38985004d18d645d846681071fc431a40818102000404147838f06157c3c4572b8ed617d4b94c74f260d5c9e9959710a8e751cc3c45725836a02641d081f2a7a716742f7841d0ea64f4ab8fc3e32e3d5c8e3b583e9260d5c863bc877306b95c7e3b585ef0e9a4c1ab86c74f2e195c762fa841d2b715c6e2d081872b155c661f183df178957a629395e8ae2f183499588c52e2b16eca4a57138a2618ac2b9857709c650462ef82349c7b17bca084c3b87be0f8c61d4da19b4238f2b37c30d2cdd599614f9664ad5317b490a55d98b325762ad6c7552b59503e2fb940eaabf069caaf53fd8b424ff2a49c597292551b62cc946cacbf0f9cb54563d85fa597aa45c58f29154bf60fc92fca6531e349945449856a5122a6cc0432c792d862d08b6084cf06f4a6c425184a2099a908c25d24210ec62d183b08aa716942a957118f320f8ca4a53978bf24e5ab87c59326215c160c59704a6771e341f4933a906b20d411155fb89ce139422795fa9dd714bc77544cd89e6111426644dd8bc602fc26e570d8ed6248496f5311a86a170c988570b840e185c3d086050bc55c261038234ae0f08fc0d881f3266e4ec2b82c5e70b1e547ab81c48b2cb95c061ef89ccaddb191431e8ed70d71141620a84190a0943462d185fb26b53bfe20a864f0c7a169c3ae935a9ddb1dacaf24ed78a4e) (ReplayFast.packedGroup 6 0x77492249dda6c6109c3ae866d08f9276e30a8779301606d4a89870f0e3e1c2c38b89db0b5a55944ee875f1c1a42b485f9095218a02ac957811920e63f9c14f968493bb06d4bd092d5084e0a3c24081dd0739276e4ed89dd19ca16642f592f70c3a1e443c788d711b2238498a88e91126233a49ec0610fc21d3cbfc8ab907ba0f94471893d074e42b43af8cb725aa05e4bea8b310bd65da249ec0610fc21d3cbfc8ab907ba0f9447187793016544c38f87130e2e27844f18ceb0ebe565c8569095219243141d48657052a2b142f592f70c3a170c3c8878f11aa236408d88e914be1e1410f876d01fa04ac35495e9127e24f4a474ac599fa2b1459e4ceb8e9e4b540bc8cc70bd6559cbb48b02998f2cf45b88bb293c742fc852908d217a42ec3af83a90cae14dc2138295216e120420f82c5113a417441f803d061248324f0cb3716e22eaa471ccc719721de4a8989e313c233bc37f870f0b3217ac97b8ceb0c3a16fc3c8878f11aa235c46c88e127de4c544748893099a233e3d887830f0a104432b876d119e238c47888f9258b195c35483330dbd490e2cc9588a1871d4c3c14f6387ca33026bdc06119e12b160c393a495731d3c205888d11d2297cb8d85b725cd297e2b094bc9337297c973491d8c2a1de40da95130b161a54229934900d64fc41cf8179069258ea482c56b2b6d018603083d490db1554962936482034f0c10a406180c20404380c6190fc9040603087010bea1d3cb91810110da301c93985a30bf65f844cd8a9f0a222fb4bf58bfc90db1c0448e980300c217d43a79723020207e45b897d924e6168c2fd97e109d6266c38e872f15722b143a785f501a24f6410a8825104e208c415886d11d222a444589290f0610449df8683066e16fc3c884ad0e06106c48283b1107a05e41288370958b5f845664ab98bea127c85590c3158a034455c8ad2958b17ec308852f042a3d8c4159757008e24a407993bf0f1602d255ccaeb15121a9c1d08ab880c31c043a785f500c2166430e92f7123a235446b88d911c2170c1ee811b27de208c98a88e911261ec43c284110ece15ac2b383312a26087c37f870f0e3a03f456294e5175d2b1610a80c701a2129c0b18ac4815718543ea871f2802574c055969080c31c0448e80610fc25f52648c0ff0916539c10a40618e0204043f0806094c32e3c19b8a8e923b1d3cbe98a5f081501861fb87792a261bfc30a874f0a5e602c387871f0e162ecc0fc9811123a10445b88b3d0b4e06d4530858b19ca114c26f97eb00c205945644b7183f2068c2d093d694c327b44f581b52aca5e84637828f066e0ccc1cf8ac9194a0d44c1b491d8bea14bc444888b27de208c98a891d042a1ec459e84a70b4e06d49b4944294bf2234521c5612fe11c0638085e90b321874470889311ae208c30c81012ad62ed40fc93e12ace085420883dd07d2060406380d10662341c66086150a5e1de4a89980b167e2b2c2d381b52ba6058c51fc4df0b151d463bc951319ce1bfc38784cd19f11c060808d03176a1f842fb81f90bf6168c93997e113361444380859d0ea20fa457e8d8d01a2549c10a882b11651d460fc85a308164b9c445888d0ad6208c47487852fce084a380ca43147e360406685612a7906260bc81ec82030f5408081890e0260c4c018cbc8e0333fc0c4c1010ebe06243a6948b0bd2166430e88e11126236447488d7262a6084c0f4189a4ee04043af8753278e1dbcc178bc282031d7c08092430e021d4497481f90bea1d3c6c58cfd0fc2349c0c4819716e2060480641899afa42b41d08c910d4e06243c190c5121e1c8c41190c9094e08523a8c5f517fe2f9c2ce970d0fc2300a380d2430202363c6bd8a6114be30042ce80cd0e01062685f872f218903362fb81f90ed60fa4a8a953d08164c843a58751035206ac444888b111a1e5c995882311d21f4410982150f0e1a0c0c480cca487490c2c993d326221d7c9e981010e9a17bc2c998032e1a42b45d987e1178a2fb41d0977117414f4e080927727a5033606688d0a4ef164c3a99276a7a72fac60293d30ed660ca080c101306a60ec0cb875f0e9e362c8068cfd176206043f08b70b0772dbc6009613834606040fc85f7269f4d3cb0958358202490e92185ef0b264c44a05970d16261f8458b52438b26502c3a992771629362e3b583e915ef1e349904101820260d43af874f300654541ed8cfd0fc2349c60195651922362c57b809b06863b5484a95d305460c9c8324d8b81a20cdc7b2832121290406c1a8d8f180217dc08087018fc2364a080c1f914be29843b583e92a2a5b4420593210e961d440d481ab1112222c3cb932b24865d4c41187d11b16084c380810103122342c1ad8350b264c445d985ef0b265c3498898398fc22edac1bd7472ba560d63a9859324ee3014a8a98338fc2302293bc1f924ed60c63af874f0c321f94c05877907ee42fca8984ef0e1e33d2c14c619301660a2c17c6190fca602c3bc83f7217e544c277870f19f160b61f0840ab0570e949da547189de51c2c14c6190e9a522c85f84a30fca4324c13c77907ee60963899512b0471c74a8958218b3218643a7878508161f9438e876707ba544ac0fd0bf09461ec2ab5c5992ad560763879808ad930fc4b64581b883a6062bf7c48b2fdd60662c985ef0a75605e48c98159126102ac09c1b32f41)) (q (ReplayFast.packedGroup 6 0x26c3b793f2a92756e42cc80ab00c2524c5eb93111aad524e0da85eb0b3201843af8d6913b63834a1788d70fca495c3bc94930a4e026c2d690bf03da511427781792776357aa49d493301660a4a6790beae3705e4bfe54939a66524c69756e5a8a6009aaa9c6750ce64d6a99ec1f9038e01842cc89db11aa235c46c811b104623a4b72971b0b4e02641a294f903e605e40cf8211267a087a36cc1792a1502aeaa980610156336c0e380610b32276c46a88d711b2046c41188e92dca5c6c04c85f903f21d3c10a8a5f2ece031c10f86d91a215c6e2fc81f9074a5c6c04d93b529e256dab8dc74f2ece31d43b48d0eadcb2d0c48ec74f2ecd02aeaa985f903f214bc0e3806104365b945ad85a70e9e0f543f2877907ee544c38780ab12395b96aa995b90f121f92ad6d427191131e6a138d528f13169cb9281b50a5e018410d86150ef2162c221878930160fdca89871f0e1e1c2c05584df08a64d240b247898b4e16644ed88d9114623a446b9315104617e4a8581792d2207b4b72806f0f121a9c9e08c788f131e24ad6846aadcb4f0469755b9838e56e2b48c8d71046235408d85f903f2026cadb81ed29e303f4a78555380c253fc5eb859913b6235446b88d927de4c5447485eb0b321d3c9e09767178e2eec3c295530ace1d9c1fb95130dfe1c3ca728bd8838f01840e38cdcad0b4d34a02539780c2336a0e3d51500c2071c294927303464e5c66c41c780c2071c66d54ff80c22f720e3d64d2a2a07e42f6932311ae208ca7f93610346235408d821f01fa236440d85a10a42057c03781c6ac9b018466e54ff80c2335403095150b32276c46b882303f2236440d88d5023617aca7f55df8a4e1212adcc061166956de293936102bd56b620d95898e921562a7fd36129fd554e3b58be0aa4f10b424055018ef20fdca80551580c22ea2a83cbdb29262f52a80d3412a2553fe0fc81a3038e087c03786d981fa057c0ae872d06861b6464d54c9a992245a9f9c5ad0bd61664abf95b9248605e420d84eb27e553ee4748780a97b0264a5e54e7b002326aa67c4f91a9953269ac8750a97b0d140b3548faf3a0a0c13b86b305b150f636b912b060a0c2c8a7540988661302a00c74d285d4fc628d842709814f6602e8026a7a7164caa953698b3a53ea976c52102cd4b4e3a69766a48b1034a04821497e716ac08149f393e608525f5cc0117d610745f95237ab3a5252866d4ff0981431625c9506a16f17dc06a8214a0e7012405b83152dca0bca720c3e12199381e67c80ff1595204640882229af71f243f24ceb8e9a4d0a664c5210985266e4cd840a998f4ba465f4cbb8862156a635c52102c51426248850909891b6636c80d51ec12f0e19a840c96e308543d880c728792dbe198816496c3033c10a4b15abea03ca562c42f26e257d4b0e805293e7031c0b149ef89da54024f1c48b299212b24f0c59907d21dac0d192d31c8223544f092368ea316644ed41038bfa1d42030c10300c21f923b4c6a70f05145e213809b2bbd018628b85fd13c6040c28b88cf00c21da228bcd7b00c3040c03085fd0a2e278e2d587518a3a18aa28bc517119e2d843a88b41034656b468048cf8a3a49ca437c59d28951da63b4931d0eff364c93b8c088ed32dbc93b8b148ea30fa4a25406180c2040c6c58cf28d4b15e42f146a18be24d0a247c0ed02cd12360bc956686df1ce4197421d88624342081c10307a90616a6788d8820721bc3f080610206061410e8f6327c255ac5e1421d9a524ba460241858ea61d241fb87793016544c37f870f0e2e0614681821d27c20dba10ec59d0c1e33e422284f31c0e594485d88d50efe4fbc462821d09a506166738cf126c633fa081c86f0fc2233c081859d091a34a47b18184891b0f94c0b976686df42bc2798bfa82071f84c0588cf10de01840818d02830b102c4468a4324d9040e3bc83f72a261c5c38786ff0b3a115467889f313de33e422284f3217e594485d875f11aa236435286a106de4fbc474881b167e1d442698785280a05ec0c2848d091e040c3b449e18b6e1872467c86f0fc201846738d0319e2233c67f92771769233e96a81792ace2ed2437c7e10e9e2ae4bfc83e510de2784467859d07ba5f2497b89db0b7e1e2c46a87db27de1bfc38784cd1991238e3af85dd0b9a1cfc21888e293c31d9c3bc8d0b0b324bb44ed48cf90de01843f0874f2ff22ae4be5859925ee276c3c8878f11ae2364470931511d2224c4e789d3119d24f62ee85cd26c6109c39f88e38ce612fa437c7e10e9e2ae449e859d10de238c3b38785122e4d644ed97d493bb16fc2d993be93b717ac30e48e38b3a0f941ee95132faa1bfc38785eb25ee32ec30e85bf088a13ccb26486f80c21f843a797f915720f741f288e30ef2602ca8986ff0e1e1c5c4ed836f0ebe42b485f90c507421a9c63584f318dd0dbe0da87792a261c4c385870f08aa185429785a70b165bc42298019269201ac0f981ed073e0e840bc834906a60dbc9a0886f10d610c4414890f09861e0c06386a7041e2e3a4edccc70b3a1d3c2f592f70c3a16fc46a93ef099a2ce45b88bae927b01843f0874f2ff22ae41ee83e511c6086c49e89db196e2774a8997d50e1e1c7c2cc85eb25ee32ec30e85c311aa236408d88e914be087c07e80ff28022afa4eec5ad0b1216143b9972f0a3227743af90ad074a) (q (ReplayFast.packedGroup 6 0x5bb43d081b5276a5f6469d8c939a7e324a69dc5272fb214bc69d8383070a3684bd089eb24db009c55e80b50bc602fc0af4cc7aaca331a779d27719f93bae93b8d229b232ecc246c4d91aee2dc46c8890911aa046c2468eeb1212235408d81f90b3216b404d939f0446088419880fd033e05940ae81ed09d6031c0bc8ef29dd748a41f48cc2891b16b404d81b5091a07b26c8cd911c83390477592378d2a102a775d56b178939061f283e9178936462d6809b036a07b40bc8d9118f21dac72046958b321a52720d3c7176131e62cc8c791806235c2f3875329a136466c38e41081e361cab280ab0aa606d4b0382752dda2e3c04d94530a5e06d49da95650b5a34ec6c88383070a3684bd04e418b322224446889124da4cac47493590ad61e1430e87490b6a17a49b1949517e9364619883332ba62e8c4bf97469a77380c69d8ecc9b0f0fa45db4d7d8f1210426a1c5ad03222b1269dd059255e0a6483644d989b233925ded3fb26c9136626c8bab1afa4f8234ac88911224cac9ac923689b335dc5de8085012212840558d871a7606d43bc83f716de544c30a87a10a5e180c2d396f10b162af434a845309b2178a5decb711b22350c5de958317d9364669d8d77036a169c0f681792ace2eaa6c3cbab1a87242446a811b245232da69dcce324ee2eaa5b7c25f04b60e7a416c6030a5e1e843df83c324564d6a250cd771a7620b42508b71013634745b783e10b5a026c0da81ed02f24edc205888b2ff249dc41187491b224d449b185f71b0d34769db8c0696df4ba41f082010b5a4b9c205819f111622340f6882311d205e49a88a5f0be617dc3a48d2326c63472250c5ad01362f445b781b5094207b4be88d4502f234fe205876b2642342e445882327d92dbe5e892e91a15128630a81f9143616b404d80ab036a1de40f6817924ee350c30194532c0e3bac793974916de222c41182130bee128469f4b6faf96102a416cd771a762dc45b785991c8220b42f385e92ff24edc3a48c0326c62fd2416c3e1040220b4c164b6f96de4cfc48488d5023648a4659533f97a6560c5dc4b6f8b3216b404d81b503da05e4ab38bd30ed60fa49e38bcf16de16d42f49495179624c428b88e92bed2dbe1f485990c3a235447097531126149c07e8b6f081d35fe1f28cb29a7b48a499f890898770fa461d4d3b81561f7469d8d3d0b3239049db8bec9a7b4edc6bf4d3b9a7a34ec9f08bc89a7b0f841f48d3c9aef02ac99e85ff0a4a2cdc99e80ab0bfe14943ef931d1aed35f61f48ce89aef16845f6818124ee07e4a028d7d103249cc411851f042617dc6bb53bb8e924ac299ed33d167a02ac99e85a127762ecc0fc818126954eee3ee97d8a72f1d5ca7b537f853a5a8299ed33d16e25fdc9f08b02a6bf0d14af4533d93c22dc4ae88bb698f3242490b8c0296e31f74055448f8a36123a49ec60328d11e26198935e88b7115c921845b121902ae055964c8b7717b40fc809b27f607b20e3c0c729cd02ae03080ab0b7654543c481c726f2336a3c4c52103f21d342f88789242d231e032802688af164c29687812a4a243448b88c526b2115c30d41c78b76164c05581c700c22c2446387e12a8e2d72463c1f90a42164c3a685f116b6276c3c4d48b11ae106c411931516e116ee03080ab2b724de42dd8bdb03f2359c2f5859913b6235c411936111b223a446a811b0a421e246a688c71a2a06b49b4821f190603f404c815e918f56e42dd806101564de46b38bdb0b32276c46b88230f12353446c88e91ad21da4a85971b19051e2646b88230b5a1b64b4845bb81564de4030860f0a421e2446395150bf2334c2ce893d1a2e1d3ca1381ad0ede5d9c6b7890d121e4c543d985bb118a110c222955d1ac124f603080ab0f121484463951519a616742fc81f913b64cf446b83a5104602641a2936102cd231e96a8191118d1e26055937900c2336c03080ab0b4e5c9449e8521036a581c4638c790b3a1d3c2fc89db11ae236498a88e90f121e0c35392df19111e26055893d26f21e22463d3630a2e231c33697cc98f324f4055937900c2353c2cc878918f124f60da96070b4e5c9405585210c023bfc297937900c253fc4c68b950bd61d3c4638bd50ed2243c48b931526b24d0cb2a8bc717b2184c24886ef2cb2499c2f195dd1579231e2d386010a5e4b54213809b127a063c23f857f1e4e02d4250c49527e102ae0308cd5015656e49cb80610a521f849dd974f19b2164c463971d0941231e2c9874d2e9e16ac2fa809b118e1e14487925727cd231e2c9874d2e9e183c5dd8be1035a4dfc46389310d3e53ea250cbd51aa6343c0fc84a0a77702acadc85ab0fc217d49cb8061036a5c949f993bb2a0e1674a4993f70b3a5dc4ad653f7a84e35aa9ddc5f5013607b40bc93f70b264eecabf88c3117a1dac415892517c25d840fc8c9b042e031cc0053f78bea2f6c6b58c8303f25ddc96f8c9b124e600441493f6aa0f2f546a6859318f1524e5ed8b9517c21074353876b2a494fce9cb80611ad11286307878d09414e5ebf080aa88b3167466940aba72e166405580610c1e56e4a4993f317ae34446ab81ad0ede14b43a6948b13b6235446c9507118a23a422c8d48a7e716649f9931119b1541e46b92571046235408d81f90bd6166404d85ad2b6e5a4407e8179043e4eec0d68d14a7e72f6ca838bbb0e9a) (ReplayFast.packedGroup 6 0x1a9c7685361836a169c218858b0eea48ca9aec0ab091a14840ce844b0b3a18140c480ed01ca03ac3ee898d172a326c9438be10d4e098cbdb8bc70f424d845ec8613092257740138abd26b94d86279905ca4db138c6b04ec18c3a235c41181f926c1349e2ce86d98bda547a2ddcd27125d08462f6951d0421112e2dd848d267a02ac290819d0db24e7c04d85ad24da0d14ad4935f0d6e5824a5e9621085610a425a8ec10af215fc224844b2ca65302936c5ad01360e949fc93b50b0e06bc23f842b03351b662dd933d091a4de40c480ab036a4e7c04d85ad2aca07b40bc86d919361f74932926d190a59146b3526da67a16b42cc94e6a4cb49b45ee46d981da60022ddd33d0b4e123429085bb0db2026c213847f0b0e585cc1546d98156062499e848d0b761f749bc8d4f1aa6343c2cc94d08b77062499e848d0156181429086f3036a581c3ee93690ed6169c9bc85bb0d3e145c6a7859917aa17b430e88d711b2208c47486d88b77062499e848d0156181429086f3036a581c2d3937924ca026c9b1842728a61d2423f84bf0f0612544878f27104628c42dd898ca4cb062499e848d0156181429086f3036a581c3ee93690ed64de46a7859924ca2f529b4c5a7146e354c04d842728a611fc25f84951e4d1236246818901561f8c66d4d578afa06cc9c2479d889a162a246c79d031212346ab8bd7242b496490b448d83121864246879d29c233625b8c6a70f0d1e762cc818901561e745b88d1117ae1f74b548d5c96e31e7430c848d0b32062427c85e90c36235c46c882311d22dc490a80ab03125d3c99e85a70b321b669ce86030db148562cc8be1242a2eea99fd36917751e7699e85a701561864246859903125c943ee879d1aba31fc5eb876b0d4e49962f694188f3b17a40c4933d0c32123405586030b4e5c943ee879d0ed613e42cc861b11b223a446b88230c061e1c92186a70e921b645ca479d8b3217a427c861b11b223a464486a70f0e159c2cc84f90bd2186c46c85a708cd12360c48cdb16e2524c10d933d0f3a12342d6809b0a4e4cfc9af86b72c5252f40598ec124ca047299fc5ad074a4fe40f985872e62013c23f526d97b62f846a1c7532bb11e762cc8189091a1e74a458d5c8f3b123499e80ab0c06350c04d94530f3a0d1499f479da67a3b5c29385e90156180c6a1809b28a614bc2d6859903120e940f985830b0e06cc242869f0d561e74a0d861d0f42236493688e9282a27fa3ced33d1dae149c05586031a86154c04d94530a5e16b40c48be1131a4fdc3ce926d178d123699e85ad0b3206240da848d17ae539e2f6861d11ae208c2dd448d8bd24cf404d85ad036a07b40bc85990312123430e88d71046084406380d529cd4fde3b585e90b3257949fb97b6a9270624a498d52a9a35aa45ea54938ed606246a48599267a02aca49876b1a9217a42cc86030b4e2f5430e88d711b2208c47487850e921b6636c9364a9273534ac5818b17a94d069979340a9173444b548bd6a8b75aa46b55369a6d22e52a0dc5990bda187446a811b28365aa4a2d8d38a837346ca0b8d08a7f7062466d53f78d3e13bcab88bd8a7e300440118192a67b02ac3f1933ca73f0624669533d83122cd40c48cdb2ba21232779c0b501f11bae3a49532891f027419f848e8d6b181428d809d26c6109c3ab84810d5e1bac35a4eeba6ca156c2d2929e9c83561c46c4d2b8bce061c3a997689a4f4ea41da48cb89f2334a43cc67508811e262778d64891b06245d4446d8b4e54342aa8433004d062643c848d08da02ac5b888cb0fc64ba404c81f90f124b9c205819f0ad622449ac89091dd634ac2d381891b0d1e2697481f907d25f7c2f689092ace49dc46a88d711c205e4693811b1046224c2d3841103da53c43c448cb88da21e424697252ffa16ac4654d87a642342e685840a98f301340cd48cb8b4e05e4ab38ef290f302ac3f1933c90ef0c3484843798c061dacb8b890d0f0e1e1434f874926b64d941e7887706f209e4bca82d490ef1dac43c8877119624c4b8a448d81564fc4055939f08da12343ee8e410fba02641a2859d08aa5c941d097fd0b4e3b2c0bc8c791b0e324c34f846305b6428c02693f38cfa10fa9cfcb7101564e7c9f8c7e317654e7e5db89e116054d7629a85e29b2323b4434c869069d35f60da840093e705e49a8446d93e602ac3f1846d18dd27ce055846d13e61f74a018c729aef1554a3a936493e72e3c236c48d0b3a1a9c6bb81f9120a27cc1f480ab0fc62dc468284eb1aee07e424686a70b3a17b448488d511ae2364470811b104623a445188930f0e15ac2b3821f08da03f40378d7c93e70fa405587e316e234146bb81f9091a1a9c2ce85ed1212235446b88d911c2046c41188e911261e1c2b5821f01fa104419889f2920b24142054d7781562dc424687e31766361c353859d19262eda663d5191121241697389051119324e3b586fb0f0e16d4a8d46fb8ed6506a284c3e107d22f4a26cc60501da1bec28444a1809a4a1a246c48d0fc602aa246cd77094213642468b711926331c6c84d2ba5d234aa99fc09b0d6e58842d6809b26be0d14ae9960901663c9a649cbb319263bca69dc88b0821324e0fc809b0b5a4fe40bc80ab0aa6180c6a182751a765f7c1d28c93276a3b2c82b819f05464d7269dc0ab0aa6180c6a182750136514c2d693f902f2))))) (q (q (q (ReplayFast.packedGroup 6 0x172c2e784e3261b161c11a42278b7a089a3f5c7d127361352065c413108a212c44c87eb0ffe1084065807c85eb003c00683c106260bd4324835ea4fb1984254927ca59b00ac32b84a91943118c2104c9d80c6019c2c581e1074d2aee64f951f157654e43f1876b0b42329c2fa9329194649cc2d185230a2232746508073261a106c2aa90d102f21d2496681c2a61b01cc98680d1174554e664f85fb0bfe328c994d3291935547e3e4951f19354ca6653874d0b260184b8f93291831547e64f8ca9012230643f18529194e49cc65185932e3e1d34994cc99264a4ca464b5459a8b230640d8972b2a3b0f741f19227193151663d6806119354f6e2cc95aea3ef0f84100859924764f6c8fb811b02665162a8dc5ed124554662f6861ca7472af42355329aece4e8c9944c3b837e0e62419c3e92ea508469f7811b042102ae41980ab116215742694c33987630caa7bc2432e2549b6104926c9dfb1dd4a7b4d798b3235e271ec5911c790f2636997a286c30e2c1e48efd06c20bdaa8ac52f2c69541e011961aa70316749c054bf8b4252fa93ec03724f94cee2f5933a8b7313d42dc54ff836e57f2a7dc5932b214c36276930c8fdb09543f648b5806222d2a78c4930da9539e100932b02361e64b7e54e389fe5942a68c3330821530639787230985524e37b948f8a321312a45d6b719bd1f3e08d932b0f9e1f442e196fa8acb56742b2545f8ce212eaa0dc3b9073932eead18cbb04ed506620c8415098d4aee1a992ba9fdb3ce40968feca7bb14d4299835c8a37146c9ee46a58c26124428386a50ec9387e2cc8e1ea7f7027c9fd53c9a6621882358c6b127914fee2d695e103e14fde2bb839ea78317ac9e053c98d56194a9cfc5312a7547de0d191f6a7331bdc262538783ae0b629c2cadb26d313dc6a5536189fe13cc56f535d88060e7299fc08b30094bae3798519097d49b61a89738a4cb023492e4ed181fa0582760c7532ecd387e2f3975a9a4b1d3c3a98d249aff0f846bf498f8922141c26248a5866a0cdc63246ef80de07c22b8c6b708f91236248953e831314bc30984910a0e59640c4446b8c264f2222dc4330aa90de627f807328bd084607f94e30ad2134a0c4c6ef2fe503ae3299267270d02ae419811b11622354b1540918156062499e848d26f2181422580eb00de02640488a3314623214353821106f207340ee8bdd08b64a5c24a857086f34de464286a717ba0de422dcd6708af1d4c9f393b30f050de69bc8c850d4e18142d393670aaa1d2420d846b088a35842488570842302649bc8c850d4e28c4519806f01da03940a8813b17ba326c9d8826310e2359c2d3818f26ce15543a4841b096a11ac221844524d9024699e844b091a06240558211131e4cf40758099114a116c108809108961154055848d031214843798571033a130c2ef84952cae1ce421f863b0c7e4ec40d7817706b60f3c64d83790d4e320c90a8b9486f3167422b837920be0c3486044578c1e2f6c5dd85e70ea606b43b78456914b084499e844b015612340c488a5131f05e42ce93790fba1b6493248a588b6084499e80eb08961154055848d036a026404885210de615c40ce84c30bbe125439c843f0c7e4ec40bb835107a20d0cbe3445d86a205da108d33d01d60264225859d01561234302818908ba0e94108898f039a22924c7c189267a1234055860508961674075845d01320e9410885a7012207bc9b38555035e5dd494684150a4215c42488495131d084670f8179039a084270fc091013203b4943813b02a203942d381ef26ce15542c381af251a105425a84e3131f4ec451684f32cb5117699e80eb0132112c2ce80ab091a06240da845d02f2077410888a588aa14843798571033a130c2488495252e10c432389b5145a1ae435384f323b5084606380e50422263c4c6929688bb02ac0c4933d091a112c07580990b4e01bc30293670aaa1d2422e845b0ae318149cc445d88361674248845d08d61a9c5ca8c810bda061627981852ca911ae2ce8783114a11aa22ec4930922174420a852f08861114516936088b74cf4075809908961674063837926b903ae99e848d26f203ac9fd43f18ea654e4975876881d7112c2ce848d267a148422e94bd018e03ac1bcc1f90bda58fc30e40eb843602ac99e848d08ba15c4225859d0312183c5dd81ad0ede03ac5ed852d0bce1d4c22d972c81d70624246933d0a420d140b280fd043602ac2b88bbb2b622f1c0d6898d297a03ac072819d0896167430785a728a61f740138be1021e0fc45ec844506f115c629094bd01d60394076834502ca067430281b52e4a0e84bfe87dd0ade15c42ba85a7291e5cd40cd965302e204741cc84912dde100a22ec0ab091a14840ce86f30896181499e818904363b041d281eb02f211740b3815f0986131439c8491092a047439880190366019494b8ed119063204279946c88bb0e942ce860f018e03b40758211267e2e5464d92871776098c48681ad0ede3b7487f8e1f08ba2312760c0ab091a1bcc290844b0b3a18140c4936903f217b430e88d511b2046c9f788e91d82057c26280fd0912124410f965d0ad62dc46404ec1a6d217b4225859d1d814da6055848d0a420674379844b08aa181499e818904364d740af84c3098a1ce42eb85d109221254249811d00160064033806526c210fc3378b951da3) (ReplayFast.packedGroup 6 0x587c3e38a9d01aa1d3c5774a9d8e9e2a7237ec67730891996c2083d90d8660fc33b82f90cca61147b24665b0820f6436186bb00863a840288f5b05f260fc33b84bb1e7e14e437e8ac70266199237ec7492c3e1f1c1ed46c38d863d4417d8f4c8d870c1c17e90508d770be4bbc983e8ccb1ca47ae43d9b08260fc17c90751ea60c04829984307b20144bbc43d985f20c0482986770f8e1bf4bc786c321261aec84a908b0602414c17c8677097640043e38033015e5de40218ec90cca19dc25d90012c660f6414a83ab05ce214c423928f2d423c6483484630562423ac21cf530602414c33b82f9308661163e2875d0c921bf2c21c2f90cee12ec80098432ef151a62209469253d610e84a961f00a2422c29c8ac7019e034c5f7584185f203dac1fc2f9307a03dcc1d4745878a1d141af583db07a0c2c1829074b07b420417e9090b0773d4c7b082ff1ea160de19b840eb06b09140484377834e0dda9d2c183274960ce12193249157069c45547cf87d21f3ab1fc5ed03fe033cb1f861eaa5b54b4128583180ca045ab0fc0512c3d60be13385e110bd60ae127824b03625282971d47f0b1524ce1f492e29163111427a84d28b67166427985b32cba4fbc45888d51266186c2da9494925713dca1d45b38b321dac2df85b312554cf6124933ca80f0fa4a0357a1a7120fe43d385892f4208e2bbec5f903025df20e1c1813056083c41288231036222c0e18133082160ae098812f08224fa40e15803921e245c48c8823103a224c0c0820f3006070ac14c01501e5608627a9490a49717dc068924aa997532c0bc81c2b03f180c2f1533b83f24cea9e1d3c31221598610381b1047e08da45fc1b1047e5c22350c59d0e9a22fa2e2c1b1047e4cdcb3093b08a5b1e4c296874d0b8a249c3504c9183f203442788c90b00704b420857fd8c0a573abfcc67b2f695fce12f825b0729328632d8ca0ad531a2c36096a891f7202494d92710c6623eabf8c76b0fa15f5e14696c32fad5fae3008427097d5f9e2f8874d27594b8e3c692e3292938f60c180771c791bb6376861cafbf4ccc991576f82f24ac2b74c019003e045aabbc25f04ba0f32a8ec53306bd52162f794d6a75706c411a4a438f261d3c1a5876f148616dc9df9577123e1584a424a438ede0ecc9d58a431101516605f8116a6131d3c3a98c5ca1a73d4c0908ec89aff35fc60f83df1841036623180d89aaf1854b744ca783664c22652c30521a5327e3a98ac695ef1d3c3a98cfe87d7331461183eb19692aee0d78d56902f1dacb9645bd994a16f459488170fc232a2462c3e903f21e34990856b25cd205e55d8c9b048230641f4876b0fc62bdc65345bd994a2e8c3f08ca9294a1f8c65345b1834e557c0c088171032231441185bd0b62084a55dcabb02061f842bb85a30fc6326c6548ca3194e01843b58c1927a65474bb74abb993e2ca43f08abb1951327e2d587e30206329c64f87e11936516465457d38586494abe8c7092a215f360da81f1073a021404d955c83ab021404d81d52a511fce2f987f2af9708fca1956df84625b7ab65c2bb2d955ede0f381d30b154a26017969b25124832b91c2bf2e455e8e18d94d8a55f4abcbd4499d87820d7a459c1b104825c2241bc19b03e1183e3cc83ed0696267498142278c1e22bc459856d106e089aa46d48d0ca55e8626e87daaf2b1dc41f38d86aeef01ac14757738bd6166c663938a9217166448557718ed64c82bb0c59b2792102a0c2c597088a0612badd3711aed03be2fd93712f4d039e07380ef004d23362779627119a2352babd4f70ef259ec1cf48e791ce23eaba4c6910d8d36be29885330bae17646d757358cde10fab98c4a308c21082832c36306ce4192700ce031c02162a957c387255d5c8e18d8270ae3b1afc17256918dee130a23cc4792d2138467088ae0ae37353c27a8d60ae2f005400680a4ae2b04947a95713802a003405056fd83d211ec05456fb820e203442a56ed909a215cb54c27f000a0b8ab4cc1bd29ee178411e56918cde1ae2b40c5ad1e4e009c046847eab73044428a95b8acc3051c994c20304694bfe8029357212d38f697f8e3c93c717dc95890d102f2106c4f1820e8a27144c994565b836608fc0868234aca70dec1ac564f8cda1d72b26c017003a045ab24c16f041959162f385e90bda2fba9edc76f27b558d62fb85f91b0938be71797a8ac571ce413a86710905586e2cc94868a4b090c292561989fa034c09cd5472c9204e2979d2f325615596ab29056abfb31bc1998ca4abef196c23180812cc2108216fc2df254a09f2af4c0432bcb19c413a55e18a6a14bc0cd53d58b4e06449ea55d38e820d6aadcc1b1266e08d40b28203276156de32b86892d3156c632d88df0842226442255af8596078c05055ad817a0bdaaced3e70316230c415820eab23003408b5583ac32593c0dd823c958b1694562543bad024cb69969710a68717e441193152876560c9a1558b9042247ca1d94672b0705e49dd501789c2139422781129ee30a94b354f499e92405c7a0803b1ee1405e0198037202d55fe8729101053e433aab8d01306ce441aab2d087054a429aaaec6992a51551e2f484fd0c3d233630585e9119954fe9719710aa7705bc0c9551f8a5e547aa9cd4452ee6547e2998762a9ef1de43ed539b86a20df4013826905a94ca608894f70486)) (q (ReplayFast.packedGroup 6 0x41c7ec8705083e413c6fa86bb8d061aea407c80911bd107e159841e8e0b0a5420f41078162015c094810682af047c0a7813f02ae3b0c7ec905d0162015c083c71f20c6132c382880f020d03d607a8cba901f221c4074ce1809648ac99340f599c2422cbb68f52807712f418282ff07a60be401d80f5197633847a99847211d338615f97d304de3d7a65dd0530e62417a07ad849007603d485342b58db6066a07ac4bd060a1b5c17c80f52fa660ea07ac2f9308d00ee25e830505fe0f4c17c803b08c6117c15a80f5197609bc94380431d4132ee15f82c51d9103d68298f4d1d8603d436146db8b4e4d6a15ac3d3097a0ad401d845f20ba0bfc39a9052856b00ec23184bd05fe421cbd18eca81eb053c0ab8ece807712f418282ff07a600ec07a905304de3d4a07ac03b097a03d418282f904de4a1cbd1827100163a8431b828f07b23d3a07ac03b097a0c141e982f91e9a0ad482786db0d3e03d41478697197503d620d800b002a017c07a815720ba12042518ce099773b6420f8fd920c63b142518cba9d8b198476284209db300c4761814f01ed3b1644b88e50e0a132c65dc73520b91b6e24f84bd07a60be401d83051e9a107c7ec80b10cc21afc65d814f1d8600c46508897113a4a6c47f86db0f5a0f5c1d582e699770be401d8346883f04fc1a342b587a60ad476183d9854232ea15ac3d3097a0c147a6803b05f2053c1a3403b8cc212f418283d305f20a541ec8029006200ec76282b50d123b647a68ec31ffa053c07b80f12a2e127c00e8fd924e2211444c841f0a6e066a76ccec5057e0b047654ec585fe414c76482c5210d0f6625e82ff07a60f643448ed907b21a2476283d307b21a247a84df58e3e418a1ecc4bd05fe0f4c1ec8df51db20f646fa8ec507a60f646fa8f51a09e0accc244ec7913a588a1ecc2951d8e198425e830507a60be49388f5111e223d444c87ff0842127c1ec82b500ae01f408f8fdb055603dc7a64fdb81ee3d3a1ecc295097a0bfc1e9905320d20f64157811f2d663b227a8c2950cc21aa276cd05320d20ab48434ec5857e0aac83542b5856a3b141558ec2856b0ad4160904e9d8f1984b3e4df5852a32ec25e830505fe0f4c17c8ec71bea0b047a68fd9007e053ca8b4df585f2414c7a98fdd008637d2763c2f91d863b247508eaf00924b2265dc68908c6198435dd67d11bd12f683c8ed920f6198425e83d320a21b5c17c86bb1ea20b1415f82c71d8e60f483f8fdb307632ecc224f51a106198422a928704e2003c02680430c7619c47ff8ec720fe3c6444b880920cd32ee4788fff009232ea78cc03b1e313b661e990510dfb014417c9460897b12f41e990510dfa3b6265dc89919753b6625e83d320a20be476c97d320fd3b661e9905105f2128476c8ec707a6414417c928520f63ffcb218f51259a225c4049287001e591c13890830c7641e4833c36720ee0d741b9837d20ce0a0602c868905420a0225ec3d320a21b5c17c983d3076012494382f907a6414436b983d30760124ad190830cbe3b6476384bd097619c433e907f20f6612c65dc03108c6108c6508537093e066c00e92ce897b0be41e990510dae60f4c1d80491db23b1c7ff8fdb20f64a7c9f984bd19753f6e17c83d320a21b5cc1e983b0092568c841865f1fb6612e44e88f5308a41e2c23c67110c1611614a82ad058e419c83f98438d12598e23186a89fb700b417c83d320a21b5cc1e983b0092568c841865f1e32118c83f867104ed3b661e9905116ce0b1483c4df58276545a5b3c2f90f77010c94343d385f20c24181830d20ea3d441e98ec7029e611c361c2cb068d199600a80f087a70c2418190750e621b5c13083d316ce00bc181830d1ea20c2483a86630d860a9c23184b5308a1eec6fa849f0cc937d623182a7005e198c210889d11fe23d435486330e9e1b6a3ddc11f027e055c7ed907d00ae598cb9844b585f24b1a1e9c303061a3d4436b83d31ffe012c6fa984305f212d4c22836520ee05c41ed83d10336180c3d08547016a20b407c44b580963aa42a884bd096a066c0b785e30f760f6a1e9c303061a3d446fa86d730860be41b1836920ee420c33c83d300960f6c1e88ed907864a9a1e9c7bb078a0f4a964c0b325912d9e5b3905ab093415cc23c30320f11aee17c96470cf62184c23983d057e1aeac23d83b057e3d5ac22d08306064322c21cdf3060638225b3d0b9060641ea361d07f06064302332c6c30cca0be45b3830305f203dc3958f6096cf03dc7a846c38cca1b0cc22830130851b0e361866505f22d9ca6c8ed3060a3b1ac22c66520a20c14c2346c38cca1b0cc2283050602611e3959060b08b1b0c332905130870c343959080b07f12949fcc12f15cd2fbec218bee8d871b0c5b3c72b0cc92a0e54180d301aa29ca541ca83019e2c323e3c4a90a722d9a361c6650d86424c03782f92fa660fc33e87c70d760afc1d493f90b5a61141828fff210641fc83d85390952118c6b95845a19242e454e90090a7235ccc21c0d3158d60feb9186baa1271efc3af46c385f24b1c3614a9da182118c85c46c38cca1b0c3e3c2f90f8e013425d8677250e0afc85447c7809a0be418292870dfb0afc83c46c385f23bac30183da8d7742a418290788ccb0be4c1f984107b21b0c33b86bb09760144021866505fa3ffc83d8ec7025a1bf48418539158e) (q (ReplayFast.packedGroup 6 0x179c49189a50fba26a22b8c90911ae238441188932716256c97d8a088897182c2b8844b0b4a255c310890911ae208c97d89e88c43186400980250042006c4a988bb0bce6134485892713521f7467589a48897186422a862112a6226c3bc983b049225e48fb844b1275226e2cc8415082e26a449583e31926149c44d4621882a07fc48485ed11aa235c46c890b0236208c474821302f222a431092e5135a60ec3b38779243e562453148a992ea18543bc974b3076067c98989548ae3209c29287e10a4a1de40ff896b0ae2169452e934530bd15c6c1d92e5135d149620a8013082e006c45485a90ae2148c292985c91534edc53745258a4e105420b85a90fc611fc454806f276e508491d8a63136217ec2924827882a004c20b801b1342254c2d485710a4611fc05092e512f214942fe87e111922652305c531082e16b49108ed71aae250c29689a113521f8c3da89a5104e2652296c1ff276e488476b89430c1629bc3f187b5308e29c4679852d14c5250e49585ed1216253c4de8337120124ae49d892b135124e69f4938b02f22234aa18558919b08fc0d893b48c43105420b92fb03065084412958700de52ea2b1c5e70a62105c0ff89091216500446b88e11046224c97d82152716158c49c894f119a250a2b1c0c712122384449938b0a62105c27b963f01a2158c4b389c10c4233cc46689648c43105420c86212b9d259e298841714e225bc466c5ad1aad188630289f48ac7105420c8a0f140a5ff44e141c587c6071229ec9d913ce158c310853d130514b62f7848b0a5923264d488270fc62692413d711125e4c5420a8013004a008400d971f0bea4b7cbf288ba8a7b209c3f0853d119122a64b785f9115123261d587e3082a2334c3183d68a7b209c3f085291192167c29e93b725ca49cc12189b091931f843f185f70916613c0ff860b1152611c4648a630a5a29c2464c48b0c165c4449788c913d122a620a897512de0f8c3b594a7260e5f944b3453da76e298c2fb841d0a79209e3f087b5104e4edc52b48278f6a25042fb81ff082a503c4108827265622a4b88924b26f60ec40bc8a4712ea1f8cc234a4780e650b2466d3b719e51ed620a801308320084c2a46218ac627649db87e1148d158e4ef89d913ce27b42cb8621130607fc2b189fd0b2e5dec46a93ef2e0603f44f786ff0f6a5a64b8093e08f6b26b42cb977b11c2224cc164563aef62354995879907c61f342b188cc8c4327944f389ed0f6a13cc4c181ff0bda165c31088d7104608544a080c72a6e033c4e089f50dee5004a0c860113d11ed627987b513ca192c32786450c7a5be44f847b58f2617acb0a88d710464c543da86d713061054aba80c719922792c31c52101da5a4277fc6011dfd618629884170b4e355ac2fc7dd14d56176050847eb0b7146437b97eab0b314a41219272b0af1864124569987f65a62a12c7b3262a5092c2ac5fd0a3a12fcc2a84c08ae3105420b85a90a4615c2c2ac6f701e16116127823a916323549f788b0aae3045c11e54898b1e5222816d845205a0d94ab8585391aa5deac28c12d2ccd49c607f9270a6371d5498d584f8f321e4c538584da6b220a497d921713414fa62d0938b27d2563ac25c7a1273d61261248060a73f185c103939eb08f17ec77f556daada084ac22d02d207e0d8c88355e9859257a2c1dc617037a5d2abb6c5d90ba6162a04ac09502cd4a0e35e86630dba4a0cb384f8b9eda3e2c1818fb8a86317b4a185685ad0a083abaec5810af61b4c17783c70bc55d3618d9646adf7180c9ad4ebd8de23af278cc65908c63c62b59c31307825d32750c1231d4159f65d58bad083a2ec2ac8c19b00165642b11cf9b1eda0bec7c554a7a8fa1d34a5355eb8b3a509aae4d5eb04e95546168955105b51596088891a838b166c2058889111a2244995881b26b215940e2487b87da1dc443d9302aabb08d42ef850eaab717a4bae553f8f325dc23f5c4450fd50b7e34482dea9f70344679442b890a12042158f26a98b060469f5461801a09da912c3a92cf60e7243dc87b24495016a7682d4a44b069c91253f38eea0d4c1cc508ba116551a9ebc0d12a8e493c1075395866e10429a6c7530ede53ea993c1f925cd4b760d883ff046d4b261f1953ea54f061ca02527181a23cc2924d61d2b45491e30c85bca43b17dc06881f92ab6487291fc231023148ae3fa955c8c6b164420e84ed088a18d2110c1f92a164b7411051318a6a5722845d24f281d07d60fa83cca0cf181491f5063a27a433c1b29130a0b7433c1b19130a09f173436a4ffda32244dc14b90fe9fb73be477482971db93d7e02094c49eb702cc9054f51834e3d3e97d934d27293b663b9835a994300c46504ec58e0e1b52761c099049537d689c82a5224d32ee10f88d50ac2186a406c823281d066602081988e0b013c21d41898c020622361c6430d7116e60c38e1e8b6301c4a1644cb8bee324225ec1f903464f5a20fc1f926950f4e2ce85b8820b167c22285b081eb0ee41ad405b80b649c4082880d109502ee11980bb202e046201dc03b01ea6122173c04b254d055e33794d4820f02c426596fb05cd00ee07a803b0dfa428a07ac03b097a0c1417f83d305f203d40838f5b248e4a12083c86104de19f492440f581ea414c7a6905b02ae041c82e84b901ed041e0ab81070d863b0a083c65708ca) (ReplayFast.packedGroup 6 0x1864ba249678afa5cca3f6c6bf0fd925962c98ec092c70274b04495f8eea4e5a4adc3e92d9125560268192884b00f4212495385a6078c16a413989fa04e24a7c0d10bea208c98a940f041e170c0bc92f2929b06c4b039436929706b41104945807e545a4a1c7a91df924ee186830122ad09ee33495d504a10016002800304f6483249cc663241924ae184830b1e99248614e8fda88b7180422d48c991923ba489382a922712326464829d053e3c42464cef90542464a462c8c9118a55fa464cdf5219d231614b829b232522a612e800d004202f4931475b8cc659c204bc5ad012e07b2377c363212d1a861b183692306574c8cb45c7837a5ee2278cc4b0e9a311a269d3890b124db2108c19b004e06cc94b41a7abae0d6484c40138c7a1914327864b0d4227c40d385c7035a27344f381a70d42260c0fc80131212235408d84f111ae495c41185ed0c32084410d80210036047426989d9267627f2269c1f9043614c420b8d5730166024269871f00c2092c0f293ff0429171e4f381a70d42260c0fc80131212235408d84f111ae208c2f686190422086c29884172c3654bc07e85c70496276499d8215018e1bbc4fe8d57301660240f2871f02c10cce19989008ddf276497489cc8b8f0244030894889e3086cc2b809100c2258cbc1894880271a84325864f0c8a18f44f889d9034e1a844c1801309e2171c3f088c51241171e0d389830bf21a8400984f103f210541d890d102f21d2410992fd104a23a440d94bf0fc225d2278c21b309228ca009c1a70d42260c0098a3314d64ba450685c71b1629ba009c9e7034e1a844c1821b0c9e008431e801b308e1d6cc1a8115002628d451789490e9a03fc7f386291ff213c43da8a2a802760d4c23801324ee2b1a009d835308e16ac00992e90bf232443778a4d140a1d34b7892fd19e51bbec1a87b480271ed407f8013004203cc3778a5309e203443148f388ddf004c01080f3129a49c452946a193b21f8c0d387dd13da10542ff89a9242a559c53181790302180c2aa85a712e917fe1f492368b8f618493b8a5c89a761849f38a2e834f069c2ff84d3143a1f8c2ff81a7143e069c2ff85c709a628743f08a23131652944af45ff8dde26b4010801b0bfe4c9445493ce8bff26b42e386a10aee1f8410385ff11762322350c9ad0042006c35083f927125284454c243022d1a864d686172f82168c2e389ad040e17fc46445c7935a185c0d885c70d421bbc2d5942b2f811bbe26989ec8d4326b445485c7935a134c0d38a1d0fc2069c0d886170b565d2c12089e70c9e1914511877d0fc6040c50f9847142e28642e3862b09d614a42918945142a1bbc35045c78b8e0f74bf348bb882a004c01281932f861562269c9ad0422186426988bb0fca248e301984a9177134c2cc89e7124622ec5318a572ef6235c92b93e7135122ee3b58013004a008400d892b278e22ea495d21513d1248e2698619083214c4b8587e491932324490ca6314e226a49d289749193192c32786450c7a27c44ec93731399226ec1595e289a71f743d3939f0bca166430e88d511b24fbc47484d31136269448e898691371f743d3939f0c32185c0de87792e96248c490860689a71e9c9cf85e50b32187446a93ef0fba186430b889b037a4f3c42f8779124203f437f974b0c0e1694269489b91921f74495889b12ae27a477f89e491371e9c9cf85e50b32187446a93ef0c321f7424f8607124624ac44d87a7273e186424f86070bca166430e88d911d21054bb387490ab205e49eb89572f96250244dc3f9040e008400d889b12b524ae46487a7273e17942cc861d11b2206c47488d527de10544f48923139a515497c958e92471e9c9cf860107f2081c2ba85770b4a4db411e86ff01fa134a464c7a7273e17942cc861d11b2206c46b92570fba186429b860712422324a6d93b9141d248620a802100364f3c1ed9863022d23263d3939f0bca166430e88d911d21f74454896f25a6256a454c3f9040e008400d889b83625f2cab844d393ce28ecae084d3088a28e2413c76b124224422ffc611083214c42ff96ee8fe307e411147938be24c6a377c98b01a2285a310c9571dae277a305c4ef0bd2157c2b3861b11b6510a2b8c09b24b9061603781848ac7165c4f793ef30a514f60bc86ee8423069c4ea40ab8bda07e427b80ff0156084465d452d82f24f5a292d3230bda4f2a225c2c72f69069e29e89d913ce112c30581a70a4a07fc48485ed11ae2384411889304264e2c0bc852d0ae2282476b85628a5b10542aa85590c061d24a178a0e8a4b166400980250042006c3f883df0a4a254cbb9889b0fba2692292d2211dae25ec49d84f7279260da0d3c44b0c1610540098025082e008400d81a71342209c3f885230fc6611c3b7847d134a22ec34f85f10c41069e225841503fe069c29685f30a4a28344b583df24423b5c4db894b066e101c4458823281e085452780c7019e146426186f7138d18862c987930e9a5092296c6210a4b14b43f085248a5b1f84296462183fe105420c8a0d12d629741ef92211dae26dc4a58337080e222c411940f149e18049758efe834f182c20a81c10a4a069c31087e112722832310c7e114b9069e0ff8f4f268a069c50787e31419182e2d685a90b4a15c44138a0d12d63d4452e457180260094010801b0ae2254c45d87f12ee6)))) (q (q (ReplayFast.packedGroup 6 0xc1c6e087f186d219cc6ef41959c8a065463282bd9c9214bc1b283691c8e377c9ee83a1032d065672482a5052e0a8c7278e3b1b4a0af41be8e4706ce37cc0ca8dde8f9b1aa43d7c73508ca39323bfc45508c6119472590c51c991aee02b812700f919ce02395e08c9f1f14339464b8a664ab20cac52f0a6a01040ca45ef8bde37ca31ec03f0a6214d405993d88bdf14bc29a819583ae065229dc56f2f0113eea1e912b05fa45a224cd43d2329111e223830706160bf486f4447887a3dd417d8f94887b0bfc1848f6688770c1c1858e30844708c40a4824b0446103e3f1822585f20f6a111c2310c7a052412396df0496100c1d582250e6218a443786250b565d6419883dd0e561c7c3f1843b0e9210f4a2694752f4e076422388b50ece1cf4bb281d72eb25e9c0bc80fd04461ebc327840f23a612a48ee4223881a2224445888d02364cac41188e9044612649f687f10f9a318a24ccc091716297ca9e422391164c5441188892656046ca3d8cf30bea1ecc2e193ed04462e32223c3bf017510f6bac80b3202e1244079443b829208c412587e30e3e1cac31e82472dbe100c1d582250e6218a44378625256243440bc81d703b210ec05996250922405a21dd44d2eb210f494f865508763eec7da8ea71eda3edc341802f054e1194af3920c8877111c21d90ff1dba4404207846524dd111e78b91e723c20f2c23293f8887710ec78a8f131e1e3c4425386bd24de1a9cb37443b87ba111c207812f0875111e8ee91df23b60a9c3a7928288772a5c5788d3f15b9103e253978923d23c4c8f1910308ca59b21e5cfbd23d6129c8f04225846218f4202840302925b7c3988247049618a443786250b56006cbac833107ba03f429d87e30e561c7c1e58383070a078c45a90172cb202ec00f80b3017a1e2c93390cd0caa10ec24c86190662111c2078889111a046c99588e9292a08943a7877f2611089635d878314be1a9c1128c54888f35a42238be109f635aa223c4470bdd12666799495126e224c20787ae87971c7c0da8811093222d4b2c80bb0d8e0f2c1cd44998e3e06d432597590b0a138424c97bb106d20461a083da8a7708c40a4824b0fc61d7a223c5f7093e111c4a044fb866214ec6a98c4d15ca07e406884fb102114ee2fb8331106a24d429d4835906a315249ac8c31126103a2f7cbb112ae5d8c2f788b91269255e24f8beb17166064ba988b8926b14ec5d5463d829208c412586290c4a091c2d596df0fae22d431e486f8b5a1c7c43748b58c26175c96147d389523a3205dc4e10176136a31ec1490fb202ec31e46738ce6547a31ed6df0fa6136c3ec8149046218a427085d70c791aee49a8957116a480c90291490d763cb245ac8b51e4245d48a180af060a0b8a4abcf851f963f4475686bb88ca1aea45ac4a90fda3bdc8bc812f116924d68ff91811faa1fb49044021894e3a3a00dc01b0042044a2c8c3b9205914ee2c893a6888f3374a3e892f126a495c9788223044a07e42b08bd717b628243a68bd50a76111ca4d4941989a312c27893ac90df544498b84992f7520d60fc883490671184c1f44db8c2615e426d85e28c9f3ed43278fb88f5f35746ad886f1a911e06ad98d5a8c9f128c7d9464b802e0074089463d8c7a1264089463d80c6019c31386130fae162a310c68b25110ff691c83fc85c71b04b5092a505c5142e3ba8f288a0b5cf47ce4415ac46105487282fd21ad10561838301229d067620a85050fca105c00984190e1e13a407e819d0a1a277c28289f50a0e279420a89ed0b3213ac2f5861b11c2205428a89410a1658044c1450b8026067428689df0a0a27d428389e5082a27b42cc84eb0bd6186c46b9257141227a446c88e90a2a2504039895730c224744e645058a0a1f744fe45058026067428389e50a1a277c20a89ed13b21414275943b13aa248ca7089e88a0b004c0ce85150832105c010801b02265efa0cec50b13b2261c4fe84190026105c271841513da192c32786450c7a14144f8819d13ca13f427c89410c4204444f089ac8a17261c4fe841513da276400984170832138437f84e301fa192c32786450c7a142c4f8819d13ca17a42cc876b0c36235499588332e221f2c4d689d50b8604444918941130627a40c595548a17261c4fe841513da004c20b841909c21bfc2f585992b32528a282c41513da261c4fe80130832105c27086ff0b32528c49a93592a32260a20ac7e300261f844fe876b082e106428884e10dfe18f44fa878d294624bc4989257262a23a420a89e90e9a17c43d786d70a0a164c3c089e50d3e282428589de882b004c3f089fd082e106428884e10dfe27d4a518931103623a420a90d10762611c3a48179297e255a504c74d3035108e231842289af02cc0a084d730610fae6bf83ea940b00c4ad849ef806257da1bcc599192509ee2cf8378807b00f413d4079805601e24f3c21b30ad18d62f786348f4b1e9476240ef8b4603ba4e3c6612e61270e0ac95ae93830c1c7b849bd8bd252224b3c53512cd1fb618287ec884b19a421242f585ea5aca07ac37b01e926de09d97bc9363125cbe849af859e5bf24d4c2bb2dad269639e964e934317b4b1a495f8f52257a4cac7ad00c1262e06197f4930f43b4009497badd6004a282c505002525e6524801288cf1674233446d8c0211b24bac59d16e125be2d0939292d7) (q (ReplayFast.packedGroup 6 0x2a4709929d057a11d4a7685d70b9213141949462857b051472280a91c26175c29785c91b4a140c0e0852b1c9e138415482bd06523704728812d0a6214047254531895227ba295c0a91c2639246d281451c8a175c29785c90ce2192c16384391cae09bc92987392f6a002c6e083291c96131c6ef8e51095214e4646829d06ce38ec723837d2d95140e0548e131c9236940a28e450bae14bc2e485030ce2192c16384391cae09bc92987392f6a00a46e082f90652392c2638ddf025a394425487c710a2227c0c0880b01c1140e0548e131b4a05147228e4f05520af46e084e105f20ca472886570a06392c23192cd0952227447f88f50c5a1aa2281c0a91c26175c29785c90a0353b4a47929c89c3393c15e80a91c2636942bc856f28c6392c24184630a02193cbd98e5709c2377a280ce4b1b82051472285d70b923944263830b195513866d280a91c263924a318e4b08c6051472282a90a5e14e478c8c8b112e0ab440842bd828a39146d282a90152384c7248049064e0af4137867304ee568ca3182ad1bbe195472b8e4b1c763c643448ec689af146424244b980920c9c13b44b78a5e14d42be856f106d10e616395e4864b14bc2bc856f0906121425c94ec856f14bc29a8c78828b02a4709831b0289065622a929c828b02a470981452c8e02a415b8e12828b02a47098e57028a065415bc2bf1c91065605484a11c2505160548e131c92051472786712e4505166ef80a91c26392415f92851c9614e40a28da50af215bc34f846309060654b218dc0832b14bc65685d70b92031c0ca8d7309821cb4263419581aa2f9a0a2c0a91c265364054831b1c2502a605483251bbd02a66f98145007210e4727865d056e39240f18195059605640548455096e38ec14d86892bce1fc225bc2b702b239240f182cb015210e42ed85790afa15bc4d6804508fa148cb5c824d070608f20cace49056e078c0a28dd506d2395c01c84391c9e06541308e4509ae0a9401f814d0fe220e440496891c760ae615c8e62828b0da472b80390872393c15b81951c9209840a284b71be6078c2708e45054a1fc442088d309ae00fc31e94c704b611542308e3a89c3392415b81e304c206540a2805d087215bc165971301524af408b44b79c920adc1b48e5700ba00e429780452a0611544c184391c9e197415b8e491c8a0a943f88841096e234c71d9693057214aa0a2c1450276135e327832e896f10e4727868905360adc022884111a620e4404819504c214bcb478dd5096e10fc22a8460896f18fc33a863d065d118632e829b0d121aa221cc3251bbe192c1b48e56864b0adc02085ee856f175c2bc85c90ade369419284d71c9a0adc6ea812909c210e4335866f1ca212fc725847f094611845734439864a369421c82991c761a4412d84b71c8a1c9c38d8dae8873138426b8e4d1b4a0adc6ea812900ae15e42eb84e3096e39147248325059a10e401787f1156a2adc41f84f32fb513860ca84b70686391215bc4b71c8a24d46d28325096e391415b8e3b053200bc3f888410fee20fc44e84d71c9a065417c85d90bae14cc298852f0af21c9c38d8e511caa138436a8663138e5af4b7486b11c96127c9c644d7864a12dc3998e44864b12dc7228da51c9e1ebc7278da5005e0a9c3f8884111a619741928e4d0a065a4c72a43258a02369401782a70fe22104469865d096e39140ca8e49025e04a46e08dd5064a3944adb84d68a0712dc3908e448a0339246d2802f096e391432e82a70fe220fc3ff884111a6140439a8e4c8a03119403e805700b2375426bce3b05661b1c34086a8896f3694017819505f20a8c3f8883b10b612dcacf8e4c896f369419884d7096e393c38c8da50662135c25b8501024e140c6ea44d79b4a0a8c198819504c2135c197856d0e4a393a26bcda5054600bc3f8883f0ffe1aec6ea84d71c9e1c64281ce4f1b4a00bc15187f1107220247248e5526fe140a26bc2a3005e1fc441f87ff0d76375442088d31072202432e96931caa135c46f8e3a8adb065417c82611b820cbc38a966d1ca912de0ca8261057a12dc19744398f9a10e46d2452bacf6395221cce450efe10e2280c02f05461fc441d885b032a0be419e4439805e0a8c3f8884111a620fc45b87ff0c32365c2eb852b0a5e172472685011c9e15b422a84611c9619bcb9a843900961c8c262456d9c9204cc01782a30fe220fc3ff86bb00fa375402c85039c760aecba4450182660a8c017865d08ca1aec354850100fa020428186830d0e1a142d0848b034a15b445784d48f9b1f346d244b78a5e11542318e4b096e601a3e6c02f0e56394433187311c9e0a9c3f8884111a61f323f8c19505f24834333865d1cae192c727477f8c5237ca0cac3db0fc6065215ec52f0efd065643782bd1282065463289c31b821fc443747cd92ae1f324e1c30d0f8239420cac9c30e6206524e1c9410f8239444378e490bae14bc2e48e4f05360a9c71d8da50332377c4e1803f008a370472584c7061a14e42548cae9387392402f8983032926b6298853504b6017c01385db0bae5124050814501890666297853503ba06624c1c9c31be5255e341871f1ca925064378e49032a1764299857b0fca1c7c3ed80f506ca391a49ac1491be522d62318a0490df4b1c72b483582a6093a408c80f1c75065629781952126395a0cace45032a) (ReplayFast.packedGroup 6 0x143c50889a72b9629b2287c50f130a282c4d081810c7f166c376450f87ce4dcc4d1935514cd11a64b8895926e625b2180c25d04b20f441ea83430dea0cba11cc23f04b2096c088851302a6053411c82d106020e9a11cc1110a2608e4180d3cf07a203b41808a1314622634292896086030c044a8896912ba4d4c4b84301860229b49db8a1a86030c044d3852514410c061808989132617a448543018a4a274211cc3a327e2194412c825b04be40b43df92ad11ee143a00fc0110222145430b801f02be059419082390afa161c71685cb0bba1244779401f9c6e044428a801f0e3e058a11dca1f22d23e2c180910284735c241e8401f9c6e0444289823b0aee161c0de81b11c5a172c2ef849104720ffc00f846914ce282c5369373146111a60a7825904b611a49af83a30e2e2314287c9bb136a26e49b989b288d30f7437f850f0c7e53541ee806f132226849f88555133e1e4c2cb84f92c4e566c46c85670ee2228c234841d140d143e51b8a55148a143c4b84793948228f450087931449267e008801914a228a45258793140526464c6899313222544287c4f92ec1007e1e7801e8477031c71b86ff0222144c11a9709047607dc2ef83d107ba143c0768c65133e269c4c4899313221dac2cc87992ab5319671c8c6514264f8450d4e39946e4f845364c6598ca4edc5184c658f323194b3f88209c6f044428a84e51236177c9864e1d8222009ca7f94112bb933ae675963083ab07a40ea4e1b86d2462a6edcddb1c360d9c71b4ddd9c3a37741b38e388d8718ec3614e4b9fa60d9c7d640f98016005407c4e4980b21a24ae644178832105a723c46313c9041e3608106882f105c71680129c8b0354ace401f803e5b9a71dcfeb015a3e6a675c01d001e03e23e2cceb20211ef6297981e8dcf1f143de86e69c5b145427140238022008c0cd4d218a4e4fd2373c7470dcd2d666908b589c27005c005819a9beb24ac05b88769be7460c87983092365379e01d90a896b32d648724ddf808e01248164cad8b4e36925f5cbeb195924ae01d8dd5125642426eac03b210124ae17d906090ef21dc4959061060e3d8243bd05310ee3d4a431c44710c5370606082349b5b04ec11a4da58c06518c92496fa9b2f180c2ad4d73a04245ac1b3915a89f745647cb830b22fd0bc617882fd060a40a2178cf4505fe3d2a177c2f105de18e4a30449989f612624e6c1172be212544e6486390c632966b9830d194935ce7b483031f0d32b665690e69a435bdc86b82ff220533ae57882ff20351a3634686b8997743948138363230532be00e800f01e132b68cc830322a132ae00696389927075c648c04103253236a9d85e298e30c2c72d4c658bda085262ac30b220530ee8e8903506d243ea5f5cbeb221a0bec8b64beb85fe576a5b8c30320512d66b7a914e95e3408c80f8309201d2b9e0c085a12d092ade1988133024e3fb255ad0c12172117c85e47a3915e54ecada42df8f461cf43ed4005800a0b7a538c5ed2ade0852537c5992ecd29ae146828f0ef230ea531c1b324c929768c982a32201295e1ef923114a71c842054a4fac9a5642526c091184529261258994947717e49a74a398f4e0f32431c44721de455c1808fa2872f17c43c6876b0e9a0e5c9e946e38cc2282443186e2946b4bfc82b8365215928ce179953505e2082c2f14a2fa45e5e7a515c16f0335288e5118a2b21b20c147b74a2b861a0c0c7c64a239f7e4434180916c943f3e2c182830d21ad287605a92ce9433137411e4a17a32e43941b29182942b1d9c2b39476925b1d4c4964a0f8bf251e2506d0d1271e4ac22cfc59f1146206ca4c4a098cc200dc2104a05817a045a4fec9fd025604cc75749fd9d9204a47ee49f5a11a3b3c0968f5c93e333a41f48c2493df1c7c3ed42a78cba0a9c90649ed9bd2129c6f349e5854227924f4c6050989279601597dc93c304fcaf849df80763d84840830120c12766300846a93ab1804a2649cd8c0a13024e3c05911be119401688429387582c0cb43b790fa0eda080c1ff0bf20404a3349ad8b46582a4c1d517001657c24abc00b298516c60c085b092831bdc07684c4926b163ca1a48ff850a0e7245bc18b03022d62457c00d29392276bb297ac910f06d443cd22b073d13a634c839e8037105c009897b00361c3c274486f8b321d3c42dd4c92ecd20de0c38bda903b061c3a9903e8e4b1c941cf40a5801e0292408c30b06991fc69d881ec8fa71d3c9df8927124a207447494be8f9b168c436479b8f361e9c1ea47c78b4e21b23d7c1b1048208da3bfc0652c051d8e2658d208e5b2b2c393c33718e11c961d092ae8e4321f4444471b8a6a5472010c0210fa63a4a35dc2310296092a343c5e724851a166f48e9d0a723a3a33ac675054a0a8c6d646759b3e0aa4716463d8bae14bc2e494ed253a11cc26245ef853e5a222b6c1232cc914c616988c518c914ae29785790ade21e4c0380450909008625280208a070abcb5d44e18462092225cc23108050af6345827c828b1b04b4a868310ae221c38140a98152384c15e95e90152384c15e8043028a39142eb85330a5e14d42e48e4f0972392c2708dc10a02395c7248199058a377cbc985391ca2131c2548c8d053e0d9c71d8e4706fa0d72280c5330a5e19ec3df876289c302a470982bd04de0b1472444b98152384c33e84b90a5e))) (q (ReplayFast.packedGroup 6 0x29465288cc2998f0f9c65f4b3b866e31ca576c0d515d91d563aa8d3a881b0f9c9228b3b0819323e0ce802698ef5fb456644b1896203da632c111117d30de1f396b7183d2db6049955096d3162c34c9776967722242e1934694db143c923475583161d52533c3e3199d29561f18ccc94a30f7c6684a4b87ce2cc229fd4390a7d1d563aa8a0e948b0904a194a4187ca07e448a4a3d847e53e2518c7790f4e0fdc4f74a1b8ef20fec0de89ef0bc2099c50d823c943f1c7c50f4a218df20d7250fc4d31416286e0a4824e94231de41fd96da94174db41fc85892941281e1fc82070799280e01f971701e5280691e96871b8106be00b81af2a5127fe24394048037106400d49bfa49a276a11ac5db046926ee507888a936729ec9148a7493130f7c59949878c0e13724accb3b131225644c3824919b230ac4ca87dd19fd262666c89591311261e66c89590fc226224accb3b130e26cc67e8959121223549f789bb197a4c949e780fd2a9a15a4a38824f022233d24ddc8d9103626e62d0955e93671f843f18d01294a33fa4d3c51d2731261e4c38b3a93471c3c28a81112bf1261e66c898719961f842928cfc93431bdc39b499f8c521cda3e9c5f903021f4a4c9c10d00d926460ff8214931b0fe444d49899a024c7461549879a024edc6654985882a162a4b8c21b048e26524b4c4970da9259e154941492c30674a1b495d801660a209cc0d1027125662898bb0916f2f9c2d98bf68e431c841d948378a420d0c076823f116e059c0ee8836922b033c19a9244906f1bdc290834330c608fca0f8836916f1bdc0d8852130c603b411f88b68a27245428943d78fba0f5a48ac3ab122a0f5245bc343276a20de45b8836922b1f7448a4951a82e35aa48ac5ed1a02242c66c48b782ce058cb2b96870e6d20de94e832e8ddb04b484346e783fe2d82289c5131761146e11f93248a27332c289851b0dce20dc66c86190ebe30ac992823f158e1bb4c04980b0e1e240419b8af719ea31b427b83a123c11bb63768d00906f33646159325121208fc4708ac711265d541e78ca28dcf20dc3738cbc906f33643ee8d010e1a4f82408d29b24f91f4665e937319fd0dbe37b836e8f77317c61b937318b90dbe1a1986301da0eec1b7470d87ce32f228dc51319da1eec0da8cd90fa207e410d85ed0c321d7c4a1870d0ef260241fb980b16de1bfc4c395010e1e1c4c48488d511ae4fbc411931519fe33d44ee8995042a133412580c70a36338a3e8ccd90fba500c68047bb99b234f465e470d9a024cec67f46eda7a233fa373c86f19fd16be28c97e28a272ec46658b3b0b5e2cec289861919da1b9c99293cf049e05240a586f30fba4c8c46a88d711b24cac4118d0103021dacac393ed0d3e5b4c3e546e78c32092459d81970b3617b467686f30dce4c8c46b88d911c2208c44981812b0e083c10986ed20121044154802b03fa04b440846e7aba2311a328c1812069193646b95188b5f5df467f453181ca504a289c513176113661f3859b0816136498f45139676572c65e450f819e083a26cc5b5198d0e461c883932455123691586990ef911a6b0e94d2889b16ac12081b103d910962fe846a882b019c2bc85e309b651621e5d52d084908e645b8837161103e627c9650803f044407c8515082e08e400f8e1d07961c7c71b43cb82ca00fc0b1422f882e0d14af9816481f308e400f823f045e03e40a9871f0795101e1828f1287970d0c1ed8111279e14541a28239082e144c24695f909ca490448d83bb0772172c2b98585089a1b9c3df83dd07460cc4b058731032e565c2c88d7328c6143c1e58c77080e2c9440e8c82880f101c48a88910ea64d6420a8c8e8797565c23484090ca20f2c20a88d911d2205c3538d4c879735641e58d6688d3565c4489359082a11a440e83771a4511a65898b2d16da39145b44415ac8a1872180d05b203903e607c82390a261f9207cc22f022214541e780f905e654d438484e481f308bc1e7823f0472007c08884170a2a10540a680f9004e012428a83cf01f204449e78301074e554207cd5dd092203e2180c3cf02224f3c1d184692d860c041d187c116b111a608893cf07460f3c28a848d2bf24b3c2344415845e0f3c08893cf047e08e400f84170a2a058464995f32d720e8c3dd84152bf211a63df8590882b0e8c20a83018e2e14c2117c239003e044420b851507a20f541a186f5045e57fcafc80e9247a0584021832e845f0f441ea84d9068608fc11c801f0222105c28a85130c2e0f7411783010dfe1c341ff846912aa0c9c0b080432be6140c3df87c3004e0ea4775808912ce16bc9a487670c9a336c6628b351752334c66a84f928611e4e813919706ce460a328ccf31ad60f2e3a983ca8c9b102c444932b0fa233cc6748c73176e340471e8b408a1f47547db87e923c511a61ff923d07a20f5437a8343082e0cbc0a680e92e8e064c227806d07060e2c23443018dea0d0c11c801f0222105c28a95fb2482246c39b80e9089a058404980432f8e1ae211cc1110a2a1c3cafc83f901f71f741ea401f84b2097c088801f047e4fc411c8301279e03ec1a1834507b60e8c234c7bf205903ee1808111279e097412c85150a260584037846907b626fc43186f30c9a03ec9f8825904be0e9c816446984ba09641e7832f0dee11a44ff8a31131a572c4b0446988d2) (q (ReplayFast.packedGroup 6 0x12ce1d892b10cf217ec2d18ac528fe54e222dc3a72562548c02a87e10bf6168cbad8d7700160a4caa896d511ee1f4c5258b26888b102c2fc888911164cac411931528fa1ecc67985c3281e1f4c54443d394ce341a1b7c5850eea52aa064d2bd0f6d01561ea84b3048e0154213844480ab12cc12385a3117617eca8383d300aa03241b78763043b17ec2d186110a5e58344d68943043a08240dc84e886df255c45782470b4622ec2fd950707a61474308852f072204743b1960d135a250c10e820903720dba064c5fb0b46541c45d86110a5e0ec495887cd08b6089c21895232f1e1dd43a0839104163dc4959934907363b841d48067068a553c07683da80ab12cc02a87e1019205e428f8f63186e318a064c3a700aa1f84ad384b325621d2406488e9080a20c46968b49186e1942259c5a3117617eca8383d3048612f496a84b3097a4b540bc9363040e015428e87e12c1e17843f344bd8486168c45d85fb2a0e0f4c25e83f510f24f3a25ec207048601542d188bb0bf6541c1e9851d0fc2583c25e81790bc21f9c75689ac8fcf154447183cd07b60c5cb4845e187ba147ead3840b1b0e2dd41bb8d2c897b583c02a87e12b4e081c2d185fb2a0e22ec30883b12562116ca3584310e92548cbc797ab041651fc0138ee100ce08f41ee98170193487c3c2859d16c501562d188bb0bf6541c1e98055084e032422282468193168c45d85fb2a0e0f4c02a92d504860324259c3f50f6e4f3a064c5a3117617eca8383d300aa032496a43d383121784103851f048d01561e984bd00aa03260bc82070486583c2d1851d0bf6184429780c907ba3ab44d681932f1e154447195f5079a130c37b8a32819317e4205888b10464c549f693be80ab12f4103824307a6583c2fc85a30a3a127c2fd950711761f84308852f07624ac422d946b08621d24a91978f2f56238c105825b096651fc0138ee100aa1c44033823d07ba102c444888b111a4cac4119315141e23a4a3e87b10f661e0c2e187910d3e195c10a873707b60eec17c831b21961b7c47c80330fa605f4540897301921f9a25ec3d30fc212f43a78aaa897b30dc4f8859d168212f46184aab88162224445888d02364cac50788e928fa297ca958ec687a717ec2d1950711760f4c121820707ea4f3c0c48879844e1ede4578ead0f6e045a113c5fb0c220ec495882270862548cbc7820a87a717ec2d195071176091c1e9851f0bc206221e9c2470b4614742fd95071176184429783d3115e1d8cb0689ad1286087400b820903720474274839106df0f6c1df83bb01da0d0c37b836f0bc605841978493058a3d42274cec90ef613a23b1c551088b618c1ed43d38bf2168c28e85fb2a0e22ec308852f07624ac43e6845b0862548cbc788e30eea1d04105822725663dc41ee83911dc20e6c9a480670752102c1a2888b02c2208c06380ed05ce07dc10a420b8416125407542278bf6168c308852f25621f3422d87750e824acc43c41ad844e30bc222876f243a48a40d68d8307a635d2222cc390ec6347a113caab15a22bbc5798ae91ec6381c3b781ad088a16741138c94955b0fa469f840b264e05e44468561256223a43754aa395464ba47b78ad295472ab49b98aa29f1b3e34b884c3f9a82584c61f4fbfa6860f8429e4a81951257ac5404fbb840e1e9c9e784dd301120c64189229185d28ee58c87d38e9e1f4c0c085c3141e28ec4878a5e9f1b4cacac54f8b840e5e827c3c2452fc13dc629792d508b6114cbd24e399c72222a7b7c5f903f20fa497e878d0e924ac40bc92da9ed3063c9364f67882a3b82212c425089e2af228fc51f0bf614bc24884252fd208242989409157938e62fc8823262a38e49794f51a4660e6a7a7c6f31e9714647a2cf212fd51fc6a3587f09e73148494c47098e120bac4b4479d8c261dec3ce4f2986a63bf21c7c38f06fa5f32790c49525aa109c28c818f2d013c562218f14992b122c64a4f158dfe13523f8c1b1047e4cdc3f84eff928615142c54541b0121c5c389870f279e081c3d387790c2a14bc4a1950104d60b5433f8431085a10dc26e854104b53bf60da87258e4a0e6277cc1b1047e486a77bc18114ad3ba621384c29d93499c0fa86529d8f06045914ec5a3a243ec1b291aa9d8742d482c836521313b06842909506ca414a2b1c5630a253abe563908b0a2536269748cc299f313acb694ce78daa53c42e593df26c925062908940992b13b4a4849e398c20604691855e8ee3064422d464d957a009c1748a388443542c11088230ac219322d8cd4716ea362464a81ff0bee16c2306c74913c504166608b3f0ee2183467c810519cd3ab6b2686f89d2703444f14e8d90464c5497a940e9cc7098c7b44e57817233c2685c06f2c51295e1ef8d0b14ad3956aa393d7211602e446b81790b86106c98a95890f6502e606895472116235c2e088a7017139463a493669c9f4cccaa34e4da4ce523246dc4ef11b6570a5dec5cf03ee2ef2085c10b003d39160c08cc70abf342c2af4e3d830244a267ac3e31995157e990840b0ad6157c9f548db91b6187a671c18f2e71158e67a856319c514f6445840a84b7004c30b825b28fe48aa09ac53d026938e60bc820e934f17f44d349ff81320d144b195a90d6e27fa71bd329003d387630286a49b833b0cc024d3d87760f041cc4d3b81326012691c3e91859) (ReplayFast.packedGroup 6 0x7dc2e085c3018e033c1a493ef0ff220ac4878925277e29b43f185a88ca30fd41d345a984c2065c2fe849f023e18443af902d201a37ac1ea83a9074e091c14a8943037a0fd49e780fd0ec6004c3819821007a194482385a9085213a4a5f896c8ec712444d347038fc23632328c7e11b0118369c58889111a21cc47483df14ae4e440bc94ad14bd17863ee8c30834f0d2c0d3437787ce0ddc9f145b1ab7654ca02ac7e300a903be7af80ee80ab01541ea45a3847e2532113d269044d154614c92888a7b039479c443d994a0c2c21e451f827a545a211c65b08451436183893a89971e9c50342a7805e0a9a25ec4a9141112ce09d8944888b19744e043e18b4e1dc21e9c50d13610ec638587070e1e004c329436fac424e6a065c02b0195089ebae82f2843f160c55d40b194aa341202dc0b100b506b61ef8a4281872a1c4ca8a7480ab0154939852901862b2c02a81ad264a030c10f41ad835a030c02a92730a522b2a10fc995154106b602a9273018606b429487e1154506b6061805524e6168c0d6943325b222cc1ee80fd020614a429185112b2617e43a7930719e62bac57a859d192a1e7c9c941ad8186015446792730a4614a4308852f0bf63e2c3e98a8082fb55cc86981271d41030e06183d4820b4edc66740c3818601542d1810324e61cd42888523020a05f408f8c2f023206b47038fdd1fc20e84393417d80aa1f842d18103018605f455681c389662dd20bec0c300aa1f8493985110b46040c2758c631642316462d876b0b420344c01860d0f09041602a92730e6a1ca439787e10e3a144429185a30206030c2fd93252b4e04140d892d927aa0f746bb81790816222c4118d8729f6083a082c3a72152429c84390ab066a1af4341890311f22394082870281870f5402a92730b46030c3c6931f0206148c0be8995038657ac61241c3a5b250ac1ee972b197105f64ca927309d617ec0e193251632309c0be8c2483871e3498f85fb166232e465b817d8b42253c039882711422064a6540c98fa62cc2061c0c300aa26542d181030fc2032467992d9129e0f7429e40c380aa030c9928995147503263f08c308187015408f85a302061f8467980c3168102863bd836e80ab032455680a100aa090461740a1819201541208f6f1f1a30840648f6f00aa09047c38aa101921e347b780550482611c2d1852f01421dac3c693210bf2184430c8c37135616f40da874f284e4b7c2ce891f124a24a4612932b11d2224c291944f29461e0c20886ff0d3e0cc419b873718161bdc75e83a12a42250a064c7e11a0e015412080c90fc233447df8c30819303242fc805504823e1c3f085fb0b4618442978acd02fa1d3c20584112eaa32a459d8c3113f20e840fc81c319e6253c06884cb281e20bc4878cfb1056297c2888929043e4efc095878b1f6a082e05a8b14838707e402a83a107ba1d3c0da85f90482611c3f085a30a3a1dc437b8f4513e216740e181792c76283c1a4882f121e4bbc9c941c38b461dc4c2385fb0a5e0ec49588227267e10c4a919605274505f644688e911164c54435882300aa03240da8373075617e412098470fc217ec2d186110a5e253c3a793bf19e6283c3d887830b861e3c3c8817902fa1b5c32b869f16c2085436f83b125621f1c96a80c711f210c4be795232f1e1d0439e898f103e082c77e8f7124560d3c1ee8ca7267e0db455c8ee7182d032602a87e10482330c9748c308187330c2fd85a31156209456680d1129e083c487817927765152050d755019e38e202ac7e100aa028406183e1019230fc9db84b281931f8405080550186090c0e193b715b235041e980c883871f8402a80a101860f842d18afd1a8e33cc22281810b6207fc2fb8749148e50b40e18d0b1b010f865ba93b716a1030e06187d30e9e2aac1f08f6f276e2c6a1f0cb5307c22c8a061c7d30486030c080845b8ed617e4b94410187c62cca061cb5319e62a24068874f0201028602a87e10142030c22d84b3185e16840fc94af07d21d24bb7934a8967318cb098cf28187028402a85fb0b46541c45d87e10a5e090c061874921a24ac4b0689ad02f222bc58a84b308b5070e3f08afd19e636340e18e928967341c0db8749040e18442af979507ba33047568acb19e2250c28881c301a213a47d4867d06ca3dca22dc0a1167d030e12180a10fc2030a222cafd19e60604c0194bf01a25902064c76b08164c8444585c31019030e59f85a11a0e54ccc018aca81431d3c3e987e101422aacbfb8b1881431d3c2fd80a1135a06dc2d1960d21a2015412180c3115e2c540bc82072a0e22ec3f086110a5e283c222888b121e20641ee8411297e116c291842d0192250c27440c9874e3ef48f0813115124dcc53d40a18fc2030c0bc8749141e14f41ee890f0aa25e3ca91824300aa17ec2d1950711761e0c34f80a1279e032422dc0c302f2283c4878819297e1f8459b8b410b3a209a050c1790e92283c48787830d3e222c20883310a7a0f7440c94bf0aa222bc10385fb0b4618441d38b4b0f0a167422d92bd093a03acaa9867b133e028429184808143255c12185fb0b464dc40508c930df20864169445b968a4dcc5b240c3840e090c02a85fb0b46541c45d87e10c220ec495887cd0e92548cbc786790f521d0439e80eb088a0f741e683db1316030c18783130966116c0de8f67279d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e443c7876d0f061e2c3d841fb834e030c0fd87dd2f96081c3d383f92b0650cc48488d911d216643678abf2ece1d3c56546cf8756242446c88e911ae4c542f6859904361b3c4e58cc113924efc9f093930e9e1e443c783f30eda1e0c3d888850f17195c93d477192020cdc63346cf9212238444988d911d216643b797670f0e10443a48af70d3e0cc42d386cf0eaa15649b3841b10de395a3aac1d9270d1b3e437872683f7069c0fd80c28c1b075c16d41fb83f61576b3083dd27c107ee48488e1112610442d483cf18ed069e2a080c3034e0f540fd854180aa10320fdc3db07ea146c9e780550fca60743bc98091462004c38b871303f60e84508863125720abc50295f1065d07ee02a87e530121c5c28d93cf303a004c10383f50f4e55dcc05932503625d5cb3d8353142254040f381e3035a2b246818cfd301e1d520d6c52f1aae549c26f41a780aa32fc061854103f608fc02a81ad0fba0ffc6a280b1034d06b602a8d03035a33322a0c1fb00aa32fc06185410ede0154a588ccd19fa169c301860c8a8301542a0855c8b830d041d245418ede52c402a8d03199a33f42a0938a8abb2b5c0d68af883f7030c02a81fb2f9634121ebc0551a0907ee06185c100aa32fc0d8840b07ba528407e92d908220cc402a86cf040e1dbc6828ac90f4e560c02a89eb033a081ca588cfd0fba340c2fc874f03f6243448793ef262a3a341eb89dd19de33940c4982119ed07ee3a78055296233f42d393930f0615742ce869f19ca027cb1483d705b233dc45681d92fde07ea367c4110be7603c56445c180aa32fc02a8d05159217043ee8d028b8301543b7888d11d24f4c67e8541911a23a444580550e9e24741eb859d19c910363ee8d0487af17e45078e8d02f207ee96a8cee8203148437987368187015408082490f6e030a080c10100aa07ec3e68b3c83f7040430b80c30a82015410381fb07ea4f3c07e8111167a166448488d511ae236459c93ef24ae23a4a1393e72a662cfc4ac87490f4214bc30185e3091254d4b2e83cd166e1694b0641fb8202292c2f986950f1504062a0877107b5030e06181fb020229e448488d7104617b42e041fb820201542a08b2d150a2c7c067833503f20fa49228bc30b6a07ea080c54107ae17b4484890b11c2224c2068b2b14fa04045e1440d87ae242447088930f3d0f5e02a824f0a822cb454280cf066a4b245a79325168e4c7c2da840c81870f5c02a824f0d9e2a243ee80c28d9f17cc48488d7104617b41eb85c18b822d840fc8b188b83150459443d78b8201541278541264a1ecc2f6890911ae208c1eb8a8914fa29dcc178a1b13221b3c389983c87af015412793250a820f5c59786e716a51ece127932507ae2dca2e0c5c10be6242446a811b136617cc2f6854116622ca45208b188b8317cc48488e11126170402a824f0a822d0453c8b29131a134c50f870f066a033c4c18f528a831ecc3dd85410f9b17b44858b328f771ecc2a08055276e2d3a3dbc09116311ece2f985990a82509c1e78b3e8f3f015412793250f17292c20545418a821dc402a8785843661222a0c5410ee31f745a04763868603b497645418a8217cc59f95b3166517ce02a8b3c8b83102c4c48b308b5301543f245418b5217042f980550fca1e9c1fb94f70e2e1c4cc0587790c2a25ec1a18249040e06f49e79577021a04240a192250c620dbc265839f0626096c4ac875f032e4d04a35867f0c9a10d44c3970f2b3a062c4f68b6a84b74f3c08487a707ee081cabb81bd303a1de430a897b068614bc2a0825b1f76150c2a595a92455096e29798632c2e1514219825a8e072224445888d27de4c5447489dd09aa15742b393928c631e9c1fb82072aee1de4a2082db06a609aca8045a980aa093c2d485f3a64a2c622e0c0550b532cc459e886f167d09162f985f719d907eebcd8888830717cc0c141c384822fca0c1c183260215aca6b40558fc601540e1927703f6362c67f41fb8fc201540e192771a01070e0e185a900aa1daca588ac712b214a43f18c2b0b56091431585cf26f233b43d783dd2e5633fa0e1c7e30b52070c2e081fb07a9170602a85c10be64f9c9e288bd0b8624949df87028b831f8462f41fb8b5601540d88241148a50aca1483dd03f64f9cc0a88c283f72b1c6c9921b0e9e05e44dd840a83871f8c02a895927ce22f449288c31056164c2f9818b0ea655ec43881970b521d7c81f83a9074e0f541ed829506e60eac17c93ed201a07ec9df849f0b82090c3f081c28b831f8457e41fba78a56740fd81fd006a036c403883d10ca59ac318834e8b531f8c2d480550b821daca588ced01a21dc43b183d48ee31daca5889590f924c2462e87bb284e24442ce89271252314c4148893041e10440bc83372ffe304a3b1c0550ed652c44ac942b0fa117062d485c10fc60f543b185f327ce4f14ace88bd0b8603444928cf3277e291462c476380aa30ac02a8a451a0117062d4805512b2567406887e119e516a602a85fd0b521daca5889590a3a16ac31587e304824c2462e878d1222247c4928929265623a444987cb0f065d5420886ff0d3e307419889a08b5301542d485c10be64f9c9e288bd0b8624949df87e30b561c0c12081028e071f8463145c18b56040c3f0824118bd16a602a89590b2617cc0c5875327ce21c49e2959d2af622e44619257117a) (ReplayFast.packedGroup 6 0x49dc0668105018601543ee81a91a0206ae1d085a71b824ef20d4c1a70fba006c08d93e107d231cc19983cf1951069e08d801b2ace05e493b81f9019a030c2d49809303a1bfc0d383a12ffe06a469d85a70ac506a6066801b020a030c02a824b277a3aba0d3c01b27c20f7406680c3036a16a43bc8b6f30121c5c385805530161e6c48488d7104617b408d81f9042a031cab3817911c2224c208833111b223a408281a7035202440f381e302c203f4bab961b06a6297c1d881ad15ed06a612589950e59069e0da839d2d761b1c0f581610495046e08d87dd0236006c48488e11126104419888d724ae4f9c46c88e9104623549958599020a030c6188c2b0ed654cc2d386030f0e1d249b2869f079e05e460c820f27da5d5406a87cb1542309c37f8100823704141d580cd06e6006c48488e11126236447488d7262a23549f7859927c2104408d87c930121bfcc0e8c2f07e630a44ee93cd27261d3c44288830c1613343c8876d0f621e0c47988eb2589046e00d8599020a046ca138c2e8237041461840cd819a006c0828d7f27c1033600d80cd2806069c00d890911ae208c2f680cd03f20854063811b11c2224c46c88e90b320414061805527c210446c483dd1ec60cc44ca939304961d9c2b580992a26521c38e8ed0819b006c48488e1112604142058c370199046e08d801b121223844498599020a4f8c9f083e9181a0ccca138c1b079e30e208dc11b034f03343ee8d888237033400d890911aa046c91493e111ae208c2f681f9042a031cab3817912020cc41d288d911d216640618d890ee23d8c55f8c67126a1d3c65e87690b4e32dc04d81f1033e1624a43952b01fa0f74c118160819b04142f08105003630bc4378c1e8037069c00d80c3019a0fa40fc876b00aa4c8420596d11b0e266c2da87970f2a22244458561035206ac0bc87490f9e5d4c41189050d06085432c8033015a155c93b8a5914b62342066c3e91b1607e402a8a6514d249dc9938d3f1336363c2b081790e92169c06693671b09006e2a0801a871f0e84a7797fe80c30f045ac401b80c2006c1eb41d58136577a00dc10500aa10240d3840d08d2041406180550036340c02a81d52f922ae20eac5f9066207e43bc81b50c2a01541fb9809303a2dbc385871724ee1d3c67e852f0b4e3bf41a483532c7654040bc8d3b2f9a0e3c63781d511ee1ce433d855888d3015468181f90ef21e6c30a80c300aa17e493b8ab90e9e104467e83dd2f92222c29785a729ee602cc0e8823141e1bfc3859811042a05e438180c72f9a03f44f781d502c11036125899515f110260d380552faa4ba455c8d28834f01540828c2c826b1a7c911406180aa10340828055023e092c0308c2c820b030c0d381350812242446c88e90b3254cc3a4876b0f0e238444988d71046235499585ed12164f84a58942708221d2c1ee8cf5020a140c56089cf13a6169c3019755177a4d9464c945702f207640eb86f5041e4fb409687cb109e3c4a204c40907ea146c9e7855d07425fcc99282071212236447485992a661d243b587870d3e238444986172962509c2088331033a18345638acb0a5e169c7b486030f424d942f184690eaa02fc463460d921223844498411066216643b594b10812146c2ae83a111b223a4a998749264a1e1c34f8055066a35ec1e78ca30b4e180c6d2860d26c91576484859911c2224ca1384110aba2abc56583cf1225157639383cf11491026204890911c2224c2f6890b27c632ca204c90911c2224c2ae840927c6104419a8abe881316649f083e7192e509c1e78cc0826b069c3b580c3036201543dd82f90fce04d411f93370a36105c52a8ccd2e2224dc449805513d652c42048cfd2bfa0e8494b41358fce06c430b80550f3e4b2466693cf01fa01543cf8ac92592333406782f90ed652c42088cfd1116223c2d38823262a204c09a87d107421e843018da5068e31bca8a8e628fcf01543f38cbf26d633323f3c20700aa1dac0d887f9047e4cdc20b965b13d652c43f347f980aa331c3cf840911124caca4a85c30b6a245456444178026044420b47bb8f76069a3f3ccfd252e1f3690c87b28f7701549db8ccd0f761f323e8c0551a061d3c48847cd80aa35ea3ddc3cf0b791ede17c83d0826b033c09a820e8f67581cb72479f866a2b223c5c0cf15d903de07b86012a291b3e3ee83da83f7507c0c78f26834f07ec07d81a68a0727440ce890911ae495c9f093e707ba168c66541a783f6069c06185030186242446b9257159a4f841ee819d13f2168cadf45038a06047c48488e11126236445188d7262a495c41185ed0b324f9c2088b3b19a231dc68081ff27824d444c885a72116341c0bc80c7025a04c467986f50c065ffc2aa898f19d2106c96b8cfa8a0729449f041fb834e030c0fd86cf040e0fd43d3957730121de428d9325279e2424470889311ae495c0d887dd303a1c5c38e83db0026140c508839f0f16079c0f183532a0206b49f38ac68a07607400998090e261c5c3858a310a364f3c032967b140a57c41d0832f0a0618c23c5c3f5303a004c10387a72aee602438e87170ef24c949e781b114220e7c1d081e703c60d4ca8081ad08220cdc9f38c6c8d9f146c48488e111261b3c63b84108d9f0f3c1b983ab1212236447488d7262a17b42cc821b27c227ec4fb8d0707e64efc9c9874f110a)) (q (ReplayFast.packedGroup 6 0x1b4601a8f2286230c44aa046cf8c5e58f220fc0af083e037a316c6bf2ac65bb2239c12b1b460cf43f7862c80030a5c18486632d7a23e447e8809107a5a2c0008938854f00bcb5682a688c311cc94f427f854a1974344846111de23c4404883b04fe000490646318712162a307c637051d183601b8131094a54c4070460b806e0c2c25484bd252203822fcc0e1252a5af206cc657095203622fbca8d160201cc5cb45e18b2a4a9a2dec09d2b521adcaf745b19ab2359c20e8d4e8b532eb45d784ed1755158e01f978a87db0fb4b8c8bd307ce2ee21f6cbc717c20fb45dd456197522e9c1ef8ba48abf2ea42aecba707c62eda2a0c87b1625142653f8b5500ea2c9207fca8f01fe2eba281cb83170210745c3446997ea10745f6445ba5a2178a22cc5091751111e1e486d0883f4a84b4a440f86164002206c03b218d10263e28af105f62dc21f9c30718a9098e6d58b688343098c1b840d581aa06821cccf7506ca3eb2199cf4d1eca277c1b283c11ea90aa60b8963081ab103c05840cf8012033c06a8adc83530f847a540b18162060c0d087e3035102c605881a084170d0c0768c6a81631f8c05841a78a5e082a0d2c00919ad02c60588009034e060c00d8cdd00120ccc0d28d691222247c493882903f200243f994e71a6506960048f87034a2b541f7845a834b17ec0fc800905521d3caf589111a5e249c291882924e6503c69881f900121dac3a781a52bd64c140ec92d51a5d0cce0048333073235a4488892711824f9cc1a8ac6873300247c38ac2866707e40048333073235a448889271052503c3f98cec873307e4af583990a4649cc29785ab0c2217ec22d81a507ba07643e392b10e7a3ca21ccc0091a921d3c9e1940e866700240fc83331ad2244449388290fe63362199c51d0012326c37b811f0f6a0f8419993632f9e3d12199c00908b2509a0d2c5f908b61d3c1ee8911034a249c0bc93388553539cac541a78306002466e81f9001248d465a40b1834e02c212dc25b156201dc56d425b80e601c463e41fd801609a45b641f7801233620d6c00919b902c605881a900121f4c6b841a98012529466e40b18162069e3f181a0834b169c0da87c726ca1dd43a0839881931daca5840b1816206841ea801b28560322058c0b10343002466d40b1816200240d081a5186a30f49b58c4c834b0ffc00487af03ee337c65a860f198906860048b4d16864dac5ae41838012337a058c0b1003600247c38cdd2e1e3362058c01b016203260048c22816300240e1942907ba02c45678d111a32346c2fb874f0f1a060ca4a40b1a8520f740e180c90012335466e8cdf0bee1d3c05841839d1a24ba064c00915c62b942fc874f263102c6746892f29e501560688c7e80372cd4004c1830fba006c05880c912122384449841100aa070410d82490122501c0048c768193032402a801b038202c410d8249034607e4004809125ce0fa46588afb019e2b9a0c1c0550162006c0e08784820b1dec47f40b18162032600486ce816302c400483d0816302c4064805500360704124890911c2224c46b88230bda00240c084110c7e083c198806f025a031c60c80d515424bb461340c9840e185c48488e11126235c435882311b217b4004801b0382553469593e1030210440cf895907ba18fcac3820f066208f4037869f019216a43d087bd2a6a0f341a4836b04c25b6416a837d05b50326198801b0302081c30b800903820e9c06487a10f7a54d41e6834906d609844e296d8816302c43ee81a88163006c02a89e3003607040c181ad01624f3c02a801b03824c94127810d03521e841fa82072aee042420b80090c2e1ef4a9a83cd06a2009c1a48603029204f40a581bd0b4204142de8d05030216c43a4961f0f82111a082c6030a5e006c20881a5111a23a4ba8869f0f821cdc0d084331991002600487dd034d00260fe805500360704082824904b6024408f81a705f214941e780091881096e0fe890911c2224c46b88230bda04140d3801b2ba2060429284110c7e083c09683cf154907f602a810503fa006c2d08181083e157c63041fdafb2348c63041a5803616842b5940c8343185c50c418392b21d4c0c14105834e04143ee81bd05f20f3c12d833307e6047c004c01b12122364474876b2ea24edc470889311ae208c2f68411139e274caa681810342069431f820f04260aa401581fd00110fce00d81c100aa093c00d890911ae208c2f697df07ba38f411b433380361494668425b834e0f3c3ee80b180aa02c468294c50035069e12d81a9034e006cae88c2e834f06a412d8333199e16a4082879b10be1c3c00987170352242446b92570036070402a81a707af16e44ac425b83525df400d41a787ee60245188779037a4f3c9929225049e043408481430c62096c1b7839e820b04140d383338a4a006a0d3c10500aa32fc77b801a820b04143ee8105035a069c1e78cb2835b006c02a8e451a0904160d481a7020906a600d80550fa6340a082ccc10fa6006a064c01b038204140d380c91981069e48488d9103626e400d410580aa006c3e981811b2a5e54694400980120cf2061c08b03d5006e08280c300362424470889327c260b41f480fb19a1046ead68160820b030c082801b1212235c98a88d526563084b8893c10bc230ba066c26b07b5030e0d3811b0036559c0bc93e107d2) (q (ReplayFast.packedGroup 6 0xa7438142fb868a16f213fc2fb04fd106617e841e87c310641f047ab92f221ca083c129020d1b8614c86e08e13195cb4945638f561c220eac5ad03a909e61988278827704ec2b147a3abc21e8a108c2110325139631c8ce6871f0e3c4ff4087810e5192002c29b000902ee05d84e487c30f84790487387c23d3a0d7c535035d21c61508e4883eb1eac0fa47e3847e56e23e3c5e911b510562bf84148dc712a437147c58542271a310c2990c4109e613c89208b3f167c46c47a989f22b6a3c6c6f701da14843e2476f9a2e00245e0474d971a0024626470d80ba1f9204ac34301d20252313c7110e6d189639188c4812b149c04a4611989200245c445fb8b362c0a2d5d029233e14e48d3458f8b1e5aba12fc25f04ba132c509458d84ba5524928453f8bd626fa291c19d26dd147602e879e8a231de40d886150b5a5ffc5318b69051e176434b885e884b279c4ca43e789fe13f46a443dba972059a1dfc21b267901d63b794b080e301c42fb807516150ed60678c9a872f4f3c5104071838201c42fb424780123352058d3a9016109061008bc6843b2fec0048d62834f312c0048b8a8207256460040ef986614fa058c79907690176058805d001260e202ec0b101de21cc077805d0a3a02c4121983330b20e5c386944b0e9a1634081405d80ba03be44180b080bb091c3f183db034e090428e80ef279e4c94312862700ba02c49b8978b0682087441742478162002445040ef80ba02c44b887e1034e091c442887101de49ca120c78d0ed602c4120932081df148c0774241816200240e1c3e71749017605880090fc62ed428e87e3016200240d3805d28560f6c0e197e70482611c55c8977084a16aa120cab91139070ea15800910c9017628e80b1034e18443d482410386081ca1488b307ba0efc02e874d0a5e17ec93985e30a2251623d4c78d0ed630dc99045abae562e0a28ec7e307a910962fd85ab26e214bc308851d02061bdc0eb8f450f8e4ac432187a90e7a329c0e8842508a522960048ba6913b311c0048b86911f2a9c0048a8a90f32b6c0048a948ddb14c4261462b81222c72311c1f918791706832909f06d241522ddd0891eb204b476645a19d963d5c0908fe08ad71e642dd455d9d961bb47ab453f8a7e5a7c68d453f92b614fa104c209079914feb2f8c348a5360249e786ff29050f961f28ab8889b00242ae4377801233cc9db8bca86af0d5c1e641a78c321f842e080090ad61f843f186110b420ddc2d581030f5e26542948b8d19e606c422683d507b6489c0bc88b32856081c3a783bb077e56f4a428c030a5e3e1c93985fb0bc6069c29185110e5202fc24e832f0c922272294c7e30fc215ac2d083770f5e16ac08186110a7e148c29485110e52188c31581b1089a53a41ea83db244e22cca15820707760efc52783a5034e10541978ee104d65eac506462b932a00245c18b810bea1674b86453f8b5649cc31585cf0a7e515c1ee874c8a7f26540048b872fce14fc1f3817916f606d40f643778fc221e43f187e10b421ebc1bb888e91430e5c5d8488f932a00245bc4871932a1474939888506ef21c41bb882e910b00241cb8b868e9b5f9cb958cec8be342fc84a81331da916863f087e30b420904442453f8b261d342f8853e910b00245db88730f5d21c60048629a76e2e9a2d0c883105e1f842b5887100122edc10ec7e307aa081c2d082430c4a189c31480090c221dac3c683972ee20f7444281bd279e2ec429788bb2a0e1d3c4b78ee5121e1bfc98a92df0f6217d436b8bad0e6e087447189a5130922163c6931f1061220e3f187ae90e31f843f18009105e21c44398bb690f300245db487380121e34432977090e30024604931d171520ee09581311d3d20ae0978f328b8303545d4456b8ad602c63f087e30c3202c41ed4407880e3a9a2b5c7e3105615aa1bbc009264a0dda2b5c7e30fc20cc42e0800908222234474881b07b60d0441d8ba1153e3024aac93fd02f215ac52f93d30e924ac4601483b88222234474876b12de1ebe0048bb48b831cd43f087e3107620bc2d581b1048218ac0f985cf0f5e0f541ed83f50b8121961f48b7890770cc441d4407880e3bc2424c95917b520ee0048bb700122de4004893317690dde4188377176d20c60048ba4905f002458140b185f202c45d4482b86860f6a414c03b1da517e625385f88ff700245c7410780ae041a318c80f0ff50e1e1c3863089db13b427c84ef1a95108e0188422854f33544658cda815b02b41534827831620960c38b02903f05cc1ac4819836e4ca2409c00f06b113b66a784ed1ac11f9e2be81f08dcb1cf4bb2466580161992179c2f905e51b8618187e68c5f1b8431786e4901b0534ae2475b8eb60164b624315816e0c54aa547f9863a552a3f7cac300122a3a3f3c8fb10721d6a078c2f901e11f46b6787fc8e9701643a547cf84e24a1c31c95848f8b173ca8247bb836208f23daccdb0f3f00245d947978ed24b023cac67d00a209d41a082768c1f002c307406580ca278206cc0ad024203620e8c1e503a2162a053c015001a029a3c2d29f13aa4a723b8ca6117511da630b92e28eab51fc11e472d85a61a5cbc240e1a5660e6a06ec0dd0006038208ac0bd022a1cb4424474b805601f231acbd717aa2f6431a8bda8e5b018c08a4727a5365aa2381d2bf26fd1b4636895ab2cd5) (ReplayFast.packedGroup 6 0x32d21c7c5ed00120f9c30f88d911d2235c00d85a70a5e081c0d88617144e28946a4870101a20e143d087490eb21d5c3de84970b32194cbb3879d1a1d0bee29787c909225c2c380422f845e16e40048cd919aa08d60c59480845f042c09c809503ee1e8408f82070c0a1244235857920ce1bcc28383cf131e4f9427140958216081c09c811f001202540fb87a10c2e08bc3de8489003617b430f88d911d223549f788d7046a0bec6698cd50b2e59741da80fd0e924f3cbb38cb485f708bc09c811f0216002404a81f7003617b430f88d911d2235c6a58d550b2e1bac1da4235821604e408f8009012a07dc117801b0bda187c46b88230ed60bec0bc850f079e326a117c00919b204e408f8009045d07de3e487008273042c3e48009071e04e438081f70ed617b4004801b18ca2b6c2cb8207128e062456e84f90c36235c11a83b580120e141e783b4871f00244eb810b0026006c004821303ed0e162d385572df605e420d94b685f7169c9b382358e92490a0fbc01b021608d463281f6846b2b1c64f930a83ef006c0fb85ad0a3623341d2838f0c2e006c0d888cd0a36026c103965b283e16b41d28487047e123c17d41f7801207dc563822f812a105a0fbc01b001222fcb30851b01fa0f740fb87030b6601d4687421783f62b92109cac303f7081c0d8823f266e146c94b965b0f99068669c8c6515c9057e2f68e5482170024662802383fe17b40048023021606840af89471212422c46b88171451057e0d0810b0c2e006c01180f702be07ec48488d911d2235c411859903fe17b43ee908b19e64d440bc86eb0aad07ee0ff800921161e0207bc5ad0f561464300842726c60f8426088e330b603da0e3d38313d106162888a108217006c0c281c70342169c08587dd1212236447488d7104616640ff85ed0012422c10981792b6634646ad8e512ecd042e00d81a1001217b448488d71046236447481850b325d3cad99351021605e49ce8556838f06140118009159e4dac9ed8ae50fba2b8a0c2c00902be17b448488d710461b9c64d88d9114623a400d81a10b4e07fc2dc84ff2b664d44845821502f2031c0d686030dea155c2aa874908364e040c2898f2eb6601463f418582f231a466b818530090686011855282bf00240118ac28217002468c951b1ae102569b09384804707fc00d81b10bda002411f859900460254a0f84e902f20324516810b14525dec46b8823042e53f40e3410ba83e03240bc809b047e585c28b93630ec626d434f874919361e0cabe81a08193507c0c7809b119a3b5c0d8823f2c0e169c99b81fa812b00244eb801b047e042c00980230b4e16640d8933703fe17b494b85a3012a0fec1d28ef901320d140bc818f0f660434117815d09d6031c30d94dd11ad025600d8023047e042c00985a3012a0eac2f6800907fe004c2d183dd047e06c499b92970b4e14bc2cc86170c325c941bd83850fe2162c0ee84430f66596c2e78cd509da186c46a88d92656525c6a98c890d4e119a04ac01b047e042c01185a70a5e0eac0d886170bda002404a80190c8e289451684532caa162c46c876711d225d44da80990ec60f4204ac521003608fc0858013004606c499b92970b4602541fd83a501320d143d9810d02c9025600d8023047e042c00985a307ba14840d89337252e169c2cc81ff075617b400483ff06f61fc40bc81dd0f6604340af80c7042e2084411932b11ae525c30d8d5309e63592011c01b047e06c42b48ed70a4e16b4a0f88cd09d205e40118235071e0e94064879b07f61de4a1b89ef012a4fd2064c00919b20024064875328da57643c440c9801203246ae4569846a07dc00d823f0216002466a85990bda186400484ed0ad108d600d83ab106e0f420fdc5a303f614544b183830469205e41189f325a91c0e00480751a2516e60048cd28ad3496430d455383fe154c0c58eae8aa717b4109930f1d5d121e15d84872c06120c02795e08a2b009c79389928a1b08fc96e44e98222557220bc18b28d908460058017042108d630b96c1046a5ea20cfc3c90bc5006e004801b2646067c2cd8416833f18640cf824f264a14521ebc26b0ca50b9635f927505c9083e29789d8833f083c3cd85ed00120f5c1d3801b03024c8c292954d2b8e18fc46c819f1a1201bc9c4820707f2561cac194a10d3e052446482d918e90f5e107879b0c2e06f41fd877910be2dbc2749325279e052c088813d244a006c1eb87dd002603f437f800911061c4c3e3850d2efa356a286c52f0ef2130cb0b843109be3bfca8043d780364c8c46b925707ad13a6107800900361494bbe87dd1a6d083e10780090036166c991841791b2206c439420f837a185c2f6800900364c8c46a88d727de495c28a8207279e0fd4992841701fa04440a481810e061e841078d652a9a16e4bb485691ad61d24a3887bd1aba12249b1965d1aa5083e3d0932311b223a446b886b104623549f7820f26ee25643de84892cba180c4af852f0f4255dc0c085ed0012334cbb485530b4a1d24b0684e8841f1e840c08009102e357c3de83cf193654d41e6820f0f820d24286836a91070024bbe8d628e070024bbe8cdc8a2b006c0048702821714544418587036e042a441c111266e38da439d55f19691c0e2928cc4886f10dc33f45bd8286093a09cc417129104de06884fd0b3204e44b38136883f)))) (q (q (ReplayFast.packedGroup 6 0x4e823c0c19d24cd1dee0ce92508ca70674329476981aa2eca376c19d0dd9064e3d397d680c7064c0cb804f2df5009e0ce85830afa018c55e8ee3004d1d6e16984908eb31be49e7928c8eaf06742c58769045a4952377d0050dde415a392c2490e03401482b8369215908d602e80090e023214641823518f91c0602e80090e023212381c1312ccd1c0600485132e0a304237ace211d0a0d9473446eb80ba5fea373cfbd06ca3e9a362ce61287e378222dc71b08b51abe8b5836522b50a664f88cd2805f00bc14c875a8d3b40ec8d9836723d519368c38fad05fa457a323c363213919161b4903a8c3f385471982ff1c3118667148e2b0bc510ee70b843b1b750c1e183830d234e0d948c343998c320e641b283091f3118667e983091f490fce50b8df307e63ef41b28f6c8bc3446c1858f788b73454c7c745b5a25a467c45a91a28b3f00ec85e459d8dea11422cac59b20dd15ae26583d48ad3485c9ba85e0889f275c004897e879f0f3c228425da4be1392108c19d04ba5522087c44f021e5cda00cc019010a07ac0ce80150421155612589de8aa712a46764551881258dc1b390e08a83179c2ca88dd0c3914b687190f106ce4042294c40101de422228bcd331a5e107469843e989261b1425f43df984233441f48cc4876716641ef938b06962224448887d26b20ecc30e45118b32216a287c5e90c7d141e2cc8eec89d31dac9d744e38ed65dac49888e92e590fbe1f7856b292d11465d1800919350ece2db85b50765112638787e4870f52e4215407380e6538c27f859e83ab222444893ef26b25a0a0e3cd5900122fc20bec7790c2a06d42d3852f0e4905de0358386820b0974ac0409582fa025408281c707420f3c22486470c8a190c3208176838f0254224817d0c8e19143218641038e32b40bb8285013e1abc16b41778d6205da0e3c3cf020905de0ea8346820b025422486430c8a190432386b103aa14bc2d381b5289e185430b84031cba5ac204ac10509c605f41a3805d02ee041427185a70a5e06d43ce8643079e5ebc1af85570046514c04a824b06f63ab20bbc10509c605f42d3852f036a1e743bd86470c8a06440e38887073e185c2e885d5051204640bb8347004e0c8418780c4838f0414271817d068e05f42d3852f036a1dec32386450c6e064430183cf06420c8c3ee84030c2e162c22887bf0e6a155c36d818f038e4e3a082c17d068204121e8d32506bd04161d0877b036a0a141cd810507720f42271c60302fa18dc0c887bf0f82155c36d818f271e1dec32386450e3e1cc429e802705121a72267c77b0c860e741cd83b92f5d119e608800916ed05f62d3852f036a1dec32386450c6e064430184670742091c0be944f0b1611443df85570db6063c9c78027092a191c32286030a5e1ee43e080b50bc62af4060832f07a105f63df860308ce0e8412381910aae05e493f818f03ba1f04340837302fa37bc6f88d9d1c1e37443338550895b0c5caa0417d80ba191c32282890d220e0c1be80271b4e12b4267967902ba05f43f744cf8baa174c19783cd07a112b62ea85d30c2e02dc1e68e5d18de302c1108b8e88cf06d42d386030a5e119c34c82850d22091c73f84918ff631a2233c77b036a0e74321839b07725ebc233448b8916048c0958fb489173fcc0988f36890f00242d441918322119e3df8556888f0d1416844279b865b8a20bd56f216d0f5e1b29056800b197400243b58b36165c585438f8a4226821c2c1b12a1d0bee89e9197052e0a7414f91071e2e57a48f3425f91d22592070c6010db50096007802502e20382123c5a70e725874bba86da845f13f427f8c4e842f111c17b4177831e05da109cbc1180e15045e8420f8a323ba20afca9102be2a7a0fbc5930df506962ce86fa8343204cae44183802603520afca731a1a2a2a09cc19d0c9904de31d835c826b1d0c907410b851a0a2c3218f0481ef5ae471740d1972221bc5cf40a5974a21bc5da4095a56a4a2c0f88023802e0292009c00901a21f740098cdc80373af42b183d680270344085801300361e6c103981d0272083c0118009012a03dc2d3815e81ef31940d087dd303a060c57140138216006c09c85a70a5e06c401186170bda18640048013023e034412f879b0fba0fe44c680fd034a13dc30f88d511ae236447093ef114e23a440a8a150b32084c29484cf03ee110c07b858b042e34646ad813724961e1c643841b0269085e00d81390c2e169c2f68013034a13dc30f88d527de042c30c811f01a2263407e82130046002412f87dd03ee03dc294815f82be21bc6884213834a042c09c80d10fba1e6c103852f0c2e00242df84890916178c30093cd1ab507de294965d1a1e21bc6a840138026042c00d81390b4e14bc04a8619001207dc3ee97cb131a2b8c56f80fd0ea221bc9e688d5159e16fc9f798091e2a355a0fbca37042d060e4378ace81a3060c04ac01b0c2e17b40858207012a16b409c821303ee1e8430187bd091208bcaa384fd01a2235c45384ad083614b42aa422f8216025409c8213023e07dc12383cf2969084e09c801b02161f2400487011246275c10941398012485466c40958f92042c09c8095045e0bec00483e7071e165c2f6861f11b223a446b801b0b4e14bc10381b10c2e00244eb819d19aa1c0406883850f421d243ac87570f7a125cbb386530f3a) (ReplayFast.packedGroup 6 0x5ac1a0827b03460e840da88a50436113c02e83f730121de438993f325c24ae469e881506a209ac19787fb149105ae0bd800912fa260424885990ea21d3c29f88d711b223843c8878f10d64c5447488930f621e0c2088657054a1a8c1b6837111da05ac434434fa42e4cc4a68427b82f620c20d1c1a300122ec428e80090ad22c0a0d1c34f00ba1e7c21287af079e20bc2ff81a3001201741df87dd153e09ecbaa8bed112222cc9ac95ed17e90d3e07d821b07be00241a78b070b36068cab4434f801201745e8417baad61472041c5990bd6276c3a788d711b214fcbb4931511d21e443c7817b0f6225bc3c1834f0cae1db404142c9956e3fb40908f9e84e734d40048bd0848707d4482420b97ee2074587413f89f6469c1828fa481cb453432683051f31005612c8521027e03941a186f70f1a082c0768531048605841ab8273002a0b243aa838f0fb21f92139c0e504e50d5e07287dd079e060c5d48629176d04065dd8be1161221ec5e340e58dfa148411286f3027e0394298860520ce12fc24987dd04ee18dc3388711020103963798521068a229c13784c2802b148412c8015003a039429e86ed02c218041ab45318092010c0b04357813a4a7209fc13f0c0a0d5c11286f686af04fc302822506ad123e31b86390c4d122600480131ad90d5e09f86010c0a17f42e785cd0212043412c834311d6014433e929d191e09cc2d7848f04621f9412c8357076104fe244813f04e71ce4475413f891214c400785b3040614d4088852104b2185c453827309860fa431b8671027a04fc39b893b12c116ce33b82730ded14c6084810d0a420964647853100a2130c39585210912096408685310212323c028804311d6130c3798713126a124c49b8167048608c43f288c30fb51226084810d0a4209644a08489191e0144376448984b225041a2852109121cdc35686710d9a124c32985df0bba0b241638295023e003c13b80ed0ec608c41ab87dd079e0f240c184cd8abe45848e7918d2cce3ec2244c5210d961bfc4a083450222042408680fd04b21b3424485df128e09a440b8c8f12921ab434b870b0d261facaeb8087048608fc16c87e5074e0e7c1b781830abe13345ee8b09129a34ac35a8848899b060c2af811101fa102c44493ef2656133435a97f11806301c6958b16899b16cc6038bed099a2ff23f5c0ed12821b34244811101fa14841ee823100ba52f424787e5079e060c4a685b3180e2c5c5f68bfd09e65d822d9c5b317d22fe43b587ea8b67253c2d9953f1791253ea9f8bcc929b2f745ea8bd90b662f824a4c9410a421b2c36685df128e09ac13485dd04b21484365865302221c44084810d191e1f743ec835787aa0c4c1ab49478222043429082590dfa130c3768861027a06dc31b823712771f6438846cd8a42249c37e84be8d97042408686cd0d9624ea4a2c7130fb5250637b86f3044924ee30b9131126b09646478531126924de2ee85cd009224d602884c092673b4c8548f61058e0ab48608a9d13ca41c2498c1632d9a0582441c067191d0be617c888283930be40e4445185f2590a0fec1fd08a104160828450871f0e3c2284929a926114200dc01b08a1039e0738450924f2504228478d8f1a11423e7c2f90f9d199617c866489630be425844bb85f212ea492c2f91959248e17c94b28ac7158c228420b841611423b1c76308a104e609c845092430be4779491f85f233aa48ec2f91a4120de41b8450922b0be450e491385f2517a488c2f92a950bbe17c82ee920b0be451944b385f212ca480c2f9195d23fe17c8a2e91f70be4729451f85f2147a113c2f9044d216e42d845089430be425048ef85f2494a475d86308a10b9e17c82e691cb0be467048e385f25f4a430c2f910c10dbe1b7845091bb0be4ad1448f891e114246dd80108a12346be38450919f5f1422848cb85f25de23fdc7fb08a1231e17c96c691870be4b1748c185f2545a45ec2f92c6522ee17c95a491670be4a5a48ad85f24aaa455c2f9259d229e17c928491470be494048a185f2484a194c32908a10cae1958450863f0c7c228426984d2114213bc2f904ed0c8e191845086370c6c228432d865a1142193c32708a10c5e18b8450863b0c7422843218642114218cc31908a10c4e189845085d70bac228430f861e1142176c2ed08a109c617c827084e70be4139488585f24a1a1a3c2f9068d1ba6374845086870d0c22843418682114237bc6f708a10cbe197845084d709ac22846f18de2114219fc33f08a1038e071845081d303a422842e985d21142076c0ed08a1220ea5986731956180405a41c9829e0722407cbd106962f02393c423101e225a357c03b20c10fbe35790d687332024393420184020fba183c307073106764ab964a820b06740824385833a0e1200dc19d00351fc60ce87f081cf06740734515833a14520fdc19d03f516360ce858c8f2f06743cb4755833a1d520d4c19d035121f60ce8e4c814306740504531833a14c2439c19d2681021e0ce80868b4706742d1450b833a142a42dc19d1d791f8e0ce87e290370674af945c5833a171240bc19d28fd087e0ce821e86df06741b746b1833a1ac2075c19d01d511b60ce846c831306740c446b5833a1ad240ac19d2a01204e0ce92ba8ff70674ba347cd833a4aca3d9c19d2e0d1eae0ce8abc8f3b06749d84789833a)) (q (ReplayFast.packedGroup 6 0x216a037c323065a0ca401e805f142e1b9c18c83ef015e1974152966b10724a6cb4a884111a61bdc2ce844f00ba17cc39487130fca4cbc42d86810d52477c09884f91565017e389806f00d206ac327803d0d3e1bc42ce832906460174a9187e50c2a017c146817705b50a3630a875f0a92548c32786cd074e0a4c0e787f482ef0a8cbaf40f7a5465a5202fc59d051e0a34368817700bd01be194803d0d3e0c8c03782d301ed199e231845f1e1d16be389850f8fca0a8ec0483d480df06ac194803d0d3e0c8c07b82d503ba1674378873f074e05e418c806e81ef12440d5864f007a1a7c18c832906460a5407b85af118903de15282950b3a0a8c36892af01ee174c2ea8383079a397472f42a3852a1a8cb39403d8356167418c8329064600f43918667052a0a8c327850f0d46297478846a38b3a548cb5d450f8a1e1b4495742a3852a0a8c1b291b11cea39cc334d2af03c20ea2151c2951d324694b3a8e9b05464abc79581df0751199e39186690cce0d94351872924011a8e391832d0cd2199c1b28fd10646469418c917d0262599c38992068ccf19a43918319065a47147d5915d0cce00d4057920d10724a6cb4a8713238519a639181ab0dee0c6419683231d5219a48c991d51f6e459c12880af0dae20e48ed929b0e2a5a548f240698b3a1a8a02fc59d089e01a402f82db0da21a645b4873d10b519a6327803d0e4606ac2ce8319089e1244287866900d601a4143885b0e7a162c368c5490ebd1b361c1873f128919a601e859d0da21b341c186688da31bc42ce873e8d9b0c642ce86cd0a620f341ea46cd807a06ac24881790b3a19a41d087108cd3548c149450f8c2e18542e985d52dba0f3472e8e88807b1c8c01e406f87aa1c4410383f5079900f603781ab0dee0c64196832300ba143c8c28fa122aa0d9401a80af234a464c754919d0cd212943668251007a1b4441f845500124a4c0e383e701b51b3619183290d99143e03781ab0dee0ca419683230a1e44cc7c08365228e44e475491410dae1b3614a85af91ee07741d4450f80de06ac37886f706320a5c28781310dae16bc19e885d10b220f494d86cc8b5f45741b285ae8daf04c401a8669094a0944136883f00124a4c06e450f852e06ac37b8319065a3eac7c983651fa23aa47e1959510720e643898fce80df1c8c19186d700de5d0c8d0406f83560ca4191806f0a1e0a5c3c7864d0eb501be037850f8e524512037c1790dee0ca4191805d052e1e3c24887b512a60b540098b0300de143c5d6478f8e5242ea306c45f0cb618322f9c5f31909098e46280f7037a098a3c0c96b09fa13bc4b18a988ec316741ea41ab8356167418c805d07aa132c3f2462580d6580a0d5c7290b3a06ac1ea452b8256049475242c982520b22180cfed026620aa0d5c59d065201740d582490dde1c34c1383a6835714ac2ce8301036a193c02e96110ebe1cf40d585a72d1a2da41cf83f70fc90c06194876106020e943bf431186223f62180c76106520cb419183a506025ae43128490860332ec0b096c1092209e4180476186520cb4191805d0ec21dfc498809913891dfe02e824b0ddd1d86295864f0dee1674194832d06460174a91875f0b4e1d84125950d05261c8c16a809f0f6a1fbc11785dd8bba4172117c05d054e05ac117476180ba52f449881d30fca18543bf872312a515ae27c84ef18a114ae2ce870d063215ac19485c10b3a0f5422786f10dd20ca42ce870d0f1221cc30a83230a5a40b437b832d00ba092412581e703a6047cc0487290ec61c8c1d2829512a61a6434d852f1bb614ac4b187611e9219a4136800902d6140a3b6c1830ee11d8e378885b0f021d1a1efc3df1c7e5a92296c52d0ec640941b2902a8ec70d8c70d453d8a7e14f23b0ce6f06c637921e8c0f52bae0f441ae4235846a1b3a2e0c5c120064032388c05d0f6a18245d486ed82d62de2304c009166a182461146cf96ee05ac5ca46cd8d9e59aa365cedd1d760da478b46b58e361bd21ebd0ad07ae425a351c73d2c211a4e3a197ae806f00dc4288539113e202c06f80090a26359a33bc3c302ea0d62326c05d0b05189e1dc84008c3343fc81c836923c117fe077840123e241041b491088bfb1e041e645dda00e0d8c84d45b3815e05122d7d17118f645f22cdc779073d160e0ec82488ad346ec1b291f48a7f14fc888836721e914fe1b48363237914f6817901506ca410a28ec51d222e43dc1b390188a3b14748e08363209514c610383d4824742347ae81231fc514868f8910906ca46e2109c05d0ede09cc109800916b621d46b7421380ba084a28ec36506d240c2256c5e30c3239c41b28e9488db384427e87a8884b2f640b58b84871f05ac5ee437180ba30540b58c8486af5c14289431580ba315c0b58d5886233f5c1b18fde85670174554816b15c109ee43086390959089e1dd921083930d1422783210f6e089448098410c0a00ec18a80b7078e0eec1e0827b0392089cba0846d095a07d43b08dd920ca37f2113c2b306421edc1e083bb078e02dc11298410c0a0e9c1138311073e15f42c181f480eb30d403a8b7e86a33adc76d427b864200ec37783c111f5068e8b391e3060a3eda0b5c1a302d60eac07d41a380122edc2ff851c82d705ac28e417ba8360e6a0b5c16b02f600243ee8bb482d705ac0bdc0090bfe2eda0b5c7ad044a) (q (ReplayFast.packedGroup 6 0xd9c6e2459d9bd23a741b38e768acf3a446f283671cdd158e38c86ab1b5d14661d48de31d0a0d9c73444c18af215bcbd184830e6611fa195cdb71c12381425484c082a301242bc856f02a2120c35b962a82a30cac2bc856f2bd211f40a89841064d13062978db71c0a38346eb80af006d0cae28c85d70af217242b784bf098211fc23e88c70655152658984ef161d14ae3c58bf101a62a6a284c6e71ed9135626a8be309fe2a5a26ac4fd09f22a52268c05d0ed11196232866723a501b62b9857700d904de4428271001e04da01fc03f008e07aa245c79b0e1e217a00fc111047a1be4102801e8127024c043896088934f3c2de9324888b2fa45ff893d1809009600e802483fb0cfc0fe444387122ea21c2c23f0709107e0dd8992821f1ba42b14085810a043a1f7c863065d04d61c08134870f0bfc3164011801a0044007838680e3047c095800900e10e665fb84f517cd096e05a89108257096c284412589163e6c7f581252321048e091812b1e6204c47ee412b82565c52093c9fd211a3f8c0938ece8593466c8fc8f1f083e44fa145cb7f08ae2272003c2c9000e0a2c2958eb0871300244328bb68603024457f42c985920c02196c85b0ca61acc39b43299f623c348e5883323910c8e0098b9485170a2c55b80068633237c42688d30d12196cb3142f9a25a468c2da80d31c8d0af61ec8dbe857336646cd85e2854b226421142a38aea4fda14dcdc718e23a02146c56f0fcd0a2e55b883a85130bfc2f085b91f260f6475140758e9a227461b8074850f081c3db4285858a2d9a0d4c1a9122909fe17c984084db345c0098bba84872b840098a92845f0f1c12141df8cbe129cb5e81cfaac223e2001c6df05ca23f4001883d127106a6301891e81573a1c1b28e2280d701743d687e50f5a0f540e781a930120fdc37f806b00264f3c5ec80fd0ea21d3c46a88d925ee4fbc47485bf09aa13442b384f712de2a4cb308b0880d72ea43a792f70b861eb41ea81a930121bfc2f5805d0fa65c3c0358b1d077e29fc0558b56839f1eb41ea981d035321bc65a406b87aa0174c04980b08923364c0486ff002601ac66b8c2301561fba035c3f702fa14bc2d38d571ed260243858a310e2e1bfc3bc8615035201ac518877907ee602430a8035089e0d4c1e081cf076101ae221844f018e0c9c07187fb042a1e74035882111ee0b549f78c8129ca31fa0e7c5a70a5e06d419788cf0cfa09ac2ac8b6902ee0e720d4c5a70a5e00d4227878d035223ac3008431110e0d4c43e415982b2053419741cd868200d41978d3d2f09072e0c08b34821745dc7c884a922dd00d62ce8761089e1ba4378803502161c320d5c0090dd9042e3c498248147169c36d938f26c901be02e87ef045e1ed2034c1bd103d017e8e690fb054a463201ec38b021500d601a83b90ec100d6391805d065a0ca418c8035007a01bc880403d807a00d418c832900d2017c30b86150ba61754b6e83cd1cba389a034c0a3007a00d40d5831906520cb42278533015206646cf8dbb10b604b434b86911c6a19d4b33405f807a06ac2ce844f00ba017c33487e5265e216c0e58285074d017e2ce86f100d200f40d5805d00bd028e2ce805d0fca028c1918329035600d48728e191c2e00f4227932f10b6072c1d382850751072e0e781e10d31028e1918329035600d4872803d0de2167402e806900bf0a343f2403d80be00d4194803d0e46417a01ec323065206ac0e681cb03b2028c0eb82d10e4600f424841cd8b3a0f5402e82490632132c2ce870c81ef06f41fa839e80bf017c2ce805d0b5d028e0d5844f0736133c3ba885a80bf1a7c0d58329064600f402f875a80df167486b8f6d0e261f9405791050f92051202fc3a5074e077416a403d852a231447b81dd074500d601a81cd065200f434f832300de0b5407b4035806a06ac2ce805d03be073c0f080a300be0a2cb4e828f07120e0c34d976d29ee1f9202fc0a3006a06ac0ef81e1039e017c227806b074a0e24144976d0e8e216a051c05f0b3a113c02e826d050e028a136c1df006a0e840d581e103b2073c02f859d00ba1f9430a96031bf60d9470641df806a017c2ce844f03be0e9c1c482850ec60f520efc3a9006903de152849080df01bc01a81ab0082077415c803503560774020806f007a0c6419681cd054a077c1b2871301ee1a241368faf1f121b0413f88e708aa531c79a426d8d120a9432e84450ada20e4420880911a60e9c354837308aa0af4a638ff081ef44d488e80f71ef9077e01e81cd006a06ac037805f0de21bdc18c832d0e26077c8918f85229603de05780f70889077e15281dd008219740ef82512cd63f1c7cb938f08aa09fa0efc6891072210440488d30bde1aa422a83a7298e0dcc15e8ffa839b017c01e865d06320cb4191871303be0d948ac8fa52352073489741df8cba44948c48f99229a073614d8399107259aa0bbc1dd03b2059a037c0350356167418c832d00ba0f5439487130fca132cc04864d074a52f41d3403580be00f432e831906520cb41918a170dce0fbc15280352cd602bc41f929300de047c136800901ad01be02f859d089e017403786810147216c99787e480df06ac1948323007a1a7c03782db00820b4c196805f142e1b9c32e82a52cd6210446986a908aa028c0e681df06521bd42ce844f00ba5b843f28699265e) (ReplayFast.packedGroup 6 0x234202ac50901e20cbc50b805d0fba0f541dd8a6b0ee2002402a82a71ff90386078805d24c258c418b85a701c25bec4ae8f5b14060f543f28291141601bc17840f187e62d646ef80b701e101c6398866f0cda19ac338863b0c72113c816832b06b60d7439787170d621acc81683c107de05cc00e93dd0cee0f1402e8b59079e1f9430a95130aea103401181f100e21b2a206c5750ab2161402e88eb0c0e178c24e801f09ce1c9409e89b72a11101e02e824b21490fae1ee805d0356336c5d4822118450cae2c8835b20590c9602e8b9d03024cd45cd4323849e0f5a18fc1f1300a207a01bcf9b1c76465c813918f232a12a401b431989e231146218c47137a312202ac05515610bf617f90dc85e33c3c8b2913721fe3fcc37091dc859b441c18491ea853b0bc480f42899f7a0d9c7d341d3a34e40a41b3918682ff1bf425a817f03a60bc417f8e4b1f8a12641428eab04463e0c14e83191f9a09be16388ee84470df4156813683a712d40bf86fd1f2a13ec7a183671f12126414281d311de04dc1be828883a70b1c156828882ff0bf4185817e838701746248b7f242a22720bfd17f0386408c25091690dfa45cc142817f1de9070e37e917306ce45a48af82851dea05fc477813722f60dcc1be8f192242225c34482a110125a6a0bfc295058e0ab48bd8319224104a61a382bf13be0d1c15f805d058208943db87bf0e6a15540c1824f07420764094851d0772288c5db81c3175104a611287bf0f86017412781d903ce4d941a383a103a60b0415f87b70f421cd42aa87ef050e109c16682cb066209bc0bf82230772435475b8129025e3cbc1b38f3c82ff01742aa81830fde0a1c11287b70f42288ca5080fd082a05fc24284d5198e301a137c05d049e07640f381d3131e13142eb849504de0ee475694a106ba10543a197b684df113ca3583cd08560f7418e4107868e0b3415f82cb058208943db87a10756017433298410c0a1c7c39a81070c2e0a1c13f86a513c24f3c44d83a707ba0ee42ab93ab0a3a079c18e84850af209ba18ec1830fde01741cc814f266a1ed2083c66504965ec408342c380ba093c13383a685831f7411240bd80761abc4ef836904fe4022059c0bd01660fba060c0c124d50af604882b980ba184444e934d16f50abe1e0902c855732140048b9c84771e847418e8122061efc3e191eb0c8a0d948d983c102e20f0c11d82e7035258c40709260845f0eec1e0822e82570f74a7b83ea815b443c8f98fc11e3a02b47fb40d3819e034a038c071025629e443c800900ee17da137c5ad090212142bf88e484b3368460740d39526034c5eb42438aea161423f9446829f053c12141c98b96413a0d1cb930d4e2f220c4c1810495041e2cf803b1052375420681071fc906061918c8482ff060c5ee961917ad05ee3b5868682a3113c02e846d029e06241f38314829f5c6c07fc4ff26d1036622d88fe81970174c2082250f6e092c258970a80f708ec0d1849900f65e8c203407b819603fc24c823b0062118c0a78151060a12f488f889f055620042508271204218dc3638fe90242015c06c818100f505467bf82ab04e2183c442414f81960f6407fc499047603fc182879522c503fe24c823b0f2a3eca065c499047645a47dc82552f461e5420391d708c6196c07f91eb2e9a22ec14a82ab207644ec02c88df108a032c44c817f084503fe3ca91d70e9203fc2508271110a40ec34e863700163c6409b889706e62024140828f227503fe155913b0ea61c9a062c46311e223d444c87ff1942034c3a5408f800e1fba046d6bf001203fa044c05d049e4c94447816b14fe574454940218112008404682c1029e5c5c3fc408d80420124046808f02a6017425b824e811f0234010831d0e56023c1a290731bcd023e0468021063a012439584771bcd0086395808f0a5e022494e852f0bae17242638ced0e6a00846e48dcf0946372a047c72b011a3a04297853518f25e8c2eb85c90a5e022494e808f098e0c6c046828d0a5e022494e88e31cf6371c6d48de31cfa12a4231818716bd023e339831d009214bc044929d011e2374342408f811a017413797a303920a3441a408d811a0afc137408d857e14bc044929d011a0c6cba697a3094223bc062808f028f176c2ec85d70a6614d42e48dc90b5e0ae46e6835d06fa0af2062c52f01124a7429985351d1e16746d886851d2e0d741be84631c860a84645408f857e0c6c442800d2e4618e418282f30151023645e831e81130224028808f0a5e53b42eb85c90dfa1ce421c82c50119023e0448739011214bca7685790ade023c16182c109ad023e062852f011253b412c86fd064e00d4047863d05b1023e2eb85350b9211d404780e709890316297808929da15e42b782b1055e135a046c325125102260a884c10906010c04488cb050a0a6a044c25902a2120c02185790ade57a423e8313011202a401a850100ba0adc22a85db0bb2175c29985350af615f42b385b504ea18dc2b1808d191e03140a381e30d760f341ae86c702f5051e02e8035065502262ed85d70a6a02240a380c5191d16d604f809d0ac7093c19544838ade15e4241867108fe09642da80350626158a2b3c0350a6614d41ea835f0f5a159c2ce85af0d7e1b8a2ded6b5073516e62978de31b8e3a0472d8e7b0472002430545b58d6e23ba2d7cdb51ba6))))) (q (q (q (ReplayFast.packedGroup 6 0xe54bcc839b07ba028428584e529e21c1406f837505c72f6c3a9863481bf002406a81830442070a015c02b058e0e9438b80f90f7e00ac16383a90872060434f83cf03221f7406f800901aa060c148c4570516254469940df80560b1c1d487dd0872064402e80df03ef2f845ed937717b9037e01582c707521f7421c819103020f3c39c832729821cbc18d83132bd21a7c0e780df02161fbc0fb8bcf17260cdc28241f780ba347427e8e4f1f520eb47c8410b82d601740b3823f17122e345be96451215037e34f802b058e1ce40c08327075253041e7843903221f740e787ad0e5e00a418d8035062657a406f810a83bf04b40988f24821701740858bd3179e09cc3b587530bce41242529524821701749db8c03180e1d4c2f39049094a51ca06fc72f01be02bc08541cf979633cc67683e30f3207da085c4a70215037e06f880310164a6c3fb872f0e2e18bc25484a722de5a548fc40df84c21a7c06b80df0952129c397973f025a3b7a015c181006a00ac1ea87bf0d3a0c4c6b986bf064e03c405787ad063657a402a872f0e2e0a4415886910e721ae422a81df0dc6073c8ec4291815e00d434e81df039e3c5c17d913d05c647b2144c1ff0512311c90b924f0fe50a26b82895084ef115c28980d4839f1afc32f83670dba073c81e41df815e46dc8d781df236909be1b9834b080203bc8d5402b83020c4c02e869f07560f3c01587490fca1c5c26580f9034e06743c1891726b224243da41a780ba00240b58611034e14445bd419d80ba2f740358bde81b740848139039207a40ec7a387ed0e0640dc14a873880570c6c1938035062657a4078869d1ae602bc35f971d10a6215442b929b251e4a4c3fb819d1d7640fc813802b025a1b2406d9037093e129c2309038833b0c4c6b9832701e202bc01a869d24fa0c9c0788033006a1a741898d730d7e02bc18d95e9033a3c5c8cb91d9025a036c24f84a708c247820cec033015e0c6caf48367230646b47818739025a0a5406b80090671060602a826f11c60894489827710c212d43e0800d09320bd434e80f106161e4a078c2891e8d01de26d845280ab015414881b501e201dc00481810cde19b4338805d0e02067412585710e5e1c5c30c80f90fba365c06a81c306ae5c14a67419d80aa067403b429181e201dc0c080550cda19c4132819d83060fec3cd871729ed03c603b818100aa1cc4336866b0ce218ec02e80f1052209240ce83d6852306f40c194cd0ef20a42166c00900ba312458e8e41121103c60bc807700120154337866d0c7618e4227869f0e2e1ac407c87c30fba1b6c06a81830b1e1b64145407781e201dc5d4818100aa1cc4337866d0cd619c431d8639089e017434f872f0e2e1ac430c80f90fba365c17887532186465c166890d122e0f3c9959359242e301cb88827285e305ac02e8be717fe227407084ff0a362b1a078c077175205ac0c080550e6219bc336866b0ce218ec31c844f00ba1a7c0bc82f10fca1ac43e186db06460dd428d83cf00c203c21bac05d01c2430c195890d180e5c9c13940e181c2300c9968bce8657430c9d98e1e864701745c686111a862272178c0551752060431d82f12f5e533437642f18e2e6022132c05d0e4901de5d4818100aa1cc4337866d0cd619c432a863b0c72113c39787170d621acc07c87dd05e2065c30c80770ea620748f59107232e47648f682cd1602128c13283370bf229e458680ed1f7901de0cb816b00ba2f9c5cd8b111806227403b93b70d9611245e742f19b2e5bec4ab85750aee0a442de42a796fa4edc5c64291af5e49e469e83ee83030154337863b0c72113c02e869f03020a441d084570e2e1ac407c87dd054e2e545ea8bdd07e21d4c4de84f317ae419c5ec42a788ae0e8402e90c3121a245c48c932b26b2224c90b82ab180e5c4413994d1079d0a8e0de859a83030154337866d0c7618e4227805d0d3e060438b86b10d6603e41d487c30fba1b6c6bc87870ed6300c0048d6a8303245c9ac818105231acc1d441d78ab64d6c151819daf5e0f0493c83ee83030154337866d0c7618e4227805d0e2e1ac407c87c30fba1b6c6bc80e12a32035207cc05d0a1d038602e8be717b62ffc07c816b29c633b444e8ac70a361edc475405580aa1acc1d240ab815639aa038ce130525015639886710cda18ec038920f142e19bc33586550c7218dc227805d0e5e1c5c35886b300aa005c0b4829120c603840eb802304f206741ea87dd0476060c0c0829797264edc5d0419d80ba008c13c82ab02de0f3c0ce80d119c608d20ebd06302de003c50b817900ba04441ea87e5033a338cbe58235052e09e417d90f303ae34943759309057a0dd44a5419d80ba067413c82ab01a2094e12483d681a3004c068411191d61f0c3ee87b9079e08ec30b850d032e1e8c9ad81110ae6246a11dc40101de3b12070c253142e08943db8b59047637cc16683ab07760c2439d8ec521fa44141ba84130d161af46c840558c76483c02a80e1044a0fcc3e192610db658c2070c63b241e05e422780e124c258c418b85a70f661b6cb7d85cd0b9e0f541f583cc81c318ec9078a170c6e113c02e832f01c20f543f283bb05d229ac831849104f21e7464840e18f860f3c07086db054d038645788d080ab18dc31d920f00ba03c407084c300aa1f943e183cf054e1b6c19142a79956) (ReplayFast.packedGroup 6 0x1f0439883ef1bbe07cc1e7902d0f721f0c02a844f0d3e03b40ab81050ca61d1c2ba850b2df658c40b78110820b0fbc32486d512d2177c1eb80ed0dea02ac05a8ddf205a05e4227880d027a0b4408282530306205c11e83dd17520ae4581410581561bd481681050146076c11f815f091a0e4c1ef852101be16a2158c16f2c6107ce0a88007004a1f040d9c73116b1009600381510f7e02ac37a87b90f86009404bc22f0f6d009600381510f7e02ac37a902d0f721f0c02a844f079e06cc39782c70e8e009404b86530da60bb40f985e32f2259240c18232812f1a441ca82b0804b0b1c3a383cf205a113c1ff82eb0ca61a4426780252f32025c047806285d702ac37a86d305d6100a163c3cf01561bd422782c707fe142c36983fd05d7178c11583d6858f15d41e7844f03e6142c158c233030608ea119c5611d8907ce1878a17062e142405586f5205a113c36982ed0bc605bcb2489c303061ecc3f7855f026214820d9c7dd02a30154227805d07aa08943f287170f36054417583bb0f121f6a0a8c3d500ba1f9438b98090f361cbc11280350e62001c02a844f09960fbc12e9513077a08cc3a492ad0c9605441249057212e069c1b1819d0c121ed20a8c75f0f361854112844f0b4e338c0a880e301da1fec00c880d0366604c0f984470d8505463af85a70e920f54227877f080e069c2a78ac30bc602d458a83e102a1006622780190ff5094e02e825284df16b42d2819684bb1f5c3c483cd0bbe1e92119d02d02f20f5426583eb2a25087e227816d0ca5018e0318264841b05cc05f881f036a018a0f9c6250b1507c61e483ee831f08cc033807683030174127870082bf5a8c11d4105889e377c10f410380ba092c6ff40db88060f7c73c40bfa05a207c03481b504c9025e0d88d7c811f06dc0d889c2805f04141e0932e80371b2c80e9013005e40ea006c35d241e05cc2b88264800f001c39c801b030257a402a805d0e5e1c5c121800d079e0ee4a8987e4801b57a400380550e72060400d872f04860c9ca6080bf2bca003c3a2804d001a0c6c1ea81a10e360d7c3e181b50c921b0c04b85ad288a11fc24e857f0bc60834a0f8229011d02fe00383a9017e006caf2800f0e8a002c39c818106360c9caf4805500ba1cbc38b824302c2059c27082490fb608b43f296b5079e0e740d040bf800e5794026873903020c9c189805d049e02e601a83a9200a41e47ab90a9214602bc40896a6804f093c2708160800f017401386b7017e060413482c705620a5400d831b064e00d418995e90fca1efc3e183cf0e5e1c5c05c8183000e036c07f824f023e058427084cc81ff059c17840dbb00a07ac51e84c90462023a003c1bd089e05c44aa819b0b8e0e1436d85a70fde1e140f9923f000d02e602e802703021f941e786b7017e0b1c158801b017205c43498955036a4d7205cc05d004e06043f283cf0f861efc35b80bf058e0ac405c80db26c903ae0b3800901aa1fbc07f89f48173060418d832700ba009c39795e901d609240b382c70fca0f3c35b929d2982040c00480d5051234c43f785170171040e02e824902ce15740af40eb80ba57a4163802703021f941e786b7017e0ac4c0280db8806132205fc01b0cee009c163829503020c6c19383132bd201743f287bf0f861ee41e7872f0e2e4d5c1ad83590c92007405f94f5063e169c0f5853b253a530424e84e701b61004077824b01d6037e00480d501be062c1448d3281d7042c81a91d1239214e45ed40db830614341188561065102fe1e782f504dd0286447816b1585009e38b802680571f6ca7b8ed8804f1e6c163801b03020c6c1938035062657a402a844f00ba1cbc3ee86b72efe0f5407c83ab0772544c2ba85890ee61e24272920f03e2036c11c80091606061c0818bff10de2efa00dc18106360c9c18995e900aa113c02e802b08960134af295e1052a02841ea968d0fca1cbc38b86b70d5a148c265826f00364ab44d2875f2f1e0b7c2d3854f031e0ef4075825d004e02fc441858a84bb24c4047401b8626132c2278523009a0c6c1938035265e0cb400d87a529e207242ef849b01460f340cd87d704ba06ba137c03500ba09240b3826f0aba05ac447425d8146076c7098167023a023a0b6c1c904ba05b219cc00900ba308c6698d270f6909762728969035e066a0b6d5e12a7609740cb40a183020f3c3dc87bf00560134af282b1052a0154225831b064e00d418995e9089e01740508955032e05b438b87dd0d6e0ce417a840101de092485042f583060bd219cd7990736139428542f58ac20ffc8c68f0d1f624584c2891ce85e315743f7426f8492421c8548f5720f2157413742b9ab0e508a137c6bf015e0ce2050c181079e1ee43df802b009a57941588055089605e401a83130e5e1c5c3ee86b701420ae400480d50306166436c8c3504de30f215cc05503020c4c01a802b08960134af282b10f7e1ee41e7872f0e2e1f7435b80a100ba1a7c2b082b917ba2f1c5f085990f321bea15cc05503020c4c01a802b08960134af282b10f7e1ee41e7872f0e2e1f7435b80a10ac21ab40bc8261089e017434f82b90b4e139432987470ece102c445888d10d623a41b587870b32203a15cc16b009a579435b817903020c9c02e869f03364a7415c816f29821434ade81cf0fde56347278bfe814305e4227869f036a)) (q (ReplayFast.packedGroup 6 0x43400e87b70a1a080c3fd401d8c2e113c1e79661077658dc8708daf29e20d9c48a84088037003c006800700aa113c02e869f0a66192499787230fca1f0c3dc872f0e2e1cc43a385750b0a142c1d283a705760b3c35b801b003a0f3c01e966103f622fc632818307ba0eec07e90e100a61d4c5ff405383061d4c01fc8b7180500f61e7801b074e16042ba803d007e05e40bb81d90352127c02996fb05ce0f1c1de8bea80a709dc15e403f880a14f201ec3a70aea017401e858326ca01d40b5948a807b542404881790e9a30dc19c8b7e803b0e9c1d287b7003a100407783a7004b14f40ec8ec2803b113c286823f1df2107c0b787fb2979006e1d385850b0216242ba805d003600740c187ef0ac2008c01281d90a3a135427f84f70eca2f92012c3ff1d85008e1398c0717d21e640d2401d80ba1004077824b1d85006e1e7801b120a0fba00dc05d04fe6104296851d03da1d94125814f066a1fba007c00d000e0154227805d0d3e1d24956864b0f7e1cfc3af978f0e621d0439e83d5044a1f9401a872f0e2e185416f980926da26a41d383bd07760e9467185a7065e0b3c007824b034e2b0c09380b32f62019cbac8796801f031c112844f00ba038c07687fb010a12742f185e5034e06743c1890f122e208c9ac8215121207e4308400d804a00343a092ac801b00940038055089e017400d83d50e6208943f283c507820ee401a872f0e2e185419798090fb64f742ba85890ee61ddc3c49721241e1e940e484930936005c007886d088203cc149801d0d1a090c00685710276282a00ec44f05a2026404982648037009400387c1003600740889356803b1f04012800702220074012801b000e1a7c3ee8023030603bc132855701bd008e33b805d0ac230ec313850d0202102c44688e92b7a5d443c3859916250076012801b0cee4f743dc87c3000e0154031812b26ae0d641ad881f0302155c00786430e86008c21f872f0e62186400e87ef007a04cc36581e50e0100f687286a1204d0076007801d0b1606bc83384db01e604943f74023830200f4030401b8f820094003811100461adc01180070d6a1edc00d80630f721f0c3e08025089e0174029864906aa1cbc39887dd0116026c647803f049e092c0c8818305ee0cbc07382a90c3213541398c07276e2f7204dc0b50181018e30b8102807f022c227803f00c6323a045c28305a2022c7af818080c7002c0c88181293e49e407f403f8f6e018c01f8197030100fe01f809a80c7113c0cd8c8f01860602029c023000e1ad43db801b004a0154bd7835f0302155c00e800f02ea10fc38087b90f861f040038055089e5aac2f1872f0d5a194c39883e90da603cc197402380361f0c3e08025000e015402e872f0e2e1cc43ee805302e20d540c086190aae018c35c944700461a3c34881eb2f0e092c1ee823109ce0c72031c007004a1f043e1873100a605c40c081730d6a113c02e86b1007a0f4c0f7806104960e3475640538d6a1edc1af86430c921d0c361803d041a014c030806324b65aac23786db19560aa404dc2f7065d018e02084790569018692e81ef08e25aac0e8405380c6060201ec26f0b5a060200dc7c30f820094003844f01b604ac3db86b50e621cbc3ee801b0c8619243a186c306aa026c030861700d2060c2378063017e11ec01e80e900a500f603487b7089e04140718515007a046a05fc6170b16241c23887fb065e0584029821080c709bc4e1406184ca09bc031401b81b604ac3ee87170e62001c35a87b70f721f0c01280552f5e0d7c05f801d001e05d400d80610ae2155c0b586b9087e1a444758151046a22743a982fa82a3185c0af85e280370094095835f02ea007400b800701b61cbcbd78619017e1f7438b87310d6a1edc08f87b90f861f043d68055089e017434f82650c2e060c0a885e3042e5ad42af832f187603b41c6815f0d7211bc32984551b2e0f4c00d820b0472073c2a484ef030e11120afc6410d1e159424e412b8f820094003811081b71f04012800701b604461e783c10365036e3dc87c30f820094003844f0f6e1ad419f979d0222036c13280bf0c2e1f740c1812b02a21fec40d80c181820cba0a8c617003a05d410b832f02b236b2095c2d10716046e2af8c3a8223001c3dc87c1004a015439787b7067e0264168838b0d22113c088811b187628f432983df0e0e04aa08dd79d0c920d543fd810482235e7422781712f5e036c3fd86490132041608d832e81b70cfc93c97af115e5e3419740618f82009400380550e5e1cc406d8061079d036e227869f0f6e026c36186b9288e0d7c3488095001e5e1c21f88eb0806060c3f182e281371ad43db81b50ae209bc9da88cd01361a4ca2280db065e058425c96770739036e0da85710d2605c446687b7089e0aa43fd80db302500960038055089e05443e087bf0f861ee437a80ab004a07cc1e7873107de377c05a87170fba0414119811102be1904b9d8a170476100c1ef8ec4847740b41378183119a065c4ab96b52df6418c23c8279171d08ce1f78ddf142e40b4227920b29e2057c3b6823a82bf142c3e6839b0e8e1a44329410582a21f7438b87b9000e1efc37a80ab0f8600943e0873107de02d40f9902d00aa113c3568105241653c432987470a160f3c088c23b03060ffc11941058d5a1adc0a887dd0e2e1cbc3df8025000e) (q (ReplayFast.packedGroup 6 0xf543e187b90fba00741d386770a1a007a00ec71b0f6e0d2400e80230c2e026c1e4845b05ed00ae43f83ae80470b7402e8023004e05ac3a6861116fa1664a0e402797c22f1c1008b7e80471edc18b82dd07aa017400480d5004e008cae8802b02ee155a011c0090e9a30f43b585990f0e1e640ff83b71219007e00f83d4803b0df41bf83d507de007400fc3df003e008c00480d51846002402e95d1044205e42ab802b849218aa011c3df00ba2de40b58be106f22f7200fc1ab004d00763db80e901da113c02e801f030625842af8159047e04f493c877b2dfe01b46bb82e3004600f40e7401780021cc439187170036003c006800700aa1a7c1e283c107de005c07c94f712861f0c1e78beb003a012c01593cf027a4c92015c44308ae00aa025c37d009658340eb85a502ad012e2ab80a303b22472015c38919b10076a7b844f0d3e127ca7886530d5a0ea4b308095088613441c483570515005e39180070e62006c1e08001001e003402e869f074a0e9c35b9661002e1f941e78beb088613441c4829908ae165c00e855703b2293200ec07528b6345200bc001001a0e9cb3083a50d6e0b3c15d8723000e1cc400d83c107de0f1438b872f001e0154227805d0fba544c11285750ece1e24076810f09ca055c00b819d1ad2018c1648245248616c200bc16b2612069a000c7310e461c5c00d800700aa113c02e80010c2e01bc00b879b29ee00ac3ed93dd0cee0f0444d87730eee1e24b9081c907de02cc43e8f06802f01bc000801d0e621c8c38b872f0036003c006800700aa01743f281830f861ee400b83cf07820f0c44d83ef11821994c20804b1c3a273200bc6170e3601a400b80770d860ea434681e707a101de1be83730f6e1fbc02e82cf0742093c2f8855f216241b482c90b31d9a197c310401780d21c6c30b83a5074e19dc1ad83590d5a1eec11b8743002e01dcbdb406f803600341bd83b907aa1f741ff40018e621c8c38b872f0036003c006800700ba092c00083a5074e0b3c045806f077203ec313406f80de1e6ca89802a811704d4a84406f80ba092c05085f10fca1ee403783cf0782374405e406fa6ae14a407785ff02663b32000c05d0496007439887230e2e1cbc00d800d000e015407c837f06fa0dec3e187dd011624ac1e783df216241b482c90af21664224000849f00dd022e3f7805d04960f043db871b062e0304059808b0c26263c05d82cf135e1a3205dc05d049627d42dd80bb00120f9c06a40bb89aa1164308408b80ba092c43380eb0fde10944fa84f509ee2fa200ec7310e461c5c397801b001a001c02a805d0d6e1aac1d483a5036a16b407c837d07020dec3e187b90fba022ca22801d049602ec1e087b7062e03040598867022a096470140c182461fba05dc05d0496046449583cf0fde0f7c09384711c01007635b83a507020ea40da85ad288a060c35b83a5075206d430b83810b5a162c238837b06fa00742f183c30ee2157c77d8b8e8117113c29a8533133a36ba00ec37b070216b42eb85df120e1eec059811680370074007800700ba1c8c39880bb04961704060808b0fca1e6c00d408b8fba0f3c04540c190ee37d4491408b87be100c761401b801a022c00e805d0176092c003800f0b82078439887230e2e006c02a844f07aa08943f280f90c2a0e9435b86ad005e0cbc12e8047043d02ee398872f01160074007800d000e02ec0ec81e30a5a147405f81330fdd02fe1a88eb71e160da475c40bb811602fc00e87ef0c2e1cc439187170e5e006c007800d000e01542278ec10b82077404983a50d6e1ab4329877d024e02cc05d800b2bc2327205fc7dd28660f5205dc05d0fca060c3e187b90fde049c08b94a9031e3b0c96c856081270e84c17876c8117007400d800f001a001c02a844f00ba537c1d4824f074e0b3c2e08957115e1cbc38b86ad01f2194c3e187b90fba022c0c193250fde049c2af81171d86125c05d408b8226049c3f7408587f60a8a012d4eb1775007600d800f001a001c02a844f00ba1cbc38b87230e62007430a879b0fba0f5411280f9074a0e9c35b86ad2f96194c01781c9021e0cbca78825d01d2028c012851d00c600240b58b830ad61842031c22500ba067418c84ed06ae0c52012c1e102d9007639887230e2e1cbc00d800f001a001c02a805d0d3e1f943e187b9003a009412485c102f2018c02e83bf059a2dfa031c17900ba0924004830108860ae2012c055000e0034007801b0e5e1c5c391873100ba1f943e187b9003a009403181d903562932031c3cf0d3e155c0d5828b00a60354030c35703f2105a029c05d03ed009e145802717b62f1c2718be0804f0a4406a402580aa001c006800f00361cbc38b87230e6201743f287c30f7200741ef840300490076227805d0d3e007435b83a9283e03240bc87b503060cac5d8401d8c2e113c34f801d07520e9c15d82cf0d5a194c013820707ea03dc2bd81f4804f06f430b805d0f6e014c197816102ce009c1768229073e15ec10b40538f6e060c02e831701da25a42af802300a600f45d4405386f233ca01ec3b512d6589cbb088d5162e555c583401d889e08fc3f181b1266e007435c973b074a146c3db82f7065e025434f805d0306157c01187b7036208fc99b8617106e057c17181cf12d6147415884ac803b08fc22783a1059e1ab4a5e81650ca6) (ReplayFast.packedGroup 6 0x1842ab804903c60da41f7805d000e14e4008824b113a05540b5848117b6359c6a6835709f202dc88a401183ce01743dd823f01fa230416080cb30821fbc008818308d62f6c5ff839917ee0754baa40618042007c3e0803100160fbc5ac87b700ba0924127813d011501360ec92788093187c17340318042007c00587c10f721f0c3df86fd00c2013403a80310092018c0ec849880c71edc4aa8171079a194424c40498c9a1262018c061097618dc3df87c30dfa1edc026806300ea128400087c10016007c010803b0f72017449188ab006205540a6846b097e0f3402484810ba2193412482d9124a076c1c8807080c31bf400087bf0f861f04005801f004200ec3dc806500c201260248617016a248400a891080c31efc6cb87dd00c1019637e80a302fe126409f82850446019403d8fa11f3a3a941ec8f7a80f7197c18291532236455477782a1018a610a032cfa3233e0be4780403b8152019413082b700f605fc01d8e6480f70adc299856f0f6e017422880490a3e01ec17f859d07724f741cb824b1a76092203dc0490a3e114415b85330ade1edc02e8de11cce0d9c72d8e59050a03d49ee8397300a0922032c0a907de4384339840906d238c417f8e168043007c3e087bf00421edc1e080650ce60adc183843a80cb002c01087b90f861efc04b87b7078208bc30b864d0155008601082ef00424adc130801f0f821f0c3df800100ca01ec01d859c80f71ee43e1807b0c2a08ba03dc0210f7e1bf46cb87b90f86018430b822e80c30174030805302d618443a693771139019613d8021803e1f043dc87c30f7e1edc1e0852d00ee0c246ed8ddd045d007e00f800b0f821ee43e187bf00020254047807b050e185c3db805d02a66104127834704fe00842c8889b09660b5c146846b00c90086010825a811f025414386170f6e007c3dc87c30f7e023c010822e811f0eec1e086170dea40b40fa88ad047a15dc04740958f6e007c00587c10f721f0c3df800100ba092c0a9809500f60f0405d86f5014102ee02e824b02a61f3c03d40a180f60f04055822e812b002c02e80a0803f002c02e801f012a02861a2824a804b2f6c0128bdc802f00240b5801716f502560058095047e0a1c3e087b90f7e1c7c0509841020e199470e8227140a1eea050c00b012a08fc3f787350f6e076430b801f05960afc3e087b90f861efc09483c1045e02fc28e812f0b5d02563db800b00ba093c0a4808ba79e0e9a00fc00b068e05243db801f047e4f3c1d1401f80161efc02e85830492155c3ee80610d9e007c0b5805280c3002406a80610385007e02e8611113a0d3c5bf400b8f6e0284045800b0f821f0c3df8001003e00ec0108dec8077175c297843b0dfa131c15b829b050a051c18586c50aa6398200fc0a100161f0400f803b012a21dc04bc8a1012d028e0bf813f01ca0d9c14e409581460f043dc87c30f7e025200fc0a307821ee43e187bf003e025604a822e803f028c00f808b0f721f0c1178def068a128205bc4a305fa43aa050c7b70f861ee4005808b007602846f68def045d0286005827b007502566fe8dd906ce383a00fc00b0f7e007c04a803b016e248c48885c0812b007c045800b0f721f0c01d92b707824b2c6f788a308b5007e00587c10f861efc00f8095068e0afcbd186fd066200ec95b80bb1b2e03c40f580a10da6131c067805d17de2a0c06985410a55028602e88ad0f6e0eec44d85a1014102ee450803b012f018c17940958116002c3dc87c3007637b46f78096803f1f0443b80950f7e1f0c3dc87c10016022c00f88a1014636dc6dc8904814700ec00540958f7e1f0c3dc87c10016022c00f8095007622841858df91bee241204ac7c110ed007e00f8877061600ec95b840f212a0d9c842401f803e00ec95b8f651eaa0d9c79f401f9eee36f421d843d1e820d9c00f8f6a8117002c18187c10f6e025400583030f82375404587b70f721f0c3df82610b8219cc1178e0f06ca37f204ac3c11ba9022e3db800b061a09843e087bf066501f61e187b680ef01dc03e91c706c6413203ec36906ca40ca03bd11920360d9c87c4075aa761b6c515400b80161f043dc87c30f7e43247058e0920c20da41b29009213a01d44ef80b5055200c445587b70a8e20b203ac3c10f6d00c615486db24f1002e3e087b90f861efc00086fd00160a5486090c91c16382485c90a9057e0b141568ed320e201d40248031023e603424f88b48063016423180310c6201f203aced31ec2008c231874b0ea60a943fe406f898601b626e873680d30164421828080c722bc4928caa80171f04000806300164302031c45116ce047c1a38023a1223d840968ed280171edc2288b670f82000400583c1026e01ec1be802280171f043df8b670942012c37e805508c609c432a8637110a00a4005828f10e241c202ad1fd208a0d9c8df404b9e5a3afc1b38f08804700ec4ef882921823d8483886fd153a279200fc3c11146036200ecbc70de61edc0b58343124e03b45be801503e1006e5dc8bd309b22c1a00bc009002e1f7c3da956b16f1005e0048017171655acc1a8c04802f1d3c1f287e10a221842007c00f03fe188a007c24116fd003694a80dc800f43a488982ff21b50006006801b0002001c1bd83a7077219dc1ea87dd0a1a189a003c0010e621c8c397801b001e0034003869f002e)))) (q (q (ReplayFast.packedGroup 6 0x1f0c2278001005a00c41238021054d00c6004855f02d6113c191823f002a1f8c46d80310216057427580fd28da00fa018c44f0fc6010c04c85c5091e09d2016c007079e1efc3f7892d008e009622680238012393c20588910d2a4d645fa94e326c62fb2010c5a70b4608fcb9283fe803f002c3ee8ba9000e0f3c3e080010306035400f95670e99007e0c180d5003e559c61e401f81aa17b43cc85990ed6007c46b892f0c3633e43e5401f830603542f6800f2a89006eae88c3c80171f04003832f0016006c0e58ba880370024412800916061efc3e18007079e05e445280090fba006c9db8c028037002402e855b1dd6106c9b18d1d02d600249db874d17da005403987ee802f002402e801b17a1002e0bc8007079e1efc2ab87dd0016005c0238007079e1efc0bc85570fba002c00b800900ba007c1398c070ede164cabc84e8803f002c00387dd079e1efc0bc8557002e00241f69334802f0174008818b0ea60fb45f08bdd178e2eecbcb8a6e8017001c3ee87bf02f2155c1e7800b0022062c5d4401180ba2f6c699802d1acd002e3e08007065e002c3ee87bf02f2155c1e7805d0012004400b8047003e09cc6038b9d066e4b2200fc009242e23844499395052d005e3e08007065e1efc1e781790016155c3ee80110e7205ac3f7801f113a507c00b401f8f82001c197800b0f7e0f3c0bc85570fba00440c680070f820cbc39c87dd0fde23ac00483cf0f7e1eb4000805d0ea6007c7e38f971fa2198491688fd251e00845cc86a708410086251841d1f96149c234817b17d1007e004800d0952129c255947323f660648ba871d0a4e22e405791ff03464cacb888144801b0034317401187425ffc94e8011002f002407040118ea63ef48b587e923b1002e3df8179002e155c00587c1000e0cbc02e8011036243248548021217214e4023801e80431ce494e83a12e5d007e5ed80131acd00463df8179002e155c00587c1000e0cbc1e787b90f86000402e8f61219242440198367213a42a400890b90a72011c44e8bdb1ace003c0488eae802f002c3e08007065e00048408f61218200cc85483a9002e0b140114017a1523d8405783a9074e0a5416282ad06e63b4c838805928ba01a4499884508aa2014954929e801705e43e08007065e002c00b805d0492093c3e087bf0d3a1f0c1d483a7055a02140c180151dd653b4ad4967d00a9005e0bc87c10f7e1a7472581d303c6012c09687ef0f7e05e43e0869d03c608fc00f87bf02f2155c00383cf00ba00940b58047002e18440779334803f1efc3e081790d3a0e8439c80550fba1efc0bc8557000e0f3c475801f0042014a00fc00902d6042c293850280171f04003832f00ba002c7d1915704aa02bc8ca801f03c63c04018824b00760dec3ee86268077047c3df81790aae1f048ca80012346001c1e79199007603bc00b802480770df41d0912d0e72391c8cf40318f821efc8ca81e31e0205e42ab81c1006600048d18007079e017411f8031233200ec1be83a1225a1ce415085ab008e062201dc7bf02f2155c00383cf004a00242b0403186f6594c11881a102d23fbc14a812100ae01e449f937c803f1efc0bc87c300ba09241278049023e1f048ca9157015e00cc00091a3000e08e400480d7100e211c1d482c5055a3c0446f912c80171f04003832f0f861efc000805d0016007c018824f049205e401d8049802a3baa01dc11f006608e4004916923d6478c05780d7100e4a3c00a94ed23ae183478c91dd02b63c4a018c179000e0f3c3df855700621ce494e85ad013e0c7a018c7bf02f2155c00383cf0002017401d93fb00920134699803117b5013601987c10f7e00040c5875317aa45fc90291fd083a117c20c92030e3a4822024c7bf02f2155c3e09451008f002400383cf179e4edc023403b8f7e05e42ab8007079e1f04000805d007600240b5804923d6475c8f185390c1a2f3ca1d80478fba300a01dc7c10f7e00845ed875323d5008600383cf00ba00ea00fc7c1000e0cbc0058033069205e413083cf0f7e017400f8d970042011c028803b17b601345ee40518f7e05e46cb805d001205ac024804d1736227419b823f0fdd013690b88d710d61d4c1b6404980122e745c48337047e2a6a023c7bf02f2365c00383cf00ba0e840128009008e15842059335111a097c3b74047801201745df8bff07662f3a012c007079e0174012803b831634cc018cd670fba00b60098288804b017401240218f7e05e43e08007065e002c019801f1b2e08e400488271761007e00387c10f721f0c3df800100ba014433e80110492093c00a946880231ce415682c5052a0f3c38d81c10aae0e8494e94ed0cee1154008917f1dea44848bd812d0cb221c2008c49f015e00446d985e3095e077c1a64011825a1f44040400b800e0f3c0bc87c10f7e00047e98f951f9a3ee400881a1052a0b141568eab1f0600b402c88df108a212c44c87ff00163f141d381c10aae065403f40118f821efc7e98fb900023f3402e837306fa3e0c14f868904fa211444c800b1f8a1ce416283a11d560924127821b023e1f1402d8fc902963cea005cf191d56078c16283a8800f008400f800b0f821efc3db803107de2d640038551008e19340ec851f0115001e3df87c30f721f0400f80210002002c01d803116b243841f787b700fa0ee4026840906d2) (q (ReplayFast.packedGroup 6 0x8941278a1f07f200d400f80150e6e1c2c38387d5002e52840a18109003a0b6410c81cd04d209ac4099440803b0f541fc94a100ba48940c988c901a20aaa007c7370a5e007400785430a8a01ba00ec52f041e12042a584dc802f113c1fc805d049e007c29785770b0e08b40de81b70376058400b8759099604e418981fd04c6124200bcc910a5e185c227960b0ab200742e5804506261d5a008c00b000e113c000805d0032081c1fc8017044a093c00f801500210086acb84892622256200fc13d01c603a43aa40158e3a052c50540118ebe08940cb805d143e007401a83f90f4e081c00894a10286005200ec035205a006e1e0832e802b1cdc08f8617002a261ca768da91cfa11942dc401180ba287c1128035032e0fe44d187a7040e1d7c22785770b0e08b40de81612b06004400d8015008653b43aa803708fa029c14a801d23d644f47fa8473094e3ef200ec4871ad1006e01a82af02b1005e00c83f90f4e081c30b800b000e113c9c495e309a6575c2be81bb0e1e1c4c38f871d002e2584112844f00ba1fec1ed8986802f57c408b95a1002e3d5c84381312149006600383d4802f1d7c53c8c9f2de62b1a008d1371fe63ed48ed856d2321003e3ea8a3e801b10c4475400b800e00340d6800a801b002c004805d19b6001c0058225001201aa005cba902d62de402e87b50362001c11283d5089e000402e87e527125f2c1fc889b014a03e4245980b14621bfcb26800b0a5e169c0be8d5707820d4c03384df102a57c421688cf0902324c2ac400b87aa0174052980b09160fe4be5889b01fa06c49c4879b040e113c3af8a4f1286205400585ad030a078c24084850852181c20a400b976a2a3c5d78bab11621d42003c00f17521f74006800900160cc400383cf0f7e1fbc010841111224d6490b8031008d0036003834300171f74006800f00160b7400383cf004e00340078007079e05ac153400d800e0f3c00582dd001e1f74006801900220fb4227801700362f4c5e2834b00460ebc3f788810b4623a44b28c028037001c3ee83cf00160b74007800d0c5200661f6805d178e09b45f0834b00564c0a00bc011001e1f7400383cf001a0fb4005831305ba1efc08080170426006452983ae80330d241a5853f178a071458240118fba001c1e783ff001b001c00583130f7e0044006801906c20e0c1eb4019801606f40088007079e003450083130f7e000400c829511ee23141bd83a9089e07740f4852d0fe2024a00cc00b037a004400383cf001a28041e483dd0fba003c18982dd0f821ee43e187bf0002017400c873709d600745c98ba1172a006c155401d87420b4a00dd7110a0e24bc2db80b080330f7402e8019172a0aac5d08b93005a2c0200cc61705a60b541bd85c100820664646400d800e0f3c005801107920f743ee8617001e0c5c18987c10f721f0c3df87ad0002017425c822b0bc61ef42bc871b0d6a0e0c00c832507420b54029824f032e0274716801f023e16742d7803d001900663df8007079e002c18986b50e3614d4000829511ee324c0f1851880231f740078007079e004400c801b0abe0a54003800b06261efc000805f00760ea200dc7bf0f861ee43e08007079e002c189800f0fba06f400e82050bbe185c3d680010abe48f417b845b0036442c87a9111221a443c12b873b1302213a00dc011000e1f0c3dc83cf0016006400d87dd001e157c3df83130c2e1f040de801d0bbe081417b845b0a7a324c91e8229062e1eb4000805d0ad23b1432e803b308a54ec08f8029009e02b4a37868310821fdc46989030d5247bc2318f1a803b185c11e80b30abe0f2417b85e308b639b474583651c49006e30b85350406067a00cc617000e002c18983cf0f821ee43e187bf00321ad42e3809b0406085a00cc01900221f740078007079e017400d824f07420a5c5ca401b802206f4003800b0626113c000823f0752021c16a40198022001c005831300020a5447b88c503c60ea2008c1bd0fba185c007800700160c4c1e787b90f861efc45482370bbe157c17b845b1d85003e01f8009000e0f3c00787dd01aa006c012801c801f1f740048007079e1efc00880d50bda001c1e78009001e55b2005c00b003200cc063803f0fba001c1e7800f14e20352008c1790316155c008403f8fba060a019c019175100965a694171639006e0c18525003500765ae8d390a4a2f8200cc007079e1efc00480190fba00743f7801f007e2c5c6958025180500b63cc81c50b2a102c83285b70e410076005800701da1f7400483cf00ba0ddc226840b11224d64019801c80331f740b58009000e002c19383cf0f821ee43e187bf089e000401f874d0092012c3f7823f01c603a40768019005a25841d083830f3a23dc5d0404b800e0f3c226802380421efc0119335008d012600383cf00122f4c01083b3178900fe0048007079e18a201dc1d907060df429e402d8c2e14d4016401981da08fc30b83270d6a0064016c203103205040364021800e0f3c00fc00900ba007660393b704e5002e02e87b50fba007c00587c1000e0cbc1e787c30f7e0084016801d001217ec1bb85e90c3a2384449844d081500760b58009002a007457f81c5171900ce2f4962c805b0cbc02e824f0fde00b401281968063157c011402da0023cfc802812d07520b1475a402182d6002400383cf0f82) (ReplayFast.packedGroup 5 0x214c42b929b107a1fdc42c96710dba0cec2fa800902d6007c31f8afe805b005c14a803905c24832015c007003a1d043ae871d0cf241f4251907a8053001c1ea83ab002e0a54006800b005203e41d3907880532254429929b107a23cc42c893904a20cf419d8039001205ac805801f15fe01cc3844027801e00d400b829500220034000905320be418432b8027069200641d583c120a21afc44a885725361fdc42c86df0dba0cf419d8009003e551c46b886b0e9e0db2013c00120be003c01a90610cae004400b8295001a002c003805d0fca0f5437783a7006a4184829805d07566074c0585dd0042414418b82e91e9a04c4011802581120aca011c1672d2e058a010c6bf112a1ed442b929b0fee216436f84fd0679007e02e838f0c21005e010800f003e0044006800b0002017412480172aca0c9c18987392ff202e2010c00f003e0044006800b000e008400c801b806a09941299279003500861ea873906260c9c01a805d075609248548f5720f21fb4851401f80160ea200bc3710d9e005c23340118022003c00583410751007684183691ffd005e0b595d116490056854805d07aa09241d58f57214e41e48528657015e129c1724011801e0c3c1908035001a002c000805d0e3e1cd41a1824d1eae42ac85390a920f2429435e8657094e02bc759400f800e0892006c007044a00d41ea82070022185c005844f00020174009879b143e0fe41d483a70586217c0de826708924f3cc05870b003e0424086836f010a132c156800d0b1a005c007875f032e00844c3851d00ee00542d784a7038d003e01a8001001e10dc0174015800e0f5400983f9040e004400582c3074e4f3c08681bd0752017450f8001044a1124084836f0996185c3cd885f3016113c133801f010a0ab400680150b190036385879b006a001c1ea80010a6a11740cb800f005e19fc006854d09b90056009800707aa004400583a900ba287c0008225074e112410382c3279e0424086836f09961e6c42f870b002e2eb400383d50022002c1d393cf01fa1e6c42f86ff0916081c16183a90f8e2c3ca05801517ee10bcad4401791d610cc21a875f005d0056008800b0752017400383d5143e000411283a70892081c16193cf021204341b780fd089e0fe4133801f0f36217c37f980b091606f41b980350756185c3e3896b132e266410e940b01061d3c5fb800f2381004e003870c8023001c02e87e50016001c000805d00220f541128a1f07f24e2499295e309a615dc2c3870f0e3a086401a805d2152429c84390a520d6195c14f868909221ed439680130f020c4c1c390788023001c29880110016113c000805d07aa))) (q (ReplayFast.packedGroup 4 0x429c83c85b3215500160038005044a00d2002c0050016001c38e80f9074d001600583a70006005c1568011000e113c000805d0fca1cdc3bc87d90e160f540028943019a0ec2002c44f096a19ecbbf826906260e7c0df87ab0bf9000e0018179001e005c008800d0016001c00080050012007400d8a34803b548cbc24009800600040088017000a0b6c020800700ba1f94007800b0ef200241ea8d3d03723242004c035065e49e41ea953b07ee28e2002c00700ba1f94001800f0022003400583a700321e9c1fb981d3016255c457811d000a498493c83170411001601181230049000e0078011001a002c003805d07aa000c18b83c105d21bbc3f283a7303a602c01181190622048c046888e8007001c1ea83ab004e003c01a8017052a0044005805d00061bbc1d3980b0bba0014331800906c640040108ffe801342140109076800b191c8044003800e0f541d58035002e0a54005800100ba000c80490c121020da401c865d21524324906802d0e822104319875d074e234c354867930162ad2001c00707aa0eac0028017052a0024001801d0e821d743af86790a6e0f2c83d40038cc61afc00140058022002c000908f20ea421c1d3837306fa001483440098002002483f802b00510026331800707aa0eac00b8295001a002c35f802d112a) (q (ReplayFast.packedGroup 2 0x1c11280050006005c14a8011000200d419383130012421c85690a7215219647ab90790d7e02bc3f496a72146215c94d87f710b21b7c19e849f094e1574b3490a48013000c1898327000a000400987c9001e1f64004400f800e003400c80030dca004c1898327006a001400580012a261c7400a40099eae) (ReplayFast.packedGroup 0 0x174005800d0492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36261 : (runProg 6 (evenMask 217) (s36261,get4 s36261 0) p36261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h30 h60 h64 h78 h87 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u90 := (R u26 Z1307 26)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s36261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7176 u16 16),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z4478,Z7835,(R u45 Z634 45)⟩,⟨(R Z1621 u96 96),(R Z5181 u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 Z2360 109),(R Z6262 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z166,Z3593,(R Z7328 u16 16),Z166⟩,⟨Z960,Z4742,Z960,Z960⟩,⟨Z1886,(R Z5375 u96 96),Z1886,Z1886⟩,⟨Z2575,(R Z6554 u28 28),Z2575,Z2575⟩⟩,⟨⟨Z315,Z3817,(R Z7448 u28 28),Z315⟩,⟨Z1101,(R Z4905 u78 78),Z1101,Z1101⟩,⟨(R Z2074 u56 56),(R (R Z5576 u23 23) u87 87),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2804,Z6825,Z2804,Z2804⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4135 u23 23) u78 78) u87 87),Z7630,(R u26 Z471 26)⟩,⟨Z1390,(R Z5064 u78 78),Z1390,Z1390⟩,⟨(R u107 Z2236 107),Z5816,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6954,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R Z7217 u28 28),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),Z4550,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R (R Z5224 u23 23) u87 87),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6310 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z188,Z3653,(R (R Z7354 u16 16) u28 28),Z188⟩,⟨Z999,(R (R Z4770 u23 23) u87 87),Z999,Z999⟩,⟨Z1949,(R (R Z5424 u23 23) u87 87),Z1949,Z1949⟩,⟨(R u60 Z2636 60),(R Z6715 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z354,Z3874,Z7497,Z354⟩,⟨(R u94 Z1135 94),Z4935,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u120 Z2091 120),Z5691,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2876 120),Z6867,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4172 u78 78),Z7673,(R u43 Z516 43)⟩,⟨Z1447,(R Z5087 u78 78),Z1447,Z1447⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5972,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 Z3141 109),Z6977,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z7266,(R u65 Z63 65)⟩,⟨Z810,Z4614,Z810,Z810⟩,⟨Z1782,Z5267,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3713,(R Z7388 u16 16),(R u65 Z237 65)⟩,⟨Z1027,(R (R Z4815 u23 23) u87 87),Z1027,Z1027⟩,⟨Z1991,(R (R Z5530 u23 23) u87 87),Z1991,Z1991⟩,⟨(R u49 Z2694 49),Z6762,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z383,(R (R Z3996 u23 23) u87 87),Z7547,Z383⟩,⟨(R u120 Z1240 120),(R (R Z4978 u23 23) u87 87),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2192,Z5730,Z2192,Z2192⟩,⟨(R u113 Z2928 113),Z6902,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R (R Z4316 u23 23) u87 87),Z7721,Z565⟩,⟨(R u94 Z1497 94),(R Z5133 u78 78),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2310 45),Z6050,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u94 Z3199 94) 128),Z7013,(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R Z7303 u16 16),(R u65 Z118 65)⟩,⟨Z883,Z4687,Z883,Z883⟩,⟨Z1850,Z5306,Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z6466,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z273,Z3764,Z7421,Z273⟩,⟨(R Z1064 u23 23),(R Z4863 u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2043,(R (R Z5551 u23 23) u87 87),Z2043,Z2043⟩,⟨(R Z2758 u56 56),Z6788,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z402,(R Z4082 u96 96),(R Z7589 u28 28),Z402⟩,⟨Z1306,Z5023,Z1306,Z1306⟩,⟨(R u43 Z2214 43),(R Z5769 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6928 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z607,(R (R Z4389 u23 23) u87 87),(R Z7757 u28 28),Z607⟩,⟨Z1575,(R (R Z5156 u78 78) u96 96),Z1575,Z1575⟩,⟨(R u109 Z2327 109),Z6186,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),(R (R Z7058 u16 16) u28 28),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R Z7184 u16 16),(R u1 Z18 1)⟩,⟨(R u109 Z663 109),Z4492,Z7849,(R u109 Z663 109)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5192 u78 78),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z174,Z3614,(R Z7335 u16 16),Z174⟩,⟨Z982,Z4750,Z982,Z982⟩,⟨Z1890,(R Z5381 u96 96),Z1890,Z1890⟩,⟨(R u49 Z2579 49),Z6612,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z3830,Z7462,Z328⟩,⟨Z1108,(R (R Z4911 u78 78) u96 96),Z1108,Z1108⟩,⟨Z2079,(R Z5653 u96 96),Z2079,Z2079⟩,⟨(R u120 Z2816 120),Z6835,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4146 u78 78),Z7640,(R u26 Z476 26)⟩,⟨Z1395,(R Z5068 u78 78),Z1395,Z1395⟩,⟨(R u107 Z2240 107),Z5837,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z6960,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z7234,Z35⟩,⟨Z752,(R Z4558 u96 96),Z752,Z752⟩,⟨Z1769,(R (R Z5228 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u128 Z2481 128),Z6326,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z192,Z3675,(R (R Z7358 u16 16) u28 28),Z192⟩,⟨Z1008,Z4779,Z1008,Z1008⟩,⟨Z1962,(R (R Z5430 u23 23) u87 87),Z1962,Z1962⟩,⟨(R Z2651 u56 56),Z6725,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z360,Z3879,Z7504,Z360⟩,⟨(R u94 Z1139 94),(R (R Z4952 u23 23) u87 87),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u120 Z2095 120),Z5700,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6872,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4188 u78 78),Z7685,(R u43 Z525 43)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2273 107),(R Z5990 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),Z6986,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,Z7279,(R u65 Z67 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4624,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u107 Z1818 107),(R Z5272 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R Z6410 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,Z3719,(R Z7393 u16 16),Z249⟩,⟨Z1031,(R (R Z4821 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1995,(R (R Z5535 u23 23) u87 87),Z1995,Z1995⟩,⟨(R u113 Z2714 113),(R Z6767 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z387,(R Z4012 u96 96),Z7562,Z387⟩,⟨Z1254,Z5000,Z1254,Z1254⟩,⟨Z2197,(R Z5753 u96 96),Z2197,Z2197⟩,⟨Z2946,Z6910,Z2946,Z2946⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4373 u23 23) u87 87),(R Z7741 u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1503,(R Z5139 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2314 109),Z6074,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z7023,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,(R Z7308 u16 16),(R u65 Z128 65)⟩,⟨Z921,Z4703,Z921,Z921⟩,⟨Z1859,(R (R (R Z5330 u23 23) u87 87) u96 96),Z1859,Z1859⟩,⟨(R u49 Z2532 49),(R Z6494 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3771,Z7427,Z285⟩,⟨Z1076,Z4874,Z1076,Z1076⟩,⟨Z2048,(R (R Z5558 u23 23) u87 87),Z2048,Z2048⟩,⟨(R u120 Z2764 120),(R Z6796 u28 28),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z406,Z4102,(R Z7593 u28 28),Z406⟩,⟨(R u26 Z1327 26),Z5031,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2223 43),(R Z5777 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z6934,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z611,(R (R Z4400 u23 23) u87 87),(R Z7763 u28 28),Z611⟩,⟨Z1582,(R Z5160 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2331 45),Z6218,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z7097 u28 28),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,Z7190,(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4510,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5198 u96 96),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6296,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z178,Z3618,(R Z7339 u16 16),Z178⟩,⟨Z986,(R Z4757 u78 78),Z986,Z986⟩,⟨(R u109 Z1918 109),Z5407,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),Z6646,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3860,Z7466,Z335⟩,⟨Z1124,(R Z4915 u78 78),Z1124,Z1124⟩,⟨(R u120 Z2083 120),(R Z5664 u96 96),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2839 u87 87),(R Z6843 u28 28),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z500,(R Z4154 u78 78),(R Z7646 u28 28),Z500⟩,⟨Z1403,(R Z5076 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2244 43),Z5856,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3113 45),Z6965,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7242,(R u1 Z39 1)⟩,⟨Z758,(R Z4570 u96 96),Z758,Z758⟩,⟨Z1774,(R (R Z5234 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u49 Z2492 49),Z6334,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R Z7373 u16 16),(R u1 Z206 1)⟩,⟨Z1019,(R Z4789 u96 96),Z1019,Z1019⟩,⟨Z1973,Z5502,Z1973,Z1973⟩,⟨(R u120 Z2666 120),Z6736,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z369,Z3883,(R Z7512 u28 28),Z369⟩,⟨Z1201,(R (R Z4967 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5709 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u120 Z2884 120) 128),(R Z6885 u16 16),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4252,(R Z7692 u28 28),(R u107 Z545 107)⟩,⟨(R Z1488 u30 30),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2298 45),Z6014,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6993 u28 28),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R Z7294 u16 16),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4642,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),Z5278,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2519 113),Z6434,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z262,Z3739,Z7406,Z262⟩,⟨Z1036,Z4847,Z1036,Z1036⟩,⟨Z2020,(R (R Z5541 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u113 Z2725 113),(R Z6774 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,(R Z4050 u78 78),Z7570,Z392⟩,⟨Z1292,Z5010,Z1292,Z1292⟩,⟨Z2201,(R Z5759 u96 96),Z2201,Z2201⟩,⟨(R u60 (R u26 Z2961 26) 60),(R Z6919 u16 16),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨Z596,(R (R Z4378 u23 23) u87 87),(R Z7746 u28 28),Z596⟩,⟨(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),(R Z5143 u78 78),(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96)⟩,⟨(R u109 Z2319 109),Z6088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3236 u64 64),Z7029,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3570,(R Z7316 u16 16),Z158⟩,⟨(R Z931 u90 90),Z4732,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1873,(R (R Z5338 u23 23) u87 87),Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z6510,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3794,Z7432,(R Z294 u78 78)⟩,⟨(R Z1090 u87 87),Z4882,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2053,(R (R Z5564 u23 23) u87 87),Z2053,Z2053⟩,⟨(R u120 Z2773 120),(R Z6808 u28 28),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4118,Z7613,(R u65 Z440 65)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z5046,(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u107 Z2227 107),(R Z5788 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),Z6939,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z615,(R (R Z4414 u23 23) u87 87),Z7806,Z615⟩,⟨Z1591,(R Z5167 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2335 45),(R Z6240 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3324,Z7125,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,Z7196,(R u65 Z26 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4532,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5208 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6304,Z2435,Z2435⟩⟩,⟨⟨Z184,Z3633,(R Z7345 u16 16),Z184⟩,⟨Z992,(R Z4761 u78 78),Z992,Z992⟩,⟨(R u109 Z1931 109),(R (R Z5420 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),Z6682,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3864,Z7484,(R Z350 u87 87)⟩,⟨(R u94 Z1130 94),(R (R Z4923 u23 23) u87 87),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u120 Z2087 120),(R Z5670 u96 96),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2872 120),Z6857,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4163 u78 78),Z7663,(R Z509 u90 90)⟩,⟨Z1409,(R Z5080 u78 78),Z1409,Z1409⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5954,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u45 Z3121 45),Z6971,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R Z7251 u28 28),(R u1 Z43 1)⟩,⟨Z774,Z4592,Z774,Z774⟩,⟨Z1778,Z5256,Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6344,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R Z7379 u16 16),(R u65 Z227 65)⟩,⟨Z1023,Z4798,Z1023,Z1023⟩,⟨Z1982,(R (R Z5524 u23 23) u87 87),Z1982,Z1982⟩,⟨(R Z2678 u124 124),Z6753,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z377 u16 16),Z3976,(R Z7526 u28 28),(R Z377 u16 16)⟩,⟨(R Z1222 u23 23),(R (R Z4972 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2175,(R Z5716 u96 96),Z2175,Z2175⟩,⟨Z2893,Z6895,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z554 107),Z4306,Z7706,(R u107 Z554 107)⟩,⟨(R u94 Z1493 94),(R Z5127 u78 78),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2306 45),(R Z6040 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u94 Z3188 94) 128),(R Z6997 u28 28),(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R Z7299 u16 16),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4673,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1840,Z5290,Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6450,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z269,Z3760,Z7415,Z269⟩,⟨Z1040,Z4857,Z1040,Z1040⟩,⟨Z2034,(R (R (R Z5545 u23 23) u87 87) u96 96),Z2034,Z2034⟩,⟨Z2754,Z6781,Z2754,Z2754⟩⟩,⟨⟨Z396,Z4074,Z7576,Z396⟩,⟨(R Z1301 u90 90),(R Z5015 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2205,(R Z5763 u96 96),Z2205,Z2205⟩,⟨Z2989,(R Z6924 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z603,(R (R (R Z4384 u23 23) u87 87) u96 96),(R Z7752 u28 28),Z603⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),(R (R Z5150 u78 78) u96 96),(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u109 Z2323 109),(R Z6172 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3246 128),(R Z7053 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z162,Z3578,(R (R Z7322 u16 16) u28 28),Z162⟩,⟨Z936,(R (R Z4737 u23 23) u87 87),Z936,Z936⟩,⟨Z1879,(R Z5363 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R Z6540 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3810,Z7440,(R Z298 u78 78)⟩,⟨Z1095,Z4896,Z1095,Z1095⟩,⟨Z2060,(R (R Z5570 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2777,(R Z6819 u28 28),Z2777,Z2777⟩⟩,⟨⟨Z459,(R Z4124 u78 78),Z7621,Z459⟩,⟨(R Z1385 u28 28),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2232 107),Z5802,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),Z6946,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4418 u23 23) u87 87),Z7820,(R u45 Z622 45)⟩,⟨Z1614,(R Z5173 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2339 45),(R Z6248 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z7161,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R Z7177 u16 16),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z4482,Z7838,(R u109 Z657 109)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5182 u78 78),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u109 Z2361 109),(R Z6264 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z167,Z3608,(R Z7330 u16 16),Z167⟩,⟨Z970,Z4743,Z970,Z970⟩,⟨Z1887,(R Z5376 u96 96),Z1887,Z1887⟩,⟨(R u49 Z2576 49),(R Z6556 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z318,Z3818,(R Z7449 u28 28),Z318⟩,⟨Z1102,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1102,Z1102⟩,⟨(R Z2075 u56 56),(R (R Z5579 u23 23) u87 87),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6829 u28 28),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z472,(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7633 u28 28),Z472⟩,⟨Z1391,(R Z5065 u78 78),Z1391,Z1391⟩,⟨(R u107 Z2237 107),Z5821,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z6955,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z7223,(R u65 Z31 65)⟩,⟨(R Z748 u16 16),Z4552,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R (R (R Z5225 u23 23) u87 87) u96 96),Z1755,Z1755⟩,⟨(R u128 Z2475 128),(R Z6312 u28 28),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z189,Z3654,(R (R Z7355 u16 16) u28 28),Z189⟩,⟨Z1001,Z4772,Z1001,Z1001⟩,⟨Z1955,(R (R Z5425 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u60 Z2637 60),Z6718,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z356,Z3875,Z7499,Z356⟩,⟨(R u94 Z1136 94),Z4936,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u120 Z2092 120),Z5693,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6869,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4182 u78 78),Z7678,(R u43 Z519 43)⟩,⟨(R (R Z1460 u90 90) u96 96),(R (R (R Z5088 u23 23) u78 78) u87 87),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2269 107),Z5976,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),Z6978,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z7270,(R u65 Z64 65)⟩,⟨Z812,Z4615,Z812,Z812⟩,⟨Z1784,(R Z5268 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3715,(R Z7389 u16 16),(R u65 Z239 65)⟩,⟨Z1028,(R (R (R Z4816 u23 23) u87 87) u96 96),Z1028,Z1028⟩,⟨Z1992,(R (R Z5531 u23 23) u87 87),Z1992,Z1992⟩,⟨(R u113 Z2708 113),(R Z6764 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z384,Z4004,Z7550,Z384⟩,⟨(R u120 Z1243 120),(R Z4992 u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2193,Z5738,Z2193,Z2193⟩,⟨(R u113 Z2934 113),Z6904,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4324,Z7724,(R (R Z586 u16 16) u28 28)⟩,⟨(R u94 Z1498 94),(R Z5136 u78 78),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2311 45),Z6052,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R u94 Z3200 94) 128),Z7017,(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3555,(R Z7304 u16 16),(R u65 Z125 65)⟩,⟨(R u26 Z894 26),Z4692,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1853,Z5312,Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z6476,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z276,Z3765,Z7423,Z276⟩,⟨(R Z1065 u23 23),(R Z4866 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2044,(R (R Z5553 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2759,Z6791,Z2759,Z2759⟩⟩,⟨⟨Z403,(R Z4084 u96 96),(R Z7590 u28 28),Z403⟩,⟨(R u26 Z1315 26),Z5027,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2217 43),(R Z5772 u96 96),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2997 u90 90),(R Z6929 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z608,(R (R Z4391 u23 23) u87 87),(R Z7759 u28 28),Z608⟩,⟨Z1576,(R Z5157 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2328 109),(R Z6194 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z7062 u16 16),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R Z7185 u16 16),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),Z4494,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5194 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6280 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z175,Z3615,(R Z7336 u16 16),Z175⟩,⟨(R Z983 u87 87),(R Z4751 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1892 45),Z5384,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z6622,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z330,Z3854,Z7463,Z330⟩,⟨Z1111,(R Z4912 u78 78),Z1111,Z1111⟩,⟨Z2080,Z5658,Z2080,Z2080⟩,⟨(R u120 Z2818 120),Z6837,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4148 u78 78),Z7641,(R u26 Z478 26)⟩,⟨Z1397,(R Z5071 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2241 107),Z5841,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,(R Z6961 u28 28),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,Z7236,(R u1 Z36 1)⟩,⟨Z753,(R Z4560 u96 96),Z753,Z753⟩,⟨Z1770,(R (R Z5229 u23 23) u87 87),Z1770,Z1770⟩,⟨Z2483,Z6328,Z2483,Z2483⟩⟩,⟨⟨Z193,Z3680,(R (R Z7359 u16 16) u28 28),Z193⟩,⟨Z1016,Z4782,Z1016,Z1016⟩,⟨Z1963,Z5473,Z1963,Z1963⟩,⟨(R u120 Z2660 120),Z6727,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z363,Z3880,Z7507,Z363⟩,⟨Z1140,Z4955,Z1140,Z1140⟩,⟨Z2102,Z5701,Z2102,Z2102⟩,⟨(R u128 (R u120 Z2881 120) 128),Z6876,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4198 u23 23) u87 87),(R Z7689 u28 28),(R u43 Z530 43)⟩,⟨Z1466,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1466,Z1466⟩,⟨(R u107 Z2275 107),(R Z5992 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3151 109),Z6987,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,Z7281,(R u65 Z68 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4626,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u107 Z1819 107),(R Z5275 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),Z6422,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z251,Z3722,Z7398,Z251⟩,⟨Z1032,(R (R Z4824 u23 23) u87 87),Z1032,Z1032⟩,⟨Z2006,(R (R Z5536 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R (R Z6769 u16 16) u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z388,Z4032,Z7564,Z388⟩,⟨(R u26 Z1255 26),Z5001,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2198,(R Z5754 u96 96),Z2198,Z2198⟩,⟨(R u60 (R u26 Z2950 26) 60),Z6913,(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z592,(R (R Z4375 u23 23) u87 87),(R Z7742 u28 28),Z592⟩,⟨Z1505,(R Z5140 u78 78),Z1505,Z1505⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3232 u64 64),Z7025,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R (R Z7310 u16 16) u28 28),(R u65 Z130 65)⟩,⟨Z922,Z4704,Z922,Z922⟩,⟨Z1861,(R (R Z5333 u23 23) u87 87),Z1861,Z1861⟩,⟨(R u113 Z2549 113),(R Z6496 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z3773,Z7428,Z286⟩,⟨Z1077,Z4875,Z1077,Z1077⟩,⟨Z2049,(R (R Z5559 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2768,Z6800,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z414 1),Z4104,(R Z7595 u28 28),(R u1 Z414 1)⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),Z5034,(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u43 Z2224 43),(R Z5778 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6935,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z612,(R (R Z4402 u23 23) u87 87),(R Z7764 u28 28),Z612⟩,⟨Z1584,(R Z5163 u78 78),Z1584,Z1584⟩,⟨(R u45 Z2332 45),Z6226,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,(R Z7108 u28 28),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R Z7192 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4514 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5202,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6298,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z179,Z3619,(R Z7340 u16 16),Z179⟩,⟨(R Z988 u87 87),(R (R Z4758 u78 78) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1924 109),Z5411,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3861,Z7470,(R Z347 u87 87)⟩,⟨(R u94 Z1126 94),(R Z4916 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2084,(R Z5665 u96 96),Z2084,Z2084⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z6844 u28 28),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4158 u78 78),(R Z7647 u28 28),(R (R Z506 u78 78) u90 90)⟩,⟨Z1404,(R Z5077 u78 78),Z1404,Z1404⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5862,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u45 Z3115 45),Z6966,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7244,(R u1 Z40 1)⟩,⟨Z764,(R Z4572 u96 96),Z764,Z764⟩,⟨Z1775,Z5247,Z1775,Z1775⟩,⟨(R u49 Z2495 49),Z6336,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R Z7374 u16 16),(R u65 Z221 65)⟩,⟨Z1020,Z4791,Z1020,Z1020⟩,⟨Z1975,(R (R Z5521 u23 23) u87 87),Z1975,Z1975⟩,⟨(R u120 Z2667 120),Z6742,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z372,Z3884,Z7517,Z372⟩,⟨Z1212,(R (R Z4968 u23 23) u87 87),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5711 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 Z2885 120),Z6889,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4266,(R Z7693 u28 28),(R u107 Z547 107)⟩,⟨(R Z1489 u30 30),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2299 45),Z6016,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6994 u28 28),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3521,(R Z7295 u16 16),Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z4644,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,Z5279,Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6436,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3756,Z7411,Z263⟩,⟨Z1037,Z4848,Z1037,Z1037⟩,⟨Z2021,(R (R (R Z5542 u23 23) u87 87) u96 96),Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R Z6775 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z393,(R Z4052 u78 78),Z7571,Z393⟩,⟨Z1293,Z5011,Z1293,Z1293⟩,⟨Z2202,(R Z5760 u96 96),Z2202,Z2202⟩,⟨(R u60 (R u26 Z2962 26) 60),(R Z6920 u16 16),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨Z597,(R (R Z4379 u23 23) u87 87),(R Z7748 u28 28),Z597⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u96 96),(R Z5147 u78 78),(R (R u94 (R Z1567 u90 90) 94) u96 96),(R (R u94 (R Z1567 u90 90) 94) u96 96)⟩,⟨(R u109 Z2320 109),Z6094,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3241 128),Z7032,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨Z159,Z3572,(R Z7318 u16 16),Z159⟩,⟨Z932,(R Z4733 u78 78),Z932,Z932⟩,⟨Z1875,(R (R Z5339 u23 23) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z6514,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3795,(R Z7434 u28 28),(R Z295 u78 78)⟩,⟨(R Z1091 u87 87),Z4887,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2054,(R (R Z5565 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u120 Z2774 120),Z6812,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4119,Z7614,(R u65 Z446 65)⟩,⟨Z1360,Z5050,Z1360,Z1360⟩,⟨(R u107 Z2228 107),Z5790,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),Z6940,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z616,(R (R Z4415 u23 23) u87 87),Z7809,Z616⟩,⟨(R Z1598 u23 23),(R Z5170 u78 78),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 Z2336 45),(R Z6242 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,(R Z7131 u28 28),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,Z7198,(R u65 Z27 65)⟩,⟨Z724,Z4534,Z724,Z724⟩,⟨Z1731,Z5210,Z1731,Z1731⟩,⟨(R Z2457 u16 16),Z6306,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z185,Z3635,(R Z7347 u16 16),Z185⟩,⟨Z993,(R Z4763 u78 78),Z993,Z993⟩,⟨(R u109 Z1936 109),(R (R (R Z5421 u23 23) u87 87) u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2617 113),Z6684,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3866,Z7489,(R Z351 u87 87)⟩,⟨(R u94 Z1132 94),Z4926,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2088,(R Z5671 u96 96),Z2088,Z2088⟩,⟨(R u120 Z2873 120),Z6859,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4166 u78 78),Z7667,(R (R Z510 u78 78) u90 90)⟩,⟨Z1410,(R Z5082 u78 78),Z1410,Z1410⟩,⟨(R u43 Z2249 43),Z5956,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3134 109),(R Z6972 u28 28),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R Z7253 u28 28),(R u1 Z44 1)⟩,⟨Z775,Z4596,Z775,Z775⟩,⟨Z1779,Z5257,Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3708,(R Z7383 u16 16),(R u65 Z231 65)⟩,⟨Z1024,(R (R Z4799 u23 23) u87 87),Z1024,Z1024⟩,⟨Z1986,(R (R Z5525 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2681,(R Z6754 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z380,(R Z3980 u78 78),(R Z7527 u28 28),Z380⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z4973 u23 23) u87 87),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2176,Z5720,Z2176,Z2176⟩,⟨(R u49 Z2902 49),Z6897,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4310,Z7707,(R u107 Z556 107)⟩,⟨(R u94 Z1494 94),(R (R Z5128 u78 78) u96 96),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2307 45),Z6042,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u94 Z3191 94),(R Z6998 u28 28),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,(R Z7300 u16 16),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4675,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1843,Z5296,Z1843,Z1843⟩,⟨(R u49 Z2525 49),(R Z6454 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z270,Z3761,Z7416,Z270⟩,⟨Z1041,(R Z4859 u96 96),Z1041,Z1041⟩,⟨Z2035,(R (R (R Z5546 u23 23) u87 87) u96 96),Z2035,Z2035⟩,⟨(R Z2755 u56 56),Z6782,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z397,Z4076,(R Z7578 u28 28),Z397⟩,⟨(R Z1302 u90 90),(R Z5016 u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2206,(R Z5766 u96 96),Z2206,Z2206⟩,⟨(R Z2993 u124 124),(R Z6925 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z604,(R (R Z4385 u23 23) u87 87),(R Z7754 u28 28),Z604⟩,⟨(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),(R (R Z5151 u78 78) u96 96),(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96)⟩,⟨(R u109 Z2324 109),Z6174,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,(R Z7055 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z163,Z3579,(R Z7325 u16 16),Z163⟩,⟨(R Z957 u23 23),Z4739,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1883,Z5372,Z1883,Z1883⟩,⟨(R u113 Z2557 113),(R Z6542 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3811,(R Z7445 u28 28),(R Z299 u78 78)⟩,⟨Z1096,Z4897,Z1096,Z1096⟩,⟨Z2062,(R (R Z5571 u23 23) u87 87),Z2062,Z2062⟩,⟨Z2780,Z6821,Z2780,Z2780⟩⟩,⟨⟨(R u26 Z462 26),(R Z4128 u78 78),Z7623,(R u26 Z462 26)⟩,⟨Z1387,(R Z5061 u78 78),Z1387,Z1387⟩,⟨(R u107 Z2233 107),Z5805,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),Z6947,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4419 u23 23) u87 87),Z7821,(R u45 Z625 45)⟩,⟨Z1617,(R Z5176 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2356 109),(R Z6250 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,Z7170,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R (R Z7178 u16 16) u28 28),(R u1 Z8 1)⟩,⟨(R u109 Z659 109),Z4484,Z7844,(R u109 Z659 109)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5185 u78 78),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u109 Z2363 109),(R Z6266 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z172,Z3609,(R Z7332 u16 16),Z172⟩,⟨Z971,Z4746,Z971,Z971⟩,⟨Z1888,(R Z5377 u96 96),Z1888,Z1888⟩,⟨(R u49 Z2577 49),(R Z6562 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3821,(R Z7450 u28 28),(R Z321 u23 23)⟩,⟨Z1105,(R Z4909 u78 78),Z1105,Z1105⟩,⟨Z2077,(R (R Z5580 u23 23) u87 87),Z2077,Z2077⟩,⟨(R (R Z2810 u23 23) u56 56),Z6833,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4142 u78 78),Z7638,(R u26 Z473 26)⟩,⟨Z1393,(R Z5066 u78 78),Z1393,Z1393⟩,⟨(R u107 Z2238 107),Z5830,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z6957,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,Z7227,(R u65 Z32 65)⟩,⟨(R Z749 u16 16),(R Z4554 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R (R Z5226 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u128 Z2477 128),Z6318,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z190,Z3656,(R (R Z7356 u16 16) u28 28),Z190⟩,⟨Z1002,Z4773,Z1002,Z1002⟩,⟨Z1956,(R (R Z5426 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u60 Z2642 60),Z6719,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z357,Z3876,Z7501,Z357⟩,⟨Z1137,(R Z4942 u96 96),Z1137,Z1137⟩,⟨Z2093,Z5696,Z2093,Z2093⟩,⟨(R u120 Z2878 120),Z6870,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4184 u78 78),Z7680,(R u43 Z521 43)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z5103 u23 23) u78 78) u87 87),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2270 107),Z5978,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),Z6980,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7274,(R u65 Z65 65)⟩,⟨Z821,Z4618,Z821,Z821⟩,⟨(R u43 Z1789 43),(R Z5269 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z6402,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3716,(R Z7390 u16 16),Z244⟩,⟨Z1029,(R (R Z4819 u23 23) u87 87),Z1029,Z1029⟩,⟨Z1993,(R (R (R Z5532 u23 23) u87 87) u96 96),Z1993,Z1993⟩,⟨(R u113 Z2712 113),(R Z6765 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z385,Z4008,Z7552,Z385⟩,⟨(R u120 Z1246 120),Z4993,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2195,Z5746,Z2195,Z2195⟩,⟨(R u113 Z2937 113),Z6905,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4338,Z7725,(R (R Z588 u16 16) u28 28)⟩,⟨(R u94 Z1499 94),(R Z5137 u78 78),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2312 45),Z6058,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u94 Z3202 94),Z7018,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R Z7305 u16 16),(R u65 Z126 65)⟩,⟨(R u26 Z897 26),Z4701,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z1856,(R (R Z5313 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z6478,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,Z3767,(R Z7424 u28 28),Z277⟩,⟨Z1067,(R Z4867 u96 96),Z1067,Z1067⟩,⟨Z2046,(R (R Z5554 u23 23) u87 87),Z2046,Z2046⟩,⟨(R Z2760 u56 56),Z6794,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z404,Z4092,(R Z7591 u28 28),Z404⟩,⟨(R u26 Z1316 26),Z5028,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2221 43),(R Z5773 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z6930 u16 16),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨Z609,(R (R Z4392 u23 23) u87 87),(R Z7760 u28 28),Z609⟩,⟨Z1578,(R Z5158 u78 78),Z1578,Z1578⟩,⟨Z2329,Z6206,Z2329,Z2329⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7064 u16 16),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,(R Z7186 u16 16),(R u65 Z20 65)⟩,⟨(R Z665 u78 78),Z4496,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5196,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6286 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z176,Z3616,(R Z7337 u16 16),Z176⟩,⟨(R Z984 u87 87),(R Z4752 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 Z1904 45),Z5391,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),Z6630,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z3858,Z7464,Z331⟩,⟨Z1114,(R Z4913 u78 78),Z1114,Z1114⟩,⟨(R u120 Z2081 120),Z5662,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2819 120),(R Z6840 u28 28),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u26 Z479 26),(R (R Z4150 u78 78) u96 96),(R Z7644 u28 28),(R u26 Z479 26)⟩,⟨Z1399,(R Z5072 u78 78),Z1399,Z1399⟩,⟨Z2242,Z5852,Z2242,Z2242⟩,⟨(R u45 Z3108 45),Z6963,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R Z7238 u28 28),(R u1 Z37 1)⟩,⟨Z755,(R Z4562 u96 96),Z755,Z755⟩,⟨Z1771,(R (R Z5230 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2490 49),Z6330,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R (R Z7360 u16 16) u28 28),(R u1 Z195 1)⟩,⟨Z1017,Z4783,Z1017,Z1017⟩,⟨Z1965,Z5475,Z1965,Z1965⟩,⟨(R u120 Z2661 120),Z6729,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z365,Z3881,Z7508,Z365⟩,⟨(R u94 Z1141 94),Z4961,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5707,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 Z2882 120),Z6879,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4200 u23 23) u87 87),(R Z7690 u28 28),(R u43 Z531 43)⟩,⟨Z1477,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1477,Z1477⟩,⟨(R u107 Z2277 107),Z6010,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3158,Z6988,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,Z7288,(R u65 Z69 65)⟩,⟨(R Z828 u96 96),Z4628,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u107 Z1827 107),(R Z5276 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),Z6426,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z256,Z3733,Z7399,Z256⟩,⟨Z1033,(R (R Z4825 u23 23) u87 87),Z1033,Z1033⟩,⟨Z2017,(R (R Z5537 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u113 Z2719 113),(R Z6771 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z390,Z4044,Z7567,Z390⟩,⟨(R u26 Z1258 26),(R Z5002 u96 96),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2199,(R Z5755 u96 96),Z2199,Z2199⟩,⟨(R u60 Z2958 60),(R Z6917 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z593,(R (R Z4376 u23 23) u87 87),(R Z7743 u28 28),Z593⟩,⟨Z1518,(R Z5141 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2316 109),Z6082,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),Z7027,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3566,(R Z7312 u16 16),Z139⟩,⟨Z925,Z4706,Z925,Z925⟩,⟨Z1862,(R (R Z5334 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6502,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z289,Z3774,Z7429,Z289⟩,⟨Z1078,Z4878,Z1078,Z1078⟩,⟨Z2050,(R (R Z5560 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u120 Z2771 120),Z6801,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4114,Z7608,(R u65 Z434 65)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5042,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u43 Z2225 43),(R Z5781 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z6936 u28 28),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z613,(R (R Z4404 u23 23) u87 87),(R Z7766 u28 28),Z613⟩,⟨Z1585,(R Z5164 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2333 45),(R Z6234 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z7112,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,Z7194,(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4520,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5203,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6300,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z180,Z3620,(R Z7341 u16 16),Z180⟩,⟨Z989,(R Z4759 u78 78),Z989,Z989⟩,⟨(R u109 Z1925 109),Z5417,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z6666,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z348,Z3862,Z7475,Z348⟩,⟨Z1127,(R Z4919 u78 78),Z1127,Z1127⟩,⟨(R u120 Z2085 120),(R Z5666 u96 96),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2869 120),(R Z6845 u28 28),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4160 u78 78),(R Z7648 u28 28),(R Z507 u78 78)⟩,⟨Z1407,(R (R Z5078 u78 78) u96 96),Z1407,Z1407⟩,⟨(R u43 Z2246 43),Z5868,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3117 45),Z6967,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R Z7249 u28 28),(R u1 Z41 1)⟩,⟨Z772,(R Z4584 u96 96),Z772,Z772⟩,⟨Z1776,(R Z5248 u96 96),Z1776,Z1776⟩,⟨(R u49 Z2505 49),Z6338,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3690,(R Z7375 u16 16),(R u65 Z225 65)⟩,⟨Z1021,Z4792,Z1021,Z1021⟩,⟨Z1976,(R (R (R Z5522 u23 23) u87 87) u96 96),Z1976,Z1976⟩,⟨Z2670,(R Z6748 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R Z374 u16 16),Z3885,Z7519,(R Z374 u16 16)⟩,⟨Z1215,(R (R (R Z4969 u23 23) u87 87) u96 96),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5712 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u120 Z2886 120) 128),Z6890,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4274 u96 96),(R Z7694 u28 28),(R u107 Z548 107)⟩,⟨(R Z1490 u30 30),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2300 45),Z6034,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6995 u28 28),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7296 u16 16),Z88⟩,⟨(R u49 (R u1 Z849 1) 49),Z4646,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,Z5284,Z1837,Z1837⟩,⟨Z2522,Z6438,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3758,Z7412,Z267⟩,⟨Z1038,(R Z4849 u96 96),Z1038,Z1038⟩,⟨Z2022,(R (R (R Z5543 u23 23) u87 87) u96 96),Z2022,Z2022⟩,⟨Z2731,(R Z6777 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z394,Z4056,Z7573,Z394⟩,⟨Z1296,(R Z5012 u96 96),Z1296,Z1296⟩,⟨Z2203,(R Z5761 u96 96),Z2203,Z2203⟩,⟨(R u26 Z2965 26),(R Z6921 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z599,(R (R Z4380 u23 23) u87 87),(R Z7749 u28 28),Z599⟩,⟨(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),(R (R Z5148 u78 78) u96 96),(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96)⟩,⟨(R u109 Z2321 109),Z6118,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3242 128),Z7034,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z160,Z3574,(R Z7320 u16 16),Z160⟩,⟨(R Z933 u90 90),Z4734,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1876,(R Z5353 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2554 113),Z6516,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z3799,Z7436,Z296⟩,⟨Z1093,Z4888,Z1093,Z1093⟩,⟨Z2056,(R (R Z5566 u23 23) u87 87),Z2056,Z2056⟩,⟨(R u120 Z2775 120),Z6814,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4120,Z7616,(R u65 Z449 65)⟩,⟨Z1371,Z5056,Z1371,Z1371⟩,⟨(R u107 Z2229 107),Z5794,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),Z6942,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z617,(R (R Z4416 u23 23) u87 87),Z7810,Z617⟩,⟨Z1610,(R Z5171 u78 78),Z1610,Z1610⟩,⟨(R u45 Z2337 45),(R Z6244 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,(R Z7135 u28 28),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,(R Z7205 u28 28),(R u65 Z28 65)⟩,⟨Z741,Z4536,Z741,Z741⟩,⟨Z1742,Z5216,Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),Z6308,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3639,(R Z7349 u16 16),Z186⟩,⟨Z995,(R Z4766 u78 78),Z995,Z995⟩,⟨Z1939,(R (R Z5422 u23 23) u87 87),Z1939,Z1939⟩,⟨Z2626,Z6694,Z2626,Z2626⟩⟩,⟨⟨(R Z352 u87 87),Z3868,Z7490,(R Z352 u87 87)⟩,⟨Z1133,(R Z4927 u96 96),Z1133,Z1133⟩,⟨(R u120 Z2089 120),Z5682,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6860,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4168 u78 78),Z7668,(R (R Z511 u78 78) u90 90)⟩,⟨Z1411,(R Z5083 u78 78),Z1411,Z1411⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z5968 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3137 109),Z6975,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R Z7254 u28 28),(R u1 Z45 1)⟩,⟨Z776,Z4598,Z776,Z776⟩,⟨Z1780,(R Z5258 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6356,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R Z7384 u16 16),(R u65 Z232 65)⟩,⟨Z1025,Z4805,Z1025,Z1025⟩,⟨Z1987,(R (R Z5526 u23 23) u87 87),Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z6758,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z381,(R (R Z3993 u23 23) u87 87),(R Z7529 u28 28),Z381⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z4974 u23 23) u87 87),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2177,Z5724,Z2177,Z2177⟩,⟨(R u113 Z2921 113),Z6899,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4312,Z7710,(R u107 Z557 107)⟩,⟨(R u94 Z1495 94),(R Z5129 u78 78),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u45 Z2308 45),Z6044,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u94 Z3193 94),(R Z6999 u28 28),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R Z7301 u16 16),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1844,Z5301,Z1844,Z1844⟩,⟨(R u49 Z2526 49),(R Z6456 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z271,Z3762,Z7417,Z271⟩,⟨Z1042,(R Z4860 u96 96),Z1042,Z1042⟩,⟨Z2038,(R (R (R Z5549 u23 23) u87 87) u96 96),Z2038,Z2038⟩,⟨(R Z2756 u56 56),(R Z6783 u28 28),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z400,Z4078,Z7583,Z400⟩,⟨(R Z1304 u90 90),(R Z5020 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2212 43),(R Z5767 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z6926 u16 16),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨Z605,(R (R Z4387 u23 23) u87 87),(R Z7755 u28 28),Z605⟩,⟨Z1572,(R (R Z5152 u78 78) u96 96),Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z6176,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z7056 u16 16),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨Z164,Z3589,(R Z7326 u16 16),Z164⟩,⟨(R Z958 u23 23),Z4740,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1884,(R Z5373 u96 96),Z1884,Z1884⟩,⟨(R u113 Z2558 113),(R Z6550 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3813,(R Z7446 u28 28),Z300⟩,⟨Z1098,Z4903,Z1098,Z1098⟩,⟨Z2064,(R (R Z5572 u23 23) u87 87),Z2064,Z2064⟩,⟨Z2785,Z6823,Z2785,Z2785⟩⟩,⟨⟨(R u26 Z465 26),(R (R (R Z4133 u23 23) u78 78) u87 87),Z7625,(R u26 Z465 26)⟩,⟨Z1388,(R Z5062 u78 78),Z1388,Z1388⟩,⟨(R u107 Z2234 107),Z5806,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3047 u124 124),Z6948,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4420 u23 23) u87 87),Z7828,(R u45 Z627 45)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5177 u78 78),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 Z2357 109),(R Z6252 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,(R Z7173 u16 16),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R Z7182 u16 16),(R u1 Z11 1)⟩,⟨(R u109 Z660 109),Z4490,Z7846,(R u109 Z660 109)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5186 u78 78),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R Z2381 u78 78),(R Z6269 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z173,Z3613,(R (R Z7333 u16 16) u28 28),Z173⟩,⟨Z972,Z4749,Z972,Z972⟩,⟨Z1889,(R Z5380 u96 96),Z1889,Z1889⟩,⟨(R u49 Z2578 49),(R Z6564 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3825,(R Z7451 u28 28),(R Z323 u23 23)⟩,⟨Z1107,(R Z4910 u78 78),Z1107,Z1107⟩,⟨(R u120 Z2078 120),(R (R Z5586 u23 23) u87 87),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2815 120),Z6834,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4144 u78 78),Z7639,(R u26 Z475 26)⟩,⟨Z1394,(R Z5067 u78 78),Z1394,Z1394⟩,⟨(R u107 Z2239 107),Z5831,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z6959,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R Z7228 u28 28),(R u65 Z34 65)⟩,⟨Z750,(R Z4556 u96 96),Z750,Z750⟩,⟨Z1768,(R (R Z5227 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u128 Z2480 128),Z6320,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z191,Z3672,(R (R Z7357 u16 16) u28 28),Z191⟩,⟨Z1005,(R Z4774 u96 96),Z1005,Z1005⟩,⟨Z1959,(R (R Z5429 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u60 Z2648 60),(R Z6721 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z359,Z3878,(R Z7502 u28 28),Z359⟩,⟨(R u94 Z1138 94),Z4951,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u120 Z2094 120),Z5697,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2879 120),Z6871,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4186 u78 78),Z7683,(R u43 Z522 43)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z5104 u23 23) u78 78) u87 87),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2272 107),Z5984,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3147 109),(R Z6982 u28 28),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,Z7276,(R u65 Z66 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4620,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u107 Z1815 107),(R Z5271 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),Z6406,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3718,(R Z7392 u16 16),Z247⟩,⟨Z1030,(R (R Z4820 u23 23) u87 87),Z1030,Z1030⟩,⟨Z1994,(R (R Z5534 u23 23) u87 87),Z1994,Z1994⟩,⟨(R u113 Z2713 113),(R Z6766 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,(R Z4010 u96 96),Z7559,Z386⟩,⟨(R (R Z1248 u87 87) u96 96),Z4997,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2196,Z5752,Z2196,Z2196⟩,⟨Z2942,(R Z6907 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4352,Z7728,(R (R Z590 u16 16) u28 28)⟩,⟨(R u94 Z1500 94),(R (R Z5138 u78 78) u96 96),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u109 Z2313 109),(R Z6062 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u94 Z3204 94),Z7020,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R Z7307 u16 16),(R u65 Z127 65)⟩,⟨Z906,Z4702,Z906,Z906⟩,⟨Z1858,(R (R Z5328 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u49 Z2531 49),Z6486,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,Z3769,Z7426,Z283⟩,⟨(R Z1068 u23 23),Z4868,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2047,(R (R Z5557 u23 23) u87 87),Z2047,Z2047⟩,⟨(R u120 Z2762 120),Z6795,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z405,Z4100,(R Z7592 u28 28),Z405⟩,⟨(R u26 Z1317 26),Z5030,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2222 43),(R Z5774 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,Z6933,Z2999,Z2999⟩⟩,⟨⟨Z610,(R (R Z4396 u23 23) u87 87),(R Z7761 u28 28),Z610⟩,⟨Z1579,(R Z5159 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2330 45),Z6210,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R Z7066 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z7189,(R u65 Z21 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4508,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5197,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6288 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z177,Z3617,(R Z7338 u16 16),Z177⟩,⟨(R Z985 u87 87),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 Z1905 45),Z5403,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),Z6638,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3859,Z7465,Z333⟩,⟨(R u94 Z1123 94),(R Z4914 u78 78),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2082,(R Z5663 u96 96),Z2082,Z2082⟩,⟨(R u120 Z2821 120),(R Z6842 u28 28),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z489,(R (R Z4152 u78 78) u96 96),(R Z7645 u28 28),Z489⟩,⟨Z1401,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1401,Z1401⟩,⟨(R u43 Z2243 43),Z5855,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3111 45),Z6964,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z7240,(R u1 Z38 1)⟩,⟨Z756,(R Z4568 u96 96),Z756,Z756⟩,⟨Z1772,(R (R Z5233 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2491 49),Z6332,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R Z7371 u16 16),(R u1 Z200 1)⟩,⟨Z1018,(R (R Z4785 u23 23) u87 87),Z1018,Z1018⟩,⟨Z1970,Z5482,Z1970,Z1970⟩,⟨Z2664,(R Z6732 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z366,Z3882,Z7510,Z366⟩,⟨Z1144,Z4965,Z1144,Z1144⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5708 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6884,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4236,(R Z7691 u28 28),(R u107 Z542 107)⟩,⟨(R Z1487 u30 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R Z2294 u124 124),Z6012,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3179 u64 64),Z6989,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R Z7293 u16 16),(R u65 Z70 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4632,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u107 Z1828 107),Z5277,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),Z6430,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z3735,(R Z7401 u28 28),Z261⟩,⟨Z1035,(R Z4839 u96 96),Z1035,Z1035⟩,⟨Z2018,(R (R Z5540 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u113 Z2720 113),(R Z6773 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,Z4048,(R Z7568 u28 28),Z391⟩,⟨Z1280,Z5007,Z1280,Z1280⟩,⟨Z2200,(R Z5756 u96 96),Z2200,Z2200⟩,⟨(R u60 (R u26 Z2959 26) 60),(R Z6918 u16 16),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨Z594,(R (R Z4377 u23 23) u87 87),(R Z7745 u28 28),Z594⟩,⟨(R u94 Z1554 94),(R Z5142 u78 78),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u109 Z2317 109),Z6086,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),Z7028,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3569,(R Z7315 u16 16),Z141⟩,⟨(R Z930 u90 90),Z4708,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1866,(R (R Z5335 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z6506,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3793,Z7430,Z292⟩,⟨(R Z1089 u87 87),Z4881,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2051,(R (R Z5561 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u120 Z2772 120),Z6806,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4116,Z7612,(R u65 Z437 65)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z5045,(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R Z5782 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6938,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z614,(R (R Z4413 u23 23) u87 87),Z7799,Z614⟩,⟨Z1588,(R Z5166 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2334 45),(R Z6236 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3322,Z7114,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,Z7195,(R u65 Z25 65)⟩,⟨(R Z696 u30 30),Z4524,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5207,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6302,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z182,Z3632,(R (R Z7343 u16 16) u28 28),Z182⟩,⟨Z990,(R Z4760 u78 78),Z990,Z990⟩,⟨(R u109 Z1930 109),(R (R Z5419 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3863,Z7477,(R Z349 u87 87)⟩,⟨(R u94 Z1129 94),(R Z4920 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2086,(R Z5667 u96 96),Z2086,Z2086⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z6846 u28 28),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4161 u78 78),(R Z7650 u28 28),(R (R Z508 u78 78) u90 90)⟩,⟨Z1408,(R Z5079 u78 78),Z1408,Z1408⟩,⟨(R u43 Z2247 43),Z5903,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3119 45),Z6969,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R Z7250 u28 28),(R u1 Z42 1)⟩,⟨Z773,(R Z4586 u96 96),Z773,Z773⟩,⟨Z1777,Z5252,Z1777,Z1777⟩,⟨(R u113 Z2506 113),Z6342,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3694,(R Z7377 u16 16),(R u65 Z226 65)⟩,⟨Z1022,Z4794,Z1022,Z1022⟩,⟨Z1981,(R (R Z5523 u23 23) u87 87),Z1981,Z1981⟩,⟨(R u120 Z2673 120),Z6749,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z375 u16 16),Z3886,(R Z7525 u28 28),(R Z375 u16 16)⟩,⟨Z1218,(R (R Z4970 u23 23) u87 87),Z1218,Z1218⟩,⟨Z2155,(R Z5715 u96 96),Z2155,Z2155⟩,⟨(R u120 Z2889 120),(R Z6891 u28 28),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4296,(R Z7695 u28 28),(R u107 Z551 107)⟩,⟨(R Z1491 u30 30),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2301 45),(R Z6038 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6996 u28 28),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R (R Z7297 u16 16) u28 28),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4648,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1838,Z5287,Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z6442,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z268,Z3759,(R Z7413 u28 28),Z268⟩,⟨Z1039,Z4854,Z1039,Z1039⟩,⟨Z2032,(R (R (R Z5544 u23 23) u87 87) u96 96),Z2032,Z2032⟩,⟨Z2734,Z6779,Z2734,Z2734⟩⟩,⟨⟨Z395,(R (R Z4068 u23 23) u87 87),Z7574,Z395⟩,⟨Z1299,(R Z5014 u96 96),Z1299,Z1299⟩,⟨Z2204,(R Z5762 u96 96),Z2204,Z2204⟩,⟨Z2978,(R (R Z6922 u16 16) u28 28),Z2978,Z2978⟩⟩,⟨⟨Z602,(R (R (R Z4382 u23 23) u87 87) u96 96),(R Z7750 u28 28),Z602⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R Z5149 u78 78) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u109 Z2322 109),(R Z6170 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3244 128),(R Z7037 u16 16),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨Z161,Z3575,(R Z7321 u16 16),Z161⟩,⟨(R Z934 u90 90),Z4736,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1877,Z5362,Z1877,Z1877⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3800,Z7438,(R Z297 u78 78)⟩,⟨(R Z1094 u87 87),Z4893,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2058,(R (R Z5567 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u120 Z2776 120),Z6816,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z455,(R Z4122 u78 78),Z7619,Z455⟩,⟨(R Z1383 u28 28),(R Z5057 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2230 107),Z5795,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),Z6944,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z618,(R (R Z4417 u23 23) u87 87),Z7819,Z618⟩,⟨Z1611,(R Z5172 u78 78),Z1611,Z1611⟩,⟨(R u45 Z2338 45),(R Z6246 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,Z7149,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,Z7215,(R u65 Z29 65)⟩,⟨(R Z746 u16 16),Z4548,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1752,(R (R Z5223 u23 23) u87 87),Z1752,Z1752⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6309 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z187,Z3641,(R Z7351 u16 16),Z187⟩,⟨Z996,(R Z4767 u78 78),Z996,Z996⟩,⟨Z1943,(R (R Z5423 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2628,Z6713,Z2628,Z2628⟩⟩,⟨⟨Z353,Z3873,(R Z7491 u28 28),Z353⟩,⟨Z1134,Z4932,Z1134,Z1134⟩,⟨Z2090,Z5685,Z2090,Z2090⟩,⟨(R u128 (R u120 Z2875 120) 128),Z6863,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z512,(R Z4170 u78 78),Z7669,Z512⟩,⟨Z1412,(R Z5086 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2251 43),Z5970,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3139 109),Z6976,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R Z7255 u28 28),(R u65 Z62 65)⟩,⟨Z808,Z4613,Z808,Z808⟩,⟨Z1781,Z5266,Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R Z6364 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R Z7386 u16 16),(R u65 Z233 65)⟩,⟨Z1026,(R (R Z4814 u23 23) u87 87),Z1026,Z1026⟩,⟨Z1990,(R (R Z5527 u23 23) u87 87),Z1990,Z1990⟩,⟨(R u49 Z2688 49),Z6760,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z382,(R (R Z3995 u23 23) u87 87),Z7546,Z382⟩,⟨Z1239,(R (R Z4977 u23 23) u87 87),Z1239,Z1239⟩,⟨Z2178,Z5727,Z2178,Z2178⟩,⟨(R u113 Z2924 113),(R Z6901 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4314 u23 23) u87 87),Z7714,(R u107 Z558 107)⟩,⟨(R u94 Z1496 94),(R Z5132 u78 78),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2309 45),Z6046,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u94 Z3197 94) 128),Z7012,(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3550,(R Z7302 u16 16),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4685,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,Z5302,Z1849,Z1849⟩,⟨(R u49 Z2527 49),Z6464,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z272,Z3763,Z7419,Z272⟩,⟨(R Z1063 u23 23),(R Z4861 u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2041,(R (R (R Z5550 u23 23) u87 87) u96 96),Z2041,Z2041⟩,⟨(R Z2757 u56 56),Z6787,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z401,Z4080,Z7584,Z401⟩,⟨(R Z1305 u90 90),Z5021,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2213 43),(R Z5768 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z6927 u16 16),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨Z606,(R (R Z4388 u23 23) u87 87),(R Z7756 u28 28),Z606⟩,⟨Z1573,(R (R Z5155 u78 78) u96 96),Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3293 128),(R Z7057 u16 16),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨Z165,Z3591,(R Z7327 u16 16),Z165⟩,⟨(R Z959 u23 23),(R Z4741 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1885,(R Z5374 u96 96),Z1885,Z1885⟩,⟨Z2574,(R Z6552 u28 28),Z2574,Z2574⟩⟩,⟨⟨Z309,Z3816,(R Z7447 u28 28),Z309⟩,⟨Z1099,(R Z4904 u78 78),Z1099,Z1099⟩,⟨Z2067,(R (R Z5575 u23 23) u87 87),Z2067,Z2067⟩,⟨Z2787,Z6824,Z2787,Z2787⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R Z4134 u23 23) u78 78) u87 87),Z7628,(R u26 Z469 26)⟩,⟨Z1389,(R (R Z5063 u78 78) u96 96),Z1389,Z1389⟩,⟨(R u107 Z2235 107),Z5810,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3054 60),(R Z6949 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4474 u96 96),Z7830,(R u45 Z628 45)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5178 u78 78),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u109 Z2358 109),(R (R Z6256 u16 16) u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,(R Z7175 u16 16),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36261 ok36261)
