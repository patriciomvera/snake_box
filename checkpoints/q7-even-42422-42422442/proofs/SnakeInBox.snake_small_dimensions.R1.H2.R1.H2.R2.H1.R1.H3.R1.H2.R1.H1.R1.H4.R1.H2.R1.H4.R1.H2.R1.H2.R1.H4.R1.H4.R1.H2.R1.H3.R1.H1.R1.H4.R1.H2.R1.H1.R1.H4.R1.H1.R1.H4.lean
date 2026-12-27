import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s30856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 129205167038635) (lf 112161729544268) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114897932) (lf 6936615357632695353352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 8707709970787567370278) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13490004103) (lf 139648916504606) (lf 13490004103) (lf 13490004103)) (node (lf 16174686377) (lf 1080966173204283450) (lf 16174686377) (lf 16174686377)) (node (lf 131955422773452) (lf 8560226073697495678984) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507057660081) (lf 1153052358302613552) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1745045) (lf 139651063988320) (lf 1745045) (lf 1745045)) (node (lf 105015911276715) (lf 9372026966613175435342) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810587) (lf 7674593210272011567118) (lf 1810587) (lf 1810587)) (node (lf 1711434936395595836) (lf 1153052359242137662) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 774711505958748292) (lf 131949449314334) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670172895966150788) (lf 950362886877184042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 828753601907441700) (lf 15638241477) (lf 15638241477)) (lf 3309861))) (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 7379535399074901999670) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 6936714436824497684488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143666995278) (lf 1153019372550635562) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624254603) (lf 107214598045750) (lf 13624254603) (lf 13624254603)) (node (lf 4094058533) (lf 954876376337989696) (lf 4094058533) (lf 4094058533)) (node (lf 8117540287063797563540) (lf 6936615359831718608908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 1153049059901898802) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416360585) (lf 112161729380382) (lf 12416360585) (lf 12416360585)) (node (lf 12685107373) (lf 1004399483054063624) (lf 12685107373) (lf 12685107373)) (node (lf 761933) (lf 8560226076996030562318) (lf 761933) (lf 761933)) (node (lf 140204578889919) (lf 1153055660595642472) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 15503515783) (lf 9371783751342576058408) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 140752455073840) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1153018272636338212) (lf 15638257863) (lf 15638257863)) (lf 3195187))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 11879669903) (lf 927841585239539766) (lf 11879669903) (lf 11879669903)) (node (lf 114912858267791) (lf 1153012773199069192) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 7674647272159237783600) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 116561319460928) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 8855355999663247949896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777815) (lf 6936768482219049484300) (lf 1777815) (lf 1777815)) (node (lf 16443539668) (lf 140753327554668) (lf 16443539668) (lf 16443539668))) (node (node (lf 1269901) (lf 102261024309278) (lf 1269901) (lf 1269901)) (node (lf 17114325179) (lf 950352989393338382) (lf 17114325179) (lf 17114325179)) (node (lf 876645) (lf 828755799856988180) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 128104447402149) (lf 927833890268758056) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 1062965523153518652) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751456828358694338600) (lf 8707709969688055742500) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506497))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 16040386703) (lf 900822188109135930) (lf 16040386703) (lf 16040386703)) (node (lf 6510223439) (lf 846777894142705672) (lf 6510223439) (lf 6510223439)) (node (lf 13577312605488510795824) (lf 8560145030894435418160) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1225023080049508360) (lf 112163273048140) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076626847213796245654) (lf 8855365009061525962828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 1153025967607234572) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988264583256) (lf 8781695117560772362300) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10551960982613777399822) (lf 109959216431134) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 1004406082002976804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1098979474081218580) (lf 1990851) (lf 1990851)) (lf 3408145)) (node (node (lf 128105521160329) (lf 102266124894266) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 1099008065611399276) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 6567806593440074252326) (lf 7315742763) (lf 7315742763)) (lf 3457359)))) (node (node (node (node (lf 155659) (lf 3228003) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 954876382243618894) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 6051198663690790535176) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 1153025969352065062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13490266249) (lf 918841537642201128) (lf 13490266249) (lf 13490266249)) (node (lf 3959873587) (lf 927851479636181056) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 1153035862943596552) (lf 1745107) (lf 1745107)) (node (lf 141303419117745) (lf 936849889508851762) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237139) (lf 819747494782369822) (lf 1237139) (lf 1237139)) (node (lf 138001260109995) (lf 1144030862041153620) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 6936768483318561112078) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 1153051260133146692) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 837764099965665320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 950373881993625642) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 8560036937906308562980) (lf 15906676901) (lf 15906676901)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 837769594302578742) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 8781388844198808289288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 8707709972986590625834) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7453250302387237781643) (lf 107214598307894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852154917) (lf 1144027563506122816) (lf 7852154917) (lf 7852154917)) (node (lf 729159) (lf 1152999579327774732) (lf 729159) (lf 729159)) (node (lf 8121131123) (lf 1062952878501363772) (lf 8121131123) (lf 8121131123))) (node (node (lf 1777849) (lf 139649520484382) (lf 1777849) (lf 1777849)) (node (lf 35738356244511) (lf 950373879711924232) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 1153051256509267982) (lf 794719) (lf 794719)) (lf 9445881521099733975230)) (node (node (lf 22542605918217) (lf 92367030321192) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 140751649783858) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 7674647265562168016932) (lf 16040911015) (lf 16040911015)) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 16040468647) (lf 100063611977782) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297862) (lf 1153014972222357512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 855785096081817648) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 131954482479168) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 927851482454802504) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023647) (lf 828760197366693900) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 1153025970828460092) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220749) (lf 109955995140126) (lf 1220749) (lf 1220749)) (node (lf 1441187619047702576) (lf 950362885400789012) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 9002803822876323872788) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 101716168335497) (lf 1080956277062631464) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035209) (lf 140750105501756) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 1153025969217847332) (lf 132506789388489) (lf 132506789388489)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 107214866432030) (lf 13355786375) (lf 13355786375)) (node (lf 1071953479747289230) (lf 918836585008037946) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192781) (lf 7010609499510527197192) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 7674728336952530599984) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3422724115) (lf 113262784675918) (lf 3422724115) (lf 3422724115)) (node (lf 12416630952) (lf 954875279242330188) (lf 12416630952) (lf 12416630952)) (node (lf 761931) (lf 8781587004781436207116) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 1153051259596275772) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 112156629106718) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 1044957720103157796) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 8707709960891962720276) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 8560118009301034123400) (lf 112161729380416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634004080183119200394) (lf 140753327874156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 828759099599880230) (lf 16846266603) (lf 16846266603)) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 103915460059301) (lf 116559776055380) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 7674512142180183867400) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 8707908129171172032550) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1812045835) (lf 11544059968) (lf 1812045835) (lf 1812045835)) (node (lf 102816619585683) (lf 109959216431168) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 1153051256106614792) (lf 1744981) (lf 1744981)) (node (lf 9445818464106941382832) (lf 7010609522600271380530) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159239) (lf 954855485616750622) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 1144046255204073568) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1663131) (lf 936849887092932622) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902398014) (lf 1153049061915164752) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144904496058220550) (lf 94569275260968) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 1098994318964588586) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 8560054952304818077732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 100062001102902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 6494001586253917896712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 1153029268155433002) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988683) (lf 954870335869190202) (lf 11610988683) (lf 11610988683)) (node (lf 7852236821) (lf 1144030862041055296) (lf 7852236821) (lf 7852236821)) (node (lf 974919) (lf 7674584201973245181964) (lf 974919) (lf 974919)) (node (lf 991349) (lf 140750240546878) (lf 991349) (lf 991349))) (node (node (lf 3959676955) (lf 100062001020958) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956063) (lf 140751649439752) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 828752501322055700) (lf 1827023) (lf 1827023)) (lf 17249059056)) (node (node (lf 57727112241161) (lf 900812292504485928) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 134154580066420) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 936849888569327652) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 12819194023) (lf 918836583665762362) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 8560081958509419560968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 140749837828144) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435940877) (lf 918844280247222307) (lf 5435940877) (lf 5435940877)) (node (lf 101717107859607) (lf 9371900862525073948744) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 936849886958714892) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 8781532987974186729532) (lf 17114783987) (lf 17114783987))) (node (node (lf 1810573) (lf 6442975262) (lf 1810573) (lf 1810573)) (node (lf 175926223028272) (lf 140752454844436) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 7010564470111323176980) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 97318121808009) (lf 9372026945722454507560) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 140752455188542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461640) (lf 9002947946860493013028) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375433))) (node (node (node (lf 11208417415) (lf 112163272884254) (lf 11208417415) (lf 11208417415)) (node (lf 1450033) (lf 927843785873408058) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 8707709954294892953608) (lf 6510223433) (lf 6510223433)) (node (lf 132507192074449) (lf 8781587024572645507120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 116559172272212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 1144026463994839116) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007691) (lf 1153051256375050252) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 8707800055974254477374) (lf 17114816755) (lf 17114816755))) (node (node (lf 1368227) (lf 113256140750878) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 1004399485067329574) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852630117) (lf 9002947938064399990804) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 1342130966965346338) (lf 131952938975296) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 59928820162629) (lf 5239505895649074839560) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 8560090982201348735014) (lf 16040943819) (lf 16040943819)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 130304812884139) (lf 139649520484448) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323533) (lf 6272631650169745866760) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1153055656166457382) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 13087637600) (lf 2885902347) (lf 2885902347)) (node (lf 1089973376620322978) (lf 112156629106752) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 6124958620587021942796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 1153024870645727282) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416376969) (lf 100067101294622) (lf 12416376969) (lf 12416376969)) (node (lf 4362575931) (lf 1004392885984198664) (lf 4362575931) (lf 4362575931)) (node (lf 6510321741) (lf 1153024868229808142) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985967) (lf 1153055658985029712) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11342766215) (lf 819747499211669544) (lf 11342766215) (lf 11342766215)) (node (lf 57729259987013) (lf 1004406082808283184) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 6936768495413189017636) (lf 7986798631) (lf 7986798631)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 7822320307239519846454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300615) (lf 7010510420318724866056) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485263) (lf 1153035865225297962) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13758472325) (lf 102265521111098) (lf 13758472325) (lf 13758472325)) (node (lf 34638307680295) (lf 131949449314368) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 1153012773467504652) (lf 1777875) (lf 1777875)) (node (lf 16443654372) (lf 140751448506448) (lf 16443654372) (lf 16443654372))) (node (node (lf 1532059) (lf 102258876825630) (lf 1532059) (lf 1532059)) (node (lf 69823216672799) (lf 950357387305697292) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 9002749779680795328532) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249059056)) (node (node (lf 57727649128457) (lf 8855355982071061905448) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013061) (lf 950373883201585212) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500509225) (lf 140749837729828) (lf 66527500509225) (lf 66527500509225)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 16040583339) (lf 1080966172667019322) (lf 16040583339) (lf 16040583339)) (node (lf 5436465229) (lf 7674647250169005228040) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695729) (lf 8707709976285125509168) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288440841) (lf 109964249989192) (lf 3288440841) (lf 3288440841)) (node (lf 135801968418983) (lf 1080973869785677896) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 8707709956493916209164) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 8781587031169715273788) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832607381) (lf 918844280247222302) (lf 14832607381) (lf 14832607381)) (node (lf 1630403) (lf 1004399484933111844) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 846777894948012052) (lf 1892515) (lf 1892515)) (lf 3326221)) (node (node (lf 128104447385737) (lf 1080963977670688822) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 1098994321514725456) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 9003056033251550101540) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391821))) (node (node (node (lf 4899020807) (lf 13087014942) (lf 4899020807) (lf 4899020807)) (node (lf 7583834161) (lf 9371900854828492554298) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595533) (lf 8560145008904202862600) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347177) (lf 8781695110963702595632) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220755) (lf 131954482479200) (lf 1220755) (lf 1220755)) (node (lf 105016045559987) (lf 1080977167783559246) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827037) (lf 6936714440123032567822) (lf 1827037) (lf 1827037)) (node (lf 16846250171) (lf 8781695118660283990078) (lf 16846250171) (lf 16846250171))) (node (node (lf 10773348921001831055364) (lf 116556286296094) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 1044957720237375526) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 1153052356423565332) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 12550774955) (lf 954873083708735560) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947140) (lf 7674476113383164837896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 140749837746214) (lf 1941613) (lf 1941613)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 1080976072298594380) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 7010402333927667777544) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 8781496947082539794470) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110512261111943) (lf 139651063988254) (lf 110512261111943) (lf 110512261111943)) (node (lf 132503030833321) (lf 9372026955618059157562) (lf 132503030833321) (lf 132503030833321)) (node (lf 131955422773448) (lf 8707800026287440527368) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419314385) (lf 1153055656837546032) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408773) (lf 131954482544752) (lf 14295408773) (lf 14295408773)) (node (lf 105015911211163) (lf 1144027563506466894) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827019) (lf 7674611224670521081870) (lf 1827019) (lf 1827019)) (node (lf 1711434936395464764) (lf 1153055657777070142) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 1026915284316102818) (lf 1144046255204073502) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 1004406082405629994) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 6936723459416915230756) (lf 15638241445) (lf 15638241445)) (lf 3326245))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 7527109351664846848054) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 7010501413119470108680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584177088541573198) (lf 1098979475557613610) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 11476787339) (lf 900827140072210486) (lf 11476787339) (lf 11476787339)) (node (lf 4094058517) (lf 113256140750912) (lf 4094058517) (lf 4094058517)) (node (lf 9003002018649834406036) (lf 7010402336126691033100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 1153051258925187122) (lf 16846315699) (lf 16846315699))) (node (node (lf 14564139157) (lf 116559775957022) (lf 14564139157) (lf 14564139157)) (node (lf 12685099180) (lf 122607895642120) (lf 12685099180) (lf 12685099180)) (node (lf 14832804045) (lf 8707800029585975410702) (lf 14832804045) (lf 14832804045)) (node (lf 140204578824383) (lf 1153052362329145452) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8486322021408760414342) (lf 954855485616947240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 116010826219570) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 828760198977306660) (lf 15638257831) (lf 15638257831)) (lf 3227955))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 16040468651) (lf 927841586850152502) (lf 16040468651) (lf 16040468651)) (node (lf 131405666967695) (lf 6936741458422261956616) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 9002812845468741419056) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301854223) (lf 10939531328) (lf 5301854223) (lf 5301854223)) (node (lf 105015777091763) (lf 918844283200045128) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728711) (lf 7674638245168773726220) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 140753461772398) (lf 2023543) (lf 2023543))) (node (node (lf 1548443) (lf 1080966172666970142) (lf 1548443) (lf 1548443)) (node (lf 17114325175) (lf 1004406080526581774) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 1153014973027663892) (lf 876647) (lf 876647)) (lf 3227907)) (node (node (lf 101716705222823) (lf 9371873823335123632168) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595131529) (lf 1062972120223285308) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 9002857874867945439268) (lf 132506789404873) (lf 132506789404873)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 100066497314846) (lf 9597689991) (lf 9597689991)) (node (lf 16040583311) (lf 9371846811632964010042) (lf 16040583311) (lf 16040583311)) (node (lf 7583965263) (lf 936849886690279432) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488242360368) (lf 8707718983484380266544) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1225023082331226124) (lf 112163273244748) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9076653869361651826838) (lf 927853681478058060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 1153029266142167052) (lf 14564368585) (lf 14564368585)) (node (lf 1693419988264484952) (lf 1153049060572987452) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10551960982613777367054) (lf 1144024264971190302) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 950373881590972452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 140749837598740) (lf 1990819) (lf 1990819)) (lf 3440913)) (node (node (lf 6789194545579406164104) (lf 102266125090874) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980235) (lf 140753326932051) (lf 13758980235) (lf 13758980235)) (node (lf 8255299691) (lf 6936741474914936373286) (lf 8255299691) (lf 8255299691)) (lf 3490127)))) (node (node (node (node (lf 548875) (lf 3309923) (lf 548875) (lf 548875)) (node (lf 103915728511147) (lf 113261241172046) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 6124985639985762959368) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1153029267886997542) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 900812293645844612) (lf 107213658783784) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7717969971) (lf 954873077803057216) (lf 7717969971) (lf 7717969971)) (node (lf 1728707) (lf 8707908112678497615880) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014896) (lf 1062950679075455026) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237127) (lf 837761893560287262) (lf 1237127) (lf 1237127)) (node (lf 7010609527555859234970) (lf 1080980466855444564) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056403) (lf 7674638246268285353998) (lf 2056403) (lf 2056403)) (node (lf 69827243663423) (lf 1153055658179723332) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1368103) (lf 94569274802216) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1044951123436044330) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 8781397866791225835556) (lf 16443547845) (lf 16443547845)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 9371783759039157452854) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 9002749773083725561864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090831) (lf 8781496949281563050026) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155085) (lf 107214598504502) (lf 1155085) (lf 1155085)) (node (lf 7852154901) (lf 116554675683392) (lf 7852154901) (lf 7852154901)) (node (lf 974937) (lf 828743704692031500) (lf 974937) (lf 974937)) (node (lf 66528306159701) (lf 1098981675520393276) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14564139145) (lf 837769590141796382) (lf 14564139145) (lf 14564139145)) (node (lf 69823350956091) (lf 1004417075240370184) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 1153055654555844622) (lf 778319) (lf 778319)) (lf 9445881521099197104318)) (node (node (lf 57727112241189) (lf 1144006672785080360) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 140752455090226) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 9002812838871671652388) (lf 16577781927) (lf 16577781927)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 12819243151) (lf 1144014369366736950) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 828759097586614280) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 936849889374634032) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113259295359110) (lf 10939727936) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015777091751) (lf 9371873840927309676616) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 7674647252368028483596) (lf 1826967) (lf 1826967)) (node (lf 8523800691) (lf 7674728343549600366652) (lf 8523800691) (lf 8523800691))) (node (node (lf 1548437) (lf 112155286831134) (lf 1548437) (lf 1548437)) (node (lf 1441187619047702576) (lf 950367283447365652) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 1153018271562596372) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 128105521160359) (lf 92367030583336) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 140751649865788) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388457) (lf 1153029267752779812) (lf 132506789388457) (lf 132506789388457)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 10939269150) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731369614) (lf 918836586618650682) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6510223437) (lf 7231970428395444469768) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107217) (lf 1153029268558086192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1812127763) (lf 113262784872526) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 9371900864724097204300) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 9002947933666353479692) (lf 1007709) (lf 1007709)) (node (lf 1007675) (lf 1153052359107919932) (lf 1007675) (lf 1007675))) (node (node (lf 352291) (lf 1080976068271767582) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 140751649669156) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 9002857866071852417044) (lf 7852597349) (lf 7852597349)) (lf 3244315)) (node (node (lf 8560118009301034107016) (lf 113261241024576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 140753462091886) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 6936768496512700645414) (lf 15906726091) (lf 15906726091)) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 116559776251988) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 9002677715489687502856) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218401956012) (lf 8781695105466144456742) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 2885787659) (lf 13087637568) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 1144024264971190336) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 1153052355618258952) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818463007429755056) (lf 7674692309255023198258) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237141) (lf 92365419511838) (lf 1237141) (lf 1237141)) (node (lf 9224218816401005428890) (lf 139646433427552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056347) (lf 7674692289463813898254) (lf 2056347) (lf 2056347)) (node (lf 14093884496544365527102) (lf 8781713142954398154832) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120682653817520134) (lf 1144008874627416104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 140751649718314) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 1153014974101405732) (lf 7449944167) (lf 7449944167)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 1080963973643763766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100948774286038799349235726) (lf 6567788562548890320904) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 8560226092389193351210) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13758472331) (lf 102265520914490) (lf 13758472331) (lf 13758472331)) (node (lf 7852040213) (lf 131948912312384) (lf 7852040213) (lf 7852040213)) (node (lf 581655) (lf 1153011673955860492) (lf 581655) (lf 581655)) (node (lf 8121131093) (lf 1098986073566904388) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404224882845061103626) (lf 1080963973643681822) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576148511) (lf 140752454746120) (lf 34638576148511) (lf 34638576148511)) (node (lf 2089183) (lf 6936714443421567451156) (lf 2089183) (lf 2089183)) (lf 17249059056)) (node (node (lf 26940786647049) (lf 7600977385056530694184) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 17181597880) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 1044936279626416164) (lf 66528037642313) (lf 66528037642313)) (lf 3440955))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 11476983951) (lf 927843783054721082) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 9002803816279254106120) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 7010609521500759752752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288457225) (lf 109964249792584) (lf 3288457225) (lf 3288457225)) (node (lf 135802102669479) (lf 1080973869248675912) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 1098979473544347660) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 1153029269363392572) (lf 16577880247) (lf 16577880247))) (node (node (lf 1810621) (lf 131948912050206) (lf 1810621) (lf 1810621)) (node (lf 175926223011888) (lf 1004393987374891044) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925351) (lf 7674647256766074994708) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 128104984289445) (lf 100067101376566) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 950373883738456132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461608) (lf 1153035864822644772) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408201))) (node (node (node (lf 13356032135) (lf 113262784528414) (lf 13356032135) (lf 13356032135)) (node (lf 4362477609) (lf 9371873833230728282170) (lf 4362477609) (lf 4362477609)) (node (lf 7583965257) (lf 8781496930589865377800) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074417) (lf 9002947953457562779696) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 116561319755860) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 954876377143345230) (lf 34638576115755) (lf 34638576115755)) (node (lf 614427) (lf 1153052355886694412) (lf 614427) (lf 614427)) (node (lf 17114816747) (lf 8781587032269226901566) (lf 17114816747) (lf 17114816747))) (node (node (lf 1400995) (lf 1080977167783411742) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 950362886608748582) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 1153035863748902932) (lf 7315693637) (lf 7315693637)) (lf 3473695)) (node (node (lf 1342130965958639626) (lf 11543707712) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535388872717) (lf 6493884492663606050824) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1153019372282200102) (lf 16040943787) (lf 16040943787)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 1144046258291196016) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 6493992579054663139336) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574799) (lf 6936768498711723900970) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9597722763) (lf 11544060024) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 1080976068271767616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771141) (lf 6272532573176966791180) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846332147) (lf 1153025970157371442) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220745) (lf 102266124582942) (lf 1220745) (lf 1220745)) (node (lf 4362575931) (lf 1004393985495842824) (lf 4362575931) (lf 4362575931)) (node (lf 794717) (lf 7674701296663068655630) (lf 794717) (lf 794717)) (node (lf 141304358985919) (lf 8781713156148537688168) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15503532199) (lf 837761893963087912) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874309) (lf 1044951123838697520) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 7674638258362913259556) (lf 6912794663) (lf 6912794663)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 900819987475267638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967755) (lf 7674593206973476683784) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718443) (lf 1153049059365027882) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552835717) (lf 107214866939962) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 1144046255204073536) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827033) (lf 7674611223571009454092) (lf 1827033) (lf 1827033)) (node (lf 16443654356) (lf 1099005864776204392) (lf 16443654356) (lf 16443654356))) (node (node (lf 12550627475) (lf 900822184887795742) (lf 12550627475) (lf 12550627475)) (node (lf 11732696719620923932726) (lf 1098994316951322636) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1585320401457348688) (lf 1153011674492731412) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2105584)) (node (node (lf 97318121824421) (lf 918826691014000680) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 1004417078730031164) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 7010609514903689986084) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 16040419471) (lf 102262634971194) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 8560090965708674318344) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722499121) (lf 8781496952580097933360) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435924489) (lf 1144024267454660680) (lf 5435924489) (lf 5435924489)) (node (lf 7010591510958326464662) (lf 9372026963314640552008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 8781496932788888633356) (lf 8120901717) (lf 8120901717)) (node (lf 1144050111280365750) (lf 9002947960054632546364) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 990895282450497676) (lf 927851479636181022) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1663171) (lf 116010826104868) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 882806691967041556) (lf 1990891) (lf 1990891)) (lf 3211535)) (node (node (lf 101716705222793) (lf 100067101835318) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302231115) (lf 140751650029648) (lf 5302231115) (lf 5302231115)) (node (lf 1080992018976014504) (lf 1153049058962374692) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3457357))) (node (node (node (lf 4899282953) (lf 131954482479134) (lf 4899282953) (lf 4899282953)) (node (lf 1369155863667154984) (lf 1080966172667281466) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132505178595529) (lf 1153025967338799112) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 1153049059767681072) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408787) (lf 10939727968) (lf 14295408787) (lf 14295408787)) (node (lf 105016045559979) (lf 113257751511118) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810643) (lf 7674584203072756809742) (lf 1810643) (lf 1810643)) (node (lf 1144052310303654074) (lf 1153049060707205182) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 95119098552453) (lf 131948912312350) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 950356289807319082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1153055654958497812) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 11611234443) (lf 109962706288712) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 9002641686692668473352) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194637) (lf 7231970444888118886438) (lf 7584194637) (lf 7584194637)) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 15772115115) (lf 112161729740876) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323595) (lf 7674485120582419595272) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823949) (lf 1153024869840420902) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11342520453) (lf 107213658521640) (lf 11342520453) (lf 11342520453)) (node (lf 131953275011240) (lf 1144016568390189114) (lf 131953275011240) (lf 131953275011240)) (node (lf 131955422757064) (lf 8781587002582412951560) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419314353) (lf 846777896961278002) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408773) (lf 139651063988344) (lf 14295408773) (lf 14295408773)) (node (lf 138001528610987) (lf 1080980466318442580) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 1153014972625010702) (lf 2056415) (lf 2056415)) (node (lf 1711434935858593852) (lf 9002947964452679057476) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 8412490009117514285188) (lf 139646433427486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 950363986388828202) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 7010510435711887654948) (lf 16443613413) (lf 16443613413)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3211631) (lf 1597579) (lf 1597579)) (node (lf 130304812916909) (lf 837769592691966006) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 7674584199774221926408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584177088541540430) (lf 140749837778986) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 13624270987) (lf 954870335600754742) (lf 13624270987) (lf 13624270987)) (node (lf 7852236851) (lf 1080977167783411776) (lf 7852236851) (lf 7852236851)) (node (lf 9003002017000365523092) (lf 7674485122781442850828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1153055656971763762) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1515657) (lf 11543511070) (lf 1515657) (lf 1515657)) (node (lf 1564735) (lf 950362884595482632) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 8781587005880947834894) (lf 1810645) (lf 1810645)) (node (lf 140204310388927) (lf 1153055660864077932) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1384489) (lf 92365419708456) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 950367285460631602) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 6936777502612443775012) (lf 16577847527) (lf 16577847527)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 12819243175) (lf 954863183003811894) (lf 12819243175) (lf 12819243175)) (node (lf 131405532717199) (lf 7674611221371986198536) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718415) (lf 1153019372953288752) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593097067773902854) (lf 13087014976) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 101717107957927) (lf 927851480844189768) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 9002803818478277361676) (lf 2023635) (lf 2023635)) (node (lf 8121147507) (lf 140753864425588) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403094669) (lf 102262634922014) (lf 10403094669) (lf 10403094669)) (node (lf 139650796044470) (lf 140751649488910) (lf 139650796044470) (lf 139650796044470)) (node (lf 876611) (lf 6567833605142233874452) (lf 876611) (lf 876611)) (lf 3252619)) (node (node (lf 97318121824393) (lf 954855486422417448) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668971721) (lf 1071972722408276028) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 1153024869706203172) (lf 132506789404841) (lf 132506789404841)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 107214597963806) (lf 10134560903) (lf 10134560903)) (node (lf 855780697633505422) (lf 7600977394952135344186) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750395977) (lf 1044936277747367944) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 8781505959779352690736) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1225023082331226120) (lf 1144026468625399884) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9076653868811560468630) (lf 9371873843126332932172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777877) (lf 8560226075896518934540) (lf 1777877) (lf 1777877)) (node (lf 1693419988130267224) (lf 8781713131959281877052) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 86441664369572064459407374) (lf 927853678659469342) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115943859833552900) (lf 1004417077119418404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 7010609506107596963860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457297)) (node (node (lf 8560118009301034123428) (lf 1144016571477246010) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15772278987) (lf 140753327775852) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 8560054953404329705510) (lf 7449960491) (lf 7449960491)) (lf 3539279)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 113261241368654) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 6567707497755597504520) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 8560226090190170095654) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1138699) (lf 1080971124227833896) (lf 1138699) (lf 1138699)) (node (lf 7718002739) (lf 109957605818432) (lf 7718002739) (lf 7718002739)) (node (lf 1990867) (lf 8781695088973470040072) (lf 1990867) (lf 1990867)) (node (lf 8892402629997261095088) (lf 1098979476094484530) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1499287) (lf 92363272028190) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029098) (lf 1144030862041350228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728667) (lf 1153018271159943182) (lf 1728667) (lf 1728667)) (node (lf 69826975227967) (lf 8707908152260916215888) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10846928731713944436742) (lf 918828893258481704) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490512007) (lf 1062965521945559082) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1153012775078117412) (lf 16443547813) (lf 16443547813)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 927841584031465526) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1153011673687425032) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1153024870108856362) (lf 16175194347) (lf 16175194347))) (node (node (lf 5167489035) (lf 900827140340645946) (lf 5167489035) (lf 5167489035)) (node (lf 4093943829) (lf 1080980466318344256) (lf 4093943829) (lf 4093943829)) (node (lf 729111) (lf 7674512144379207122956) (lf 729111) (lf 729111)) (node (lf 7852679253) (lf 140750106329148) (lf 7852679253) (lf 7852679253))) (node (node (lf 972878684649324680) (lf 100059853537310) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356211743) (lf 1044951121154342920) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 6493992585651732906004) (lf 1040479) (lf 1040479)) (lf 9445881518900173848766)) (node (node (lf 26940786663433) (lf 7527172394363048755240) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 122608164470844) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 1153019372147982372) (lf 15503777959) (lf 15503777959)) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 16040583345) (lf 1080963974181027894) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297806) (lf 6936768480020026228744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946257) (lf 1044936280431722544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1006739465) (lf 13087211584) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091735) (lf 954873078608461896) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023623) (lf 1153019370537369612) (lf 2023623) (lf 2023623)) (node (lf 7986896951) (lf 8560172059089269456956) (lf 7986896951) (lf 7986896951))) (node (node (lf 1810581) (lf 113254932676638) (lf 1810581) (lf 1810581)) (node (lf 175926223028284) (lf 1062965520469164052) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 828760197903564820) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 128104447402121) (lf 1144006672785342504) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 140750105600060) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 8560226089090658467876) (lf 128108474212521) (lf 128108474212521)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 13086752798) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731336846) (lf 9371864826031473524794) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 7583965261) (lf 7674692286165279014920) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107185) (lf 8560226095687728234544) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 116561319559252) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399027) (lf 1080976068271931468) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 1153035863212032012) (lf 761883) (lf 761883)) (node (lf 8523833459) (lf 1153055657642852412) (lf 8523833459) (lf 8523833459))) (node (node (lf 417827) (lf 112158239719454) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 140752454975524) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1153024868632461332) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 1400875) (lf 116559775957056) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 140753864646772) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 8560081975002093977638) (lf 15906726059) (lf 15906726059)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 131952938975328) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960662733) (lf 1153002877594271752) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 1153049059096592422) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5033271307) (lf 112161729380387) (lf 5033271307) (lf 5033271307)) (node (lf 133603213598867) (lf 927853678659469376) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632900) (lf 1153055654153191432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 8707709977384637136946) (lf 1990771) (lf 1990771))) (node (node (lf 1237129) (lf 1080956277062172702) (lf 1237129) (lf 1237129)) (node (lf 9224227823600260169882) (lf 1144046255204139120) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956932425629850) (lf 8707709957593427836942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884494345342271550) (lf 1153051260938453072) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10847144912192639614982) (lf 819747495453573160) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 122607895969840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 6567833613938326896676) (lf 7047274535) (lf 7047274535)) (lf 3260715))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 100063611715638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 828753600028393480) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114734831) (lf 8707800044979138199594) (lf 17114734831) (lf 17114734831))) (node (node (lf 112711552835723) (lf 107214866743354) (lf 112711552835723) (lf 112711552835723)) (node (lf 1387172460931465236) (lf 8053850176) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 974871) (lf 6936723446222775697420) (lf 974871) (lf 974871)) (node (lf 958549) (lf 140750643200068) (lf 958549) (lf 958549))) (node (node (lf 1269907) (lf 100063611633694) (lf 1269907) (lf 1269907)) (node (lf 69823216705591) (lf 950340894631034892) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 7010501419716539875348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2105598)) (node (node (lf 57727649128485) (lf 7822338313941447966760) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 17181696184) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 1062950678135930916) (lf 66528037642281) (lf 66528037642281)) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040419495) (lf 954865381221597242) (lf 16040419495) (lf 16040419495)) (node (lf 44535523156041) (lf 1153018270757289992) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 7674692308155511570480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435940873) (lf 1080973874818842696) (lf 5435940873) (lf 5435940873)) (node (lf 105015642841255) (lf 109959216627784) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 140749837533196) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 8560226102284798001212) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684796045) (lf 8053587998) (lf 12684796045) (lf 12684796045)) (node (lf 565315) (lf 950352990869733412) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 9002812830075578630164) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 101716168319113) (lf 927841590339813430) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 1098994320709419076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 8707908128071660404772) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 116561319460894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 954865382027067450) (lf 62126769446953) (lf 62126769446953)) (node (lf 7584096337) (lf 1153024867827154952) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363537) (lf 1153035865627951152) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5704425491) (lf 1144030864524427348) (lf 5704425491) (lf 5704425491)) (node (lf 94905178124558541550665754) (lf 8855392031758801862734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 1153055654421626892) (lf 1007643) (lf 1007643)) (node (lf 17114816699) (lf 1153035866567475262) (lf 17114816699) (lf 17114816699))) (node (node (lf 1466531) (lf 116554675683358) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 1004406082137194534) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1153049057888632852) (lf 7315693605) (lf 7315693605)) (lf 3490079)) (node (node (lf 10994736881380117200906) (lf 139649520484416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162573) (lf 6936606350433440595976) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 846777896155971622) (lf 15772246187) (lf 15772246187)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 139649520484472) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 6567779555349635563528) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332567834702) (lf 1153018273038991402) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10403029131) (lf 13087637624) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376418857106) (lf 112158239719488) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 6493893502061884063756) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 9002947954557074407474) (lf 16443662515) (lf 16443662515))) (node (node (lf 1515669) (lf 11543248926) (lf 1515669) (lf 1515669)) (node (lf 499771) (lf 950352988990685192) (lf 499771) (lf 499771)) (node (lf 6241820749) (lf 1153025967741452302) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953199) (lf 1153051262549065832) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12282290311) (lf 837761896110571560) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 1044957720908464176) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 8560081973902582349860) (lf 16040927463) (lf 16040927463)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 11879669927) (lf 900819989085880374) (lf 11879669927) (lf 11879669927)) (node (lf 114912858300559) (lf 8560036922513145774088) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 1153051258388316202) (lf 16040943823) (lf 16040943823))) (node (node (lf 13758734477) (lf 109964249595968) (lf 13758734477) (lf 13758734477)) (node (lf 11437512784544503578646) (lf 139646433427520) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777863) (lf 1153014972490792972) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 140753059119208) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627467) (lf 918836583665713182) (lf 12550627467) (lf 12550627467)) (node (lf 12819325111) (lf 140751649472524) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315920) (lf 8560036929110215540756) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3187075)) (node (node (lf 101716168335525) (lf 927833888658145320) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455598217) (lf 1044951124644003900) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 7674692301558441803812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408193))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 12819161231) (lf 1144016568389730362) (lf 12819161231) (lf 12819161231)) (node (lf 5436465225) (lf 9002812823478508863496) (lf 5436465225) (lf 5436465225)) (node (lf 62129454063665) (lf 9002857881465015205936) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219405) (lf 1144024269602144328) (lf 5436219405) (lf 5436219405)) (node (lf 9076653869361651925158) (lf 1144024264971583560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 1153024868095590412) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 1153035866433257532) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960965571011592206) (lf 109957605818398) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 122607895871524) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 936849887495585812) (lf 1925315) (lf 1925315)) (lf 3293455)) (node (node (lf 128105521225897) (lf 1144014372453990454) (lf 128105521225897) (lf 128105521225897)) (node (lf 5167996939) (lf 140752455336016) (lf 5167996939) (lf 5167996939)) (node (lf 1925227) (lf 1153051257985663012) (lf 1925227) (lf 1925227)) (lf 3359055))) (node (node (node (lf 9740205152082650513412) (lf 10939727902) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879686313) (lf 102262635233338) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579145) (lf 7674728314962298044424) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 8781713125362212110384) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408787) (lf 13087211616) (lf 14295408787) (lf 14295408787)) (node (lf 103916399648939) (lf 1144027563506270286) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810635) (lf 1153011674090078222) (lf 1810635) (lf 1810635)) (node (lf 7852630077) (lf 8781713133058793504830) (lf 7852630077) (lf 7852630077))) (node (node (lf 125905692598437) (lf 8053850142) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 950357389318963242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 6272640672762163413028) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 15772000427) (lf 1144024268058640456) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 1152998479547695112) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429734148749317144652) (lf 7674692302657953431590) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3473761))))) (node (node (node (node (node (lf 548871) (lf 3195235) (lf 548871) (lf 548871)) (node (lf 8633913990596238000266) (lf 1144026467081896012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 1152999579059339272) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823917) (lf 8560145025396877279270) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13490004101) (lf 900827139132686376) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 918844280247222336) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 9002947931467330224136) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 882806693980307506) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691241495) (lf 94569274605598) (lf 3691241495) (lf 3691241495)) (node (lf 102816351084699) (lf 116556286394452) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 828759097989267470) (lf 1826971) (lf 1826971)) (node (lf 1711431637323710524) (lf 1153035866970128452) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1026913085091496068) (lf 819749701456150568) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6912811079) (lf 950367284923760682) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 7674593222366639472676) (lf 15906676933) (lf 15906676933)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 8855274924974350483510) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 8560027915313891016712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538450182222) (lf 7674692304856976687146) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13624500363) (lf 100066497658934) (lf 13624500363) (lf 13624500363)) (node (lf 3422855189) (lf 113257751363648) (lf 3422855189) (lf 3422855189)) (node (lf 729171) (lf 8781289767206029213708) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 936852088934760508) (lf 2007157) (lf 2007157))) (node (node (lf 1777801) (lf 11543707678) (lf 1777801) (lf 1777801)) (node (lf 35738356244535) (lf 1004406080123928584) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 1153035863346249742) (lf 1810637) (lf 1810637)) (node (lf 9445881521099734106334) (lf 1153055660998295662) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 26940786663461) (lf 1080956277062369320) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 1062965522482430002) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 7010564478907416199204) (lf 16040911047) (lf 16040911047)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 11879637135) (lf 1080963973644025910) (lf 11879637135) (lf 11879637135)) (node (lf 131405532684431) (lf 8560054936911655288840) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 846777896827060272) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892706443) (lf 131952334995520) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 8855365006862502707272) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 1153018271025725452) (lf 1728663) (lf 1728663)) (node (lf 8523817079) (lf 8707718990081450033212) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684845205) (lf 1144016568389681182) (lf 12684845205) (lf 12684845205)) (node (lf 35738356260913) (lf 950352989795991572) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 7674638249566820237332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 128104984289447) (lf 8855392010868080934952) (lf 128104984289447) (lf 128104984289447)) (node (lf 119311039013001) (lf 1098994320172548156) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108608430249) (lf 8560145024297365651492) (lf 128108608430249) (lf 128108608430249)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 102265520603166) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731369638) (lf 7822338323837052616762) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5436448841) (lf 140749837500424) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107241) (lf 1153025970023153712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 113260637192270) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 954875277631717452) (lf 12416639145) (lf 12416639145)) (node (lf 1777865) (lf 8707800028486463782924) (lf 1777865) (lf 1777865)) (node (lf 2056315) (lf 9003074060844199149628) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 954875276826345502) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 1044951123033391140) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7674692292762348781588) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 8560081976655523119240) (lf 109962706092096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893197963) (lf 140753326932063) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 1153014974235623462) (lf 16040960235) (lf 16040960235)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 130304007577771) (lf 1144027566593523790) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301381) (lf 6936642379230459625480) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218402152620) (lf 1153035864956862502) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1006739467) (lf 107214598930486) (lf 1006739467) (lf 1006739467)) (node (lf 92487031319406406267060242) (lf 1080973869248479296) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1728659) (lf 1153049057083326472) (lf 1728659) (lf 1728659)) (node (lf 9445818464107209818288) (lf 140749837844530) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282159251) (lf 918826688060915742) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 131949449314400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056395) (lf 1153019370671587342) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 8781695128555888640080) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10847144912192706764834) (lf 94569275064360) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503843527) (lf 1071972721200316458) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 7674611236765148987428) (lf 15369543845) (lf 15369543845)) (lf 3162411))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 954863182198341686) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028331806735) (lf 6272640657369000624136) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 1153025969620500522) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1207006482449645572) (lf 954865386523361338) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7852236837) (lf 116556286296128) (lf 7852236837) (lf 7852236837)) (node (lf 778263) (lf 1153002877862707212) (lf 778263) (lf 778263)) (node (lf 8121131093) (lf 1098982775032021054) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 954863182198259742) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 1044957718224109576) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 6567779561946705330196) (lf 778271) (lf 778271)) (lf 9408965512754617893054)) (node (node (lf 57727649128487) (lf 900812290893873192) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 127558315606120) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 846777896021753892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 16040468623) (lf 900822184887844922) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 7674638242969750470664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 1098979475960266800) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288457229) (lf 139651063988288) (lf 3288457229) (lf 3288457229)) (node (lf 135802505339063) (lf 954873080219074632) (lf 135802505339063) (lf 135802505339063)) (node (lf 1630359) (lf 846777894411141132) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 8707746011679214305340) (lf 8523800631) (lf 8523800631))) (node (node (lf 1548429) (lf 116553870213150) (lf 1548429) (lf 1548429)) (node (lf 1441187619047702576) (lf 140751649538068) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 6936777493816350752788) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 101716705222821) (lf 1080956277599633448) (lf 101716705222821) (lf 101716705222821)) (node (lf 7969930299079227113608) (lf 140752455172156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789159081) (lf 8781587017975575740452) (lf 132506789159081) (lf 132506789159081)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 109964249595934) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176328683662) (lf 927843784262795322) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192777) (lf 8560136001704948105224) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 8707800048277673082928) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013723795) (lf 1080980471888609364) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 1144026463994642508) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007699) (lf 1153049057351761932) (lf 1007699) (lf 1007699)) (node (lf 8523833403) (lf 8560226103384309628990) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351843) (lf 1144026463994478622) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 950352991003951142) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1153025968144105492) (lf 7047258149) (lf 7047258149)) (lf 3408159)) (node (node (lf 1342104577679573002) (lf 11543511104) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 42336231399437) (lf 140753864745076) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 1153018272770555942) (lf 16846282987) (lf 16846282987)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 103915460059277) (lf 11543707744) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 6125057697579801018376) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994217999302828) (lf 1153051258119880742) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2885804043) (lf 112161730093132) (lf 2885804043) (lf 2885804043)) (node (lf 837769598262853778) (lf 954875276826345536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762089264516544363790356) (lf 6051171644292049518604) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679219) (lf 9002857882564526833714) (lf 7852679219) (lf 7852679219))) (node (node (lf 1515671) (lf 1144006672784883742) (lf 1515671) (lf 1515671)) (node (lf 1548349) (lf 950349690455752712) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 8781496933888400261134) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985975) (lf 1153052360450097232) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 12282306727) (lf 819747497601056808) (lf 12282306727) (lf 12282306727)) (node (lf 1646665) (lf 950362887279837232) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 828759099465662500) (lf 7449927719) (lf 7449927719)) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 1144014369366474806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929432590) (lf 6936723444023752441864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 8781587021274110623786) (lf 16175194319) (lf 16175194319))) (node (node (lf 11610988677) (lf 1080971125435793466) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 139646433230912) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 7674593209172499939340) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134706416615636) (lf 1098992670636671056) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269899) (lf 1144014369366392862) (lf 1269899) (lf 1269899)) (node (lf 69823216705567) (lf 950352989259120652) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 7674584206371291693076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249059056)) (node (node (lf 57727112224777) (lf 918826689403387944) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 950367286131720252) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 1098979475154960420) (lf 62129453998121) (lf 62129453998121)) (lf 3277119))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 12819193999) (lf 102261024358458) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 6936777487219280986120) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 8560136023695180660784) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436219407) (lf 109962102505544) (lf 5436219407) (lf 5436219407)) (node (lf 135802505322675) (lf 1144024264971386952) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 7674692288364302270476) (lf 6510288981) (lf 6510288981)) (node (lf 17114783927) (lf 8707800054874742849596) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832279693) (lf 139646432968734) (lf 14832279693) (lf 14832279693)) (node (lf 1614019) (lf 950356289404665892) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1153019371074240532) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 128105521160357) (lf 100067101638710) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 1071972723750453328) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 8781695104366632828964) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457353))) (node (node (node (lf 1122313) (lf 10939531294) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 954865383637680186) (lf 7583703081) (lf 7583703081)) (node (lf 114912858317001) (lf 7674701293364533772296) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 8707908134668730171440) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243039678052057092) (lf 1144030866671910996) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 94905178124558541550600218) (lf 954876378753957966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608356753915930) (lf 1153002877996924942) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846315707) (lf 8707908142365311565886) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351717) (lf 1080980466318344222) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 950373881725190182) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 1153051256911921172) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 10994736881380117200906) (lf 918844286689706056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551661581) (lf 7010393326728413020168) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1044936279760633894) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 837769590544482358) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 828752500516749320) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584177088541573222) (lf 828760199379959850) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476770955) (lf 139651064365182) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 1144026463994478656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406084) (lf 828740406157099020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846348531) (lf 1153035865762168882) (lf 16846348531) (lf 16846348531))) (node (node (lf 1777813) (lf 109962706092062) (lf 1777813) (lf 1777813)) (node (lf 532541) (lf 950356287525617672) (lf 532541) (lf 532541)) (node (lf 761941) (lf 7674728318260832927758) (lf 761941) (lf 761941)) (node (lf 141304358953151) (lf 1153052362060709992) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15503646887) (lf 837761897721184296) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 140751649767472) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 9002803831672416895012) (lf 16577798375) (lf 16577798375)) (lf 3326257))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 12819243179) (lf 918834385984782390) (lf 12819243179) (lf 12819243179)) (node (lf 131405666967751) (lf 8781397851398063046664) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 1153055656434892842) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918828891447050372) (lf 112163272884288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512784544503480342) (lf 918844281589432392) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023641) (lf 828759097855049740) (lf 2023641) (lf 2023641)) (node (lf 134706416615636) (lf 1099008063799459948) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269909) (lf 954865381221548062) (lf 1269909) (lf 1269909)) (node (lf 140200551866551) (lf 140752454778892) (lf 140200551866551) (lf 140200551866551)) (node (lf 843877) (lf 1153012774004375572) (lf 843877) (lf 843877)) (lf 3195139)) (node (node (lf 92919941079177) (lf 8855364989270316662824) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 1044957721713770556) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 8560136017098110894116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440961))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 16040583335) (lf 900822186498523194) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192783) (lf 1153019370268934152) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 1153024870511509552) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219401) (lf 112161125564492) (lf 5436219401) (lf 5436219401)) (node (lf 9076653869361651925142) (lf 927853679867445324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 7674701295563557027852) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264583272) (lf 8707908141265799938108) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10551960982613777399830) (lf 1080973869248479262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 950362886474530852) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1062950677062189076) (lf 1925283) (lf 1925283)) (lf 3375377)) (node (node (lf 128104984289417) (lf 102266124632122) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893214411) (lf 140753059438696) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 1153055656032239652) (lf 7449976939) (lf 7449976939)) (lf 3440975))) (node (node (node (lf 11342520455) (lf 13087211550) (lf 11342520455) (lf 11342520455)) (node (lf 16174686381) (lf 1144016568389992506) (lf 16174686381) (lf 16174686381)) (node (lf 114912791199944) (lf 1153029265873731592) (lf 114912791199944) (lf 114912791199944)) (node (lf 141303419347153) (lf 1153051258790969392) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220741) (lf 139648916504672) (lf 1220741) (lf 1220741)) (node (lf 103916399648923) (lf 1080977168320561230) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056413) (lf 6936723447322287325198) (lf 2056413) (lf 2056413)) (node (lf 1711434936395595868) (lf 1153051259730493502) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 125905424130181) (lf 139646433230878) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670170696942895236) (lf 116010826154026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 6494001601647080685604) (lf 16443580645) (lf 16443580645)) (lf 3260709)) (node (node (lf 102815948431499) (lf 954875282731991116) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947084) (lf 6493893499862860808200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 8560136018197622521894) (lf 132507057873101) (lf 132507057873101)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p30856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x304464385dd18fa3da434bc3eb015d17763a9856d0a8e17742f28c850d2e02bc1f5860c8d2f19a4644417f83ae32040de8c3b0b2a0c1c62c81a502de1a5c0088013005a012c029817f009e2fe463e8c1106aa15b415182ab18da321c3d08c451f9a3e847c8828b0f260fac1fb8745190620242a385dd0c291e860748c7d0ada0d542ca88970bda081c30a82fb07d631dc15c818f0f0a1e1c39e87410f8e1e841b2828f09221a5435e489798fa2fe4641842507ee225a34bc1d7190206f461d8595060e31640b781890ace16242c7858d190631f464383550d2e0a941558c6d18222034622815513191e263a28788931b05bc0c4858f18fa16246418f9b189e2fe421283f7131a185a406cfcb0bc21e643cdc5470e962032183cf9b189e05bc1838c11009e03b47d181890a9a160c2c4858d053a32046418c870cb23f3c0d2827b0f361cf43c78fcb188a0bf47edc6fd18d93f3e1838c1102de013c7d181890a9a3cac15b80ed053a3e6c6278fdb18da0bf47e78c449fb70d1c63182c318ed3e8e1838c1101da013c0d2816f1f4631147ed8c63037a075c7eb8c3b19020adc7ea85951e561e443c985610d2a1a7437b87410e8a321c3c388090ad606447c3800700ae30142a3802b0bca178409e8c85190608ac13183109fbf18347eec5e90bd614527edcfa3060e3044076816f052e0adc7eb8c6282b3056428a4fd7988a06947eb4fa3860e3044076816f042208546368c8303f23e747d14f8b84f61e14422879a860f3e2c6228307042205f47ed4fd9804207fc14e430782de0c1c2a5854d0b1a321c1588c6d05fa0a740108206860f05bc0c4801100260c1c14e855b040d0c1e0b78189009603cc17e830718da0ac46438f7f0a4a056a7c5cfd9056e3f7463181d719023e6c0de8c3b034a313c0b78fdf0a9a16242c7817f1f160a6c6418c7d07d600841fb80bf17f13f7e2ca816f0312004c016804b00a60a6c5fc8c7d0ab63e441f583f70c2a320a7eec1a51f36313c0be8c63037a075c61d8c810b2a3f7464185e10ad219640f8878f0e7a203c2de86b11fa53f761158fdb98da0ac47e94fd9834a3f3c6318fd7837a075c61d8c810b2a063c3c387410f223f567d081f117f217841168c829fa7321c7e8c69d0d713f3e6318fcd834a05bc0de81d7187632042ca818f0f0e1d043c88fa117f2012c0c4858919063f2e2f081f09f43024c0f74f9b9f423e6c6314fc98f0e3f1e42387909f8705bc7e14fc582de06227e1c04b03113f0621587529f7f0d5c029858f06f93ef61ab80530b1e0dfa7ddc169031d3ee639e8785031d3ede0b78583030510ae422878e884b10ac27e84249f6b0d5c1c0802b0a4e0f8c2134fb389ce0f527d8cf5d02b53ebe3fa87569f5b138c7d5c52509453ea60fa8f8f8f1e1cf47c74fa78eaa3e9641a87ca9f43087c5fc8221190608746368209188a3e840b7827d030e16347d1c6fd190d3e8604985e102d605bc009802d00a6013c63e8c1106aa15cc1fb80af0ea61d5439e87450f1e1f2c0fa836505d60bc42498c59190e3e7634e829c9f37073c0b78f9718fa3e6c0c1804f1822012c5fc802d00260d540b7854d0ace160c2c4858d1902320c64383f709260d943e387cb0e7a1d143c288050eaa3e746228f9f812602ba7cec243048208f46428c051876177c2c9805d02d2151c0ca8697056e0a6c62c4f9b839e3e660b781809f2f05bc029858f03093e5640e8f93906a1df244bc897054e318c6128f930312060c62781d7037a22546404f939f26304463181cf030606042a5858d0022321c10382ab0562316417e8c6c9f27013c0c081cf18c5263613885b1112e06242c48c8304b619643468a02912b30ec2d88271035e26342ca8895112e004c016804b02fe2fe430b8f91188a096c642865314061a342f686149f23024c7c7873d0f0a1e3c0c781ef056e0a24175829718b13e3e3a980ae9f1b1d1440485469f17159c2c48c830bc219640f88f898bfa1e3c42288188c2f2fe40678c048c27184c2a586169f0f05ac02e81909f0b030c553475f8ebe3e0e42b876c9f0316042e84f7f8d3a1af27becc2518da0ab46084f799ef23c827bdc05b0b2a06427bccf250c963c9a7bbc5d103a615f411c4f758d3a3dce2bf86b698571b1c3718c2786a220ec41e87be8faf20fc2edc8310fad17662ed85490bb1304e0d781a7184d30266048c13054e30aa604c2ab055230227a8c5311ea13dc60b4816702d635f27b7c3bf075e134a7b6c4d30a2a1a7c2b286f30db53dae18983d78df21bdc2b243d187ae12f41e84f6986ae12742c583809ecf05bc2c781889ecb1c7c39c4f638be217bc28a4f6187ca14542f784509ebf139c0964f5d826a04dc0154f5b8ff23d6642687e69eaf21343fc4f5587ce11423f1c53309a61c5c28a47218a66134c39085148e9b1d343f144af896a12bc3884f538a620e241ef847708953d461c4844e9e9f1bd43954f4d87be10827a5c6f50d460a727a4c7111e8f1dd4400885e861b1b642b2430b861a144c1854f458b2617943104f438afe17427a0c31906993cfe14482bc9e7b133425f8f3b81120f4a79cc32d1e653cde328864d1dbd3cd629484d70a2e14e2799c10702bd3cc628c846b07f502866428c830c9e313a04ec09d01421452797c55f0a96013c0c44f2d82d60bbc0f84f2b81da0a6a794c16702f1) (ReplayFast.packedGroup 6 0xdc63e8c1117f20d5c24e8380831f30ec62787410f1e1e140038c2502ce0adc0c7818d0a86165c002805d190a30140f9825b18891d0661d81750e820a5c14d869d190e001c61282eb02ce1d1462282fd055e31b23a2c78f0f0a07c40f78543000a06423a0c78f02ea001c61280ed18221d143a082eb000e30940b381f11f1d1d160038c2501da1e3c3c28c3b02ce150c0c880050e8a0bac3c88f8f988a0bf47be479182ce07ba3a2c007184a03b460881750e830a6434e85418566321a0c7c007184a059c15b82c51876069c0c741238126001c612803718ee059c3bc812303e607bc2a085e105d60bbc1798f29190631b462c81a5044a05d462781b5034e32046318c3b0b460b140d1801b052d15c616380ef0535048e7c78c3b0f221d043c387c70ef2001c612803718ee2ca45958571190615d479481a50356318c6408fcd190e0aa4159874518b2304463e858105d20b1c16481231fab3dbc26985a10bad3f3661d8007184a1de401b85751e5206ac6408c63034a15fc174810d1fa6316417282a70db21b4c6088fcd0d7a127463e4fd38afe3f427d4c6490ba515c60038c2502ce3ea464385851fa63ca429f818f057215c27e9c585000e30945948b2b034a069c0d58c4f18c6320433e822518da3df42e985d9054215542ac85a10b3e316479586bd058e3f3e27184d29f53001c6128579055e3ca463681a7044a313a7c7c779000e309401b8f8f18b23e4479481a51f513f361aa8007184a1de401b8f29034a1f1c0fa83f70e8a19241b08c87072e15fc2ea4fa99f42318a7d1c6670ba93e460038c250ace15e47e94f8f9f1e32042d187c7000e309415382a918c6304464381cb0afe175c1cb8f9118fa12743604f91800e309401b83550af60d8c24886c09f1f20643bc8007184a00dc2b78f29034a06d46278c631f1e08946418f910c9609246424f918bc217f40fa83eb18fa3e4462c8fa1858a0ba27cdc07303453e460038c25054e0aa46088c871ed301447b44f8f82e2001c6128c6d1efa0a841578c59190e0b1434e8f2a9e5f0984602481383e6002c2a3413d906a204a09dc13d027600aa4c6c39707d63efa44bc7930f123e1a39fc73f0019225641a881c90430d5c1c0c41d070120361aa857709260d92404c41b081214523d1c7a3106a1e4a0c3c16f0b06061a403c5890f4305bc0c3473d8b46174a30bc06f09a517761ab8380860f01cc269428d84be31da0c0c16f009608a40c041f58bc205ac30b4189908e1e720c1c58d02ff05bc0c1400782de0c1c00382eb03120a340fa818700261774643817f1f3a08541158c59188a0bc463645dd831205bc0fa8187009e30440258bf9005a0a343a48c7d060e0ac463682110456311464185dd01260fdc7c781f283eb0a340c48307000e05bc2c481f5188a1cf45fc822918da0bc462c889518c51cf60c4858903ea31147cd8c4f0b06320464186590bba159c3a48c7d060e185e04983f710190a360c4816f0306162430b418998c61cf4183800705d605bc146858d0312004c0278f9d18223164151832318d90a360eb8c810e7a0c1c003816f190e0a3462c87a118da22541588c4510123042146c1d7190215ac0de8c3b0b2a1cf40d28307000e05bc14682890556304402781890b12163c6418c7d06aa202462285e1031e151c3c38847100d2026797804f060e001c175816f040e027c4c647a18e7a0c1c00382eb06451cf60d28307000e0bac7cd8c4f02de1e84622882118b2318c0de81d7187632042ca889518da08a41158bf91906024c2f085690cb220240f982b70f1e0a6439e869d101e321c35885bc912b0bac1778c7705860a6414b869d01da321c1588c1090431e846228307000e0a241788c6d045208ac5fc8c83012617844048c62901b17f440c873d0f1e07ca404cc45034a06f40eb8c3b190216540c78fc903e51e86183800704220c74636474b8e9620823abc8450f090c1e0b48c3b060e06f4631430782d631140b781f50b1208540c141f582fe185c1838c86800f001c0b781f50b12060c0c3822b009e31b460882b10546321c2b8cfd118b107d6003874918fa05bc641817f190e177430b8307188a07d40c3802d00962fe404983f71f5107d6003817f190e185c1838c450bba320c2b8874918fa3e6c6278583190219640fa8bf904523f6a0fac09307ee3e240fa474982de014c2c781868e8b15c41aa803907ee1ad41b2461799063e6c627816f1f2e060c0c08c7d0b06012c6408bf9084a19641fb8a030c2e2254130868c8bbb05fc6438c831f36313c0b785df0bc2321462283070302012c12d8616860f05bc1088c6d054a0ac462c8c11009e03b40c3854d03f20a720bfcc831f3605bc2c68183030e004c016804b00a6013c5fc8c7d18220c1c0bf85e1188a084463682a318b207e47ce43079906313c3248659014232042ce85d282ff320c2b983f706aa16342fe881d103e1d143a487cb0eae0d9424880af012631141088c6d05463dfc62c400798c60c1c62c817f000e084463682a305170474608400782fe075c64081bd187616541838c59034a31147eb8fd505161e443a087870322001c2ee8c830ad220322eec1bd1876075c6408595034a05fc6228fd50f221d043c38191000e001400087930e8a20243c7873d0ea60c1c62c8fd7051605ec0be822b045a31b45fc82a3054a)) (q (ReplayFast.packedGroup 6 0x137c28d8fb89f5b12247d647a9857a0bd43d487b1909a1ec2823c48706be12523d3c8570f4d18ee31d902aa08b400441b47ef90ae1fbc25b502b8da21b542b25023865a41148114987930e263a804d00906a1261e4c884df0a52261c4c58907020e0cb48154fab89123eaa7fec4f51ff941163b68ff586363fd2821c5170d663f8a3e1c7c50f851f8641887e09e8f14bc19c8f46a0831ac43704f3f8d923cfa81fc711200614e281ec5b30dc53fee1eb8ffa8a6b13742378534a077123428a4ffb867a0c3c18882931ff540e604e802aa06f12c41d450358dd23ff27a3c6e91e8e3cca80bc4dd08e214da3ffc7bb0f82215c400876d0ffe405c0af47778f8a1dda819c2bd0f5720f43d550318bf63c92817c34d0dde04c43dd8fd590ae3f527a3cf471ff9318e631815ea05b0a1c187502ba0563ffe3dd87c110ae20043b687ff02be13b429c4ff7865e3fdc7ff4c45988a2152815c31f069940a63198448a02340443b650278de61bc42b25007891a1bc435247758eea401c1a744a38912148c25150258912128a811c1071fcd40862be860ea03f0f64214449f8912127a80ec8010ffd406e0768296a0331bd41914fa38b3a15f47d15017895a14e2320c63b0c82159280ac6350e4d404e375831b0e053f9618f8fe4a01b14b4806501190ae1fda7eac52d1fa9403e18e8702a01b14e43fb88571fab1db442a8fd4a0173cd41a690098ffe401e40087c0a00b0c7c61d50038fee400642b88549fff14b4367832f0e213ff629686cf06721c427fdc2050ac93fe63888ff790aa3fd642b87bb06993fce198852f0a3630ec7ed884b095621343fc85388edf04c4375852f020e0a2419982f50f6221343b7815e9fe31b3c1978fda9fdf03fc07c802a9fdb0e241ea4feb9eae1c0a7f4c84d10953f9e29783290262057a3f3c7ed1002214438147d38fce21343e94fe58e063d5c79a47e9907a1fa27f1c48709ae12647f0cf5b1e693f6e29686e918761c447ebc84b109a21627eac15f096a1c427e6c3410e513ee638185391eaf3d5c4254f9b865a0d3429787bb0f7a215c426876d10963ce427a87029f2320043ba4f7d8a723cbe3708c838ffe20044204c63869a313e3b68c4590ae1eea61dc6e90e0505e601f8178980b138c29284a097f3148c1b384a0965716b42d584d296531bd436b8728902705c42d68f9a8f1f15f42e9477d8afe174a3a0c5811ede175a39ec73d0ae315c4636473d8142316400382a1184915c60508c59000e3094153874081430284631454182ea1a8416c88130345107e2f2828a870301ac269428b812e07ca091c2d909a502860508007023a3df2050c28b058a30ec161857105260b2416382eb0142001c61281671f220bf4622854119063f2c3c988350efa048c5fc8155000e30940b38b291656304401d82b302f2321c0d58c810afe1cf2091c007184a059c61d8fcb0f2620d43be878f108a00dc049812302f206ac6408381083d15060038c2502ce08942a0815517f200dc60281ef0f2620d43be81790356320433e841e8a83001c6128c110f0a1502145c007184a313c7978c8705660a2a7c7c42b0ef13cbe0ba869d05353cb60ba86a305351f363fa87cc980b024c0478c4504823012642c7570ef1107e0038c2502ce0a140d281dd190207bc2b787931f2605e2206c40d083e1452627c00701da3df40038c2501da304401d8571052a0bac0b38f9105fa31141598c870f0a320c7e58793106a1df40bc8791834a0ba23c2c5850d711cf60ee87908ae3001c61281670ae20adc1628c3b0e7a1e14640856f0b2a06ac0bc8fb90ef11e162b882c9058e02840ba8b29165607743c28c870d3a3e742bf80ed0f231af429284e51faa12823c2c007184a0abc1598c6d0e83052c608473d82ea001c612803b006e30445fc80ed02aa3e7463682af190d1276205851487031a14644428d8b3e15920c7c38d005506261aa849306c502866278007184a02840d38c3b034a0b140ba81b51902168c0d1807100e6006c5948b2b0536153435084d309ce175a050c175000e30940b3818f058a1d0417580a1188a06241c0828d034631b40e58f9119021cf434a869d190e12743bc88450f1e20143c88785012e3cbc642449d800e30940b3849d02f11cf60038c2502ea059c7958f8f1822321401d826102f230143bc8097108a1e3c0f74381800e30942aa85a90b463214640856f1f1d0626175806d1e5a301434e8381190d0286627818f0e82095412882fd190a31dc63681890c9202843298c810afa072c39e4f8f82ea001c61281670bca07c43c988350efa05e401d8f2b18213cb61628c7d82ea006c14d4381800e30942bc8167012e07bc3c988350efa0e040bc8c6d093b0acc24e481380360a7a3c2c5e50b26204a146c3810ef221143c7828d012e3014130825d190a31dc3a2c5e51e591d060c782c50ae305d40038c2505320a5c34e80ed190e0acc608418987020d1c3bd818904f50a360038c2502ce07cc3c885e505de0a34642418f800e30940b3818f108a1de41c08c6d1f2205e401d849d806e30440aa8bf88703001c6128167062e0abc643869d0702320c2ba81791efa00fc63e858b093a1af21c0c1750d3a15c40038c2502ce2ca45958585070205e47be857b0ade3cac63e8c8105920d5c028849d1ede0dfa1c0c585000e3094016803f0076) (ReplayFast.packedGroup 6 0x1a8c79550dd8c6a1cba86dc4f10dfd43662878428a1af41544ef50c98dd21b1c86450d5818614aa869c7e10ee54346221872ea19f0abc6ee50cd8dd21c3a865c4b50dc1432630d870ea18f011c020842487f713cc1fd50c589ea14b2101c2030621430e04e80be9ffb3e0c8008f339ffa3cca860c6d706861ca2830c0c101864182315c3e50c56112285fc5df0ad216fc85ec5fd0fea204285dc6c70e1d42e63f986e0a16f057427a86fe8fa71f4c24a50b1816642c285ac6ef21671b1c29644459ec611141f4509587060e2484a50b187c6108a857c6c7207d42b61c28432a12b42544f54847808e0dea088c111108d42ae28b86af1e6a3d6e7ad849490671e9c79f4497892e3d643fc85368e9b1d3441950a98afe3d0c853c5550d71429636390a38dd214b2330c5fb0cc142862c5837ca09b413424a46c187be112235dc6c10a9a1aea84ac3db086542162798432a0eb15bc79450718a2e1abc29b8f5b0931405e36b87289fff16041be4fe5832e0b8a7eccfd90db93f8e0cb81e89ecf014c7b34fd989620e927dac5250912415437089df0d8612c4363813913ea14cc7da4fcb9f061fdc29e4fb58dea0cfc28a872f07b21864319843113d53dee1ed84309eef01441be4f61880a145261fc00d0ea9304e1c483cc90af010c02384a0909b01a42694847821e00aa422c0511f6920f67bb85d88a5714ac84a483b8a363f92294c5291ffd1ffe29487fe906b04c483a483184ea41c2415c5171fc520a62988f6090470ac4842481b88f630fa40bc529202d05e62bd8178851705a4145480b835a304a402c0231fb11f160d88f7a8e2305ac7e541618a5e05820c6c169031914f6294853c851f05b4147419182d206420cac169032907ce0b581f283df05ac0f741f182d607c20fbc16b03ed0d861aa836086c70d541b1436586aa0d92219c52b086512662438498892b121c24a453b8a5214ea296c52d0e210596297816482bb14bc0ae41638a5e058a389c52d0e251c3e296870e886f14ac21b44318a5610c221ac52b08691ed63e287b4801b20d4006473f908e1cfa3e4c8470f911dee423877a8feb211c40d47db90621f6a3b2c8310ec912de41e84b68fe720f441d47d9909a1f623d2c84d0f4913de42b84f68f5f215c3d747b98f7220aa3f8c7b9102d1f3e3dc87ce8ebb1fd43ae47518fea1d423dbc8290f6d1da641487688a8f21142a3476b908a208a2a3c8050a8d1d0e405854689ef1fcc27b44b78fe212da099c76b026500363a1800c9feb1bbc0988ff4832705a40c945358a5214d284fc57f0d714276083815f8a5e057a29bc5290a6d406e34e80ef058e0a6a38ac52d0e293ce62978f389f3b05d480d4c05891230122a0c5ab0a81203601e880c883f05ac20f4f5582ea3e727a7c5331e9d3d2e2988f5498b305d47a5437986ae0de21bfc35706fd1a9624686a481e3123c078418582de06120d1c1710345129624484a48943122425043e986b60fa21bdc35706f50df61ab837c889714c4225439586b20e52103c173040d1136298844c889314c4224444f8a62113a228c53108a11cbe299872e8e4f14cc393472b8a661caa612c007184902860508c58853b05d414e429f82ea0a7a14dc17505350a5e0ba8296853305d414c4f2b82ea3caa394c5330e511cb6299872ca00f1b44803509b808e108a834c5f906ba02ac1fb906913d142661c584d2a12f11a42fd8f14a12b05742798432a1270f6c1fc509187be109a847d0450dc142360cf85aea11715fc35b90898aaa174a843c5310712134a842c2b31b5d420e1db84d2912b0d742fc84248f9722543e550818b0617527e6c5330dea3f3283fc5fb1dd114e62948538a0fb1b243704c45988a0d423b6c4ad0ed941ee3dd834e8fab20f43ea504f8a5a1bbc827485590ae14b442a8710a02b14cc80a50798dde14b419a86cf0e21403680684ad09563d2283bc48f09a5407e2fc901ea0eb137c3778337201941ce36486e2892f121c24b4c4f8a5e313a3b6c52f06a21eec3df8857107a1db441d815f096a1b8a838c5b51cf520b641d883d105941be13b8e7aa0db030c4f5506b80ee09dc07250619ea627aa3a3c00d0fea1d1a799c52f06723cca828c53320a140a636186c909a604344e94c3f871240a2400d061107d1fb640087ec8ecf1f143b34c29991a30a40d58c3e8fbb215c3ee506988fa10925fcc48917f1419e2dc84e100f60e1422e83a8a0cb200c831c7c306a54186331882f906220ba82fc47b1ea1318e2978c6290971b8416ec2dd109541767a090551ff33fa43de4ff5866e3d262968f489efb41343704b298a5a3fe24c8c4df0a52146c3588f7c93171b5c299898a931f0f7c28a498b867e2ca24c4c6e91fe9241e4c8898f1316241c4c4905b86361bac7fac6b11f71261e05580e0920f261c48386d70a663fd4594cb290dea1cbc4c9c6350e75241e4c9898f1316416c1988906a0b7264436384df207d416626f8f350d663cba7fac9871fea0d0c4c94ff5864a26444c7898b0a521b1c82c89890dde3fd43885059867a261a81fc5290a361ba481f42dd909a20e216dc2db09a20b7282bc7f9109a212c82ac6eb0d62403a81bd0370db93d267a4815ea0a7121c3578498a0a30cfc5944ff59fea2152827c6c706563fe2627c15f189e0d42826cf591071412e35986e0a0931b1c7ed4fb98a52))) (q (q (ReplayFast.packedGroup 6 0x11fc8d6c69308861a2a8d5c04f00a6128289ec525093d3d3e19286191e9d449608386c909be0ce489e91250a7146a63228f4e87570d741d551a785321a8c3508728a34b034c68c51a38d72162c25051a189fe140418850458dc24114387519f87ce00aa5fcc4e317f146762f583e8a337138c1ea519981e200aa8cbc049009a128286fc31121be0c2a8cad02b0e59452e025914aa3271bac3815191a04e18ee394863b0e55463e73a80d919d946362a68298a31716fc8c4c7f10f05461e26084cf07a546162b78f29190a06428c1c01305354606060818b04d11dbe18e876ea2ff1ad4415463f8c7e0d828bec6e105ba1c1a8bdcf2f0a7145e62218480a2db0f6c21a4f3f9e7e45b4873517783f20c2a8bac50f0e5535461508d509efb1abc7be51738c6a1a2a8b8c5fb0dd61c127becf7d09293cfe0838f3ea2df04d414b516d9f221eb28b5c6b10dd60c747dc51698a3641e23f3c7e70931081e103825b0de61cba8b3cf191d3e0aa46e951659f261d5283cc6b120f1458e2c68fc4a2c31acc584515f8d6629128aec0510bb9456e2758538a2b3400c29b51578b42167c2695153a2a6112a8aac5170931454e1318448a2a3163435e514f88ee108a8a6c16b02f144ae8958536a29716241168fc4a293145c87151478d621ba4847d08f0a5945163708c83990614da8a1c6c70d92292a8a0c6af21c507be04b81eea27f2db45e782a1175544f627684eb1e9144ee0fc8310a27307e4189513781863462100c2010ac941e64259054a0671b2483c8335051240cc42d5135871211ec1ea513388ea14ea898c32d020e14a41a6510182724402897c36f020a3012896c74b0bf944ae42a87f6a023404488b512986d2181421051279fd21c0a892cffd0fed448e23c844ca2430d6c28a511f9e5e3cd288ec6350e59446e31a8f4ea2330d7421151178a2e14da88ac6b5201d444e8138726a2230ccc09887f71f064272887c6b121fd44363d687ab1f223cce42d8f32a21704c419b86ef2019442636386e0a20f065c0f245cd8b8e17342b251058d62284a807c6eb201d1d0e3a187cd06c1440e1ef824f0891440637a830ea1ff1ba436386ff0dba192c38744f3818613cc21a4205840a0c4287ec5270a2943ee0d98e508c7f1f3c3c146398c7e18e42b250f98b0e0df24f9c7270e52186419289f3086d43be1ca84d2a15b212437f506b818642b2814c00f01953ed637584f693e71f943bb816093e312dc42d49ef86ba10a24f5d0ef02b927a63588eec8f6b0bd43da885293cf0f8c21449d38d361ae248ec6f50e5d22464f989ef0a36274c4f384dd0a721fec3ea87f313d2247427284890d6241ac23888910996133c7da4893a1c2056a448c91d0202139429290250942162c1ae89ef13ce13744f884891122224c0968077010a01fc1d38f5d06fa0e0c1c289eb0a6211e41ef84d30892145434c86331ec616941eb86fa9f6b40a437049e993de146c48e84e5120e040429290250d4e274c4f384dd08e2205c3fd87f30faa40dc4f949d3923a14942728101204a1a9c4f7851b13e22fe44f4846b0a761fdc3fc87fb0fba3fa43f989f309be41f47da89d2a0d70b9c83586e0a1ef0e2422450f38b6a1b924f8c91d020227c2251c52309461284353835d1fb127c64f789f10a3624742728525094240941ae86a713e6137c87989e917f2279c23785350b661fec87ac7f30faa3f62879c51b08d214dc3fc87d91fd2436e2fd90db07f1435e428901d0a754256026837a9e9b144421349f5818605824f6c37f0b0e109a4efc4791e9924764f789ed09ae24744f38f350ff61fcc4fa847113e61abc84a87f91fd2145c35d905513be1b8476287350dea1b0c36489d31d8a3adc19f86750e5d42de19f872ea06f01ec2dc9036a12b1b9437085b90d92241c17389d28d4b0a4c352506d8d9e428a835c6c913a541a61ef845093eb27b44f784d7123a279c4f8846f0a2e14dc3fd87f30ff23fa44f9873b0b661abc36e86c70d9227d44e9905121ad41862c785dc923b27bc835909513da41844f4846b00ee139c28b84d70a6e24743fb87f90ff6200c7c187dd1fd21fcc3b3906d13e61abc855835d21e60f3423d89eb07b6030c21980e1096641a485b50f393da27cc35785b10dc9418623e85270102021c273851709ae224444990610b620f0c1db89f321621abc0158539091e1fec3f986dd0d8e40a429989f4a0c32474830812508fa149c04084e709ae27cc855835d21620f341c489eb0196118468850f18fc21ff2877c4b3086542564f684e70a2e135c48e90ef13d211ac29b87f70ff61f743f989f30d5e42ac1ae906d079e0f4c23d85b113d61b7406183db096210ca836c38920da4252877c4e709ae11f4877846113d60e241e7835d215627ca877c91d20c211f4273851709ae14dc3fb87fb1f061f743f989f30d5e42ac1ae83cf071243bc4f550e7866604c484e506b93de27b44f8847513e6135c28b853710061d9c3fd87f30fee1f747c1873b0d5e42ac1ae906b13d2184c2fd86bb1e4941ae48e906120d6247483084e721ce11dc4f590ef07a616c436e84b5096214aa877c383219614aa873c52721ce349a876c61b21d710dc21a84b309e713cc0ae50e987121202835c08920d6241a873c3cf21620e341c480ca9e7f0ccc79f50e5899a1142871cf7d09314386026837ca1bf) (ReplayFast.packedGroup 6 0x1ae4149830ea5133efc25252878d4e4a16272924ea5070b7436f504f8632413a909c32d065228aa49bd213126e251a940c31f069a318c3de84f524ff3fa493ec31f0d621c0a93dcff9069d30ae1988855095a30aa3b6c13106521db4627527984e6241a93bcff906a549d61988c6309ea2ca2627c1310652313a082c0fd020a00aa42ac6c706620d4462787bb09ea2152939c6b10bf61c02622c32b188a4922938cf832002058427a90b2a4df24a40618a0ea4db0b7437f526b8b8a172c81352698c6a0d0c136526786821bd489d52658d921b1c51b513b82720c8489d504d89b64132931c249048a1cba850cd7f09ca428492752619d6a3b041fb8cd4a4bf152c2a985d6a4bb0424078525b821601d292cc13707ce02a249bc329126d495e1ea83cf24ab16042ee525380c60104045516d86823f344c9891ca09709cc4cb42f19c723a7c1788edc8fa704d40ba829f0ac23d723a6c4db2095198e8b6874d0cc50e963e983a48dbf1b7c25586e4a4a318dc87b4fdb8d8e1484358831f1fb5200635984db04ea16d440090f2a09b41343724fe582623ed27a5c3430dae04341738fe490cb031c7a5486390c62194015524f82023eaa926c6371ea1492e18f86b1109545c6290835f1ef924de193832b126d081e29091708147028c103503d89ba40f2222c4fd088920ee35a883a91cb17b44724b5982e22d6219ac32f066942ae26b90aaa39716748e551bd808a46f2858c5272161206e299881a82f3059c0bc449789ae145c24b52498dde0cac85952478dd20cc480652458eea05828cfc44f089a0e448cf52438a6a11bc3fe882f0cc93f3e2448fcea39f1454222c0a50889212e363884b1875472603483b10729384e1ab85610a9e149470944318dde10c282bc31b22e136d675f8ea9055e36d23f3c6b50fcd3c3e3578f249aff14946bf4d8b9fd230ea628c6af1e4130a66288c29036206dc6c54f0d86ae15842a784e51c271ae424f4dd7a0ae47526c4cf0d1cda193c7874c8d83a20612628cc8d1c2606a46eb4c3d8a32473a60bd1c911f1202e60b8c51101636240d98c3ca4830cdc91fc52d247b12d40af43038606145290ec4e706ae0d642e78f3a9bdb14cc24583591b3b1b5c90e49f5866e27d26bfc4e51afd1f6e3ed87fc98a3305c6288d9d035237b291dc1d32471128629284a0a43b04342695011a022057a472c20f0c21237647288dd06be23da330c46d0cc1304e23d8c128e0f065c19e82e28bdf16742f785648e031c042758706a0e3137c83851c7803202fa410c9ab121a0ce44ca4631809a161c410462d8c6218b42b24b79832e0b825b4c531238d2d4e2988bdd17d2471c59f4b2f82ea05cc1894b1b8bee15923e2c1690f892c6658d8b5316d206c458c4b1b96f22c6c0d58b2e96f306a40db8b789643487459051c38096470a91cc583246f012c0c252358bca07c2919cc85031948c62998734a4470734911522f8a0e141489d520d83fa07ec5ac920d0345487690e8b2f03662da290ec1b524392e562d18b5c8b5316a40d14b5d8cf21e3a591cb9516ba06cc591522d8792022a5ced20104d52d662ab81a100552c865ac8b21036e2e72915c5a3034548a6033806304d14846299921124520cd4902d20512ad48a69088533125a28dc913c337143d48963c9859700ba1e240ca41f58ae607d2911c5a32443019c0d1521f8bc207ca90ec1b916312dc690e8b71164206a45ac521da43a069c0d68b18a43b2c6c0d98b52a437177c2fe5219885e3d1290bc0430115485690a921716a606d45bc5217835e069c5b4521596b22e740d58b70a4234844909c331065e0cac49552118a6648445158329126d48462998327065a251a907c5330e6d44e628385050a6644e41a2520d803e1592905c337135548261958916866b0ce419a8938a40f016c8f95205866629728f0c5e123c1480e04b81f28327016c0c952018a62026c8f351ff8bca07ca8fec65323f7164c2df430186020d128fcc05d23e547de19889a0a3eb01740c851f38b2e06428f8c64923b547be3018564a3db026c06551eb80ba16540c851e988c211d44df511789ae445a8f3c06301953e3e7c781f2975f2ebc5ca81b516b93aee6db8ebb036a393a625c1b5036e312a8f2c0311e513e562ba91e31f2a17f28c5c5930ade462c8f1c0371e5114fe29f85430bf9478604981f29a9b47846a682ad1b45478615182a11a613f2e06184611f9605828efc4df09ba2b628eecd5d1b620a9c74451db8bce1832317c62f071e11228ecc52307be11e430283730841475e1e18581008e0dfa8eac4dd0a79474e29380bd02b5474627085b321e910c622f861b10ba1c3c25584b10a6e43c4218485d90ba217c3f0901d086212a429b4df1808e16041e1837c9aff04042504c319b6631940d48df698370e5c2e84c17983606d40d781b9182d306e60d81b7035630c260dcd7f1835316e1cb83609867316c0db81ab1865316e6f881a918b5473e26f8469228947360d581af1b31472e333878ea39323f42d988d2a38f106424051c5803a007c81551c38b120612717c2f11c5d47068a2887ea37f1d9c401501189ae4042641c2a91af51b8e64186e29aff06c46bf51bd83a23e628ddce8d1a9a0acc6d151b98b3e1b6a8dbc4e90a6d46d6395872d0daa409a89ac5cf226946ce28c8536a36314642348536a35f)) (q (ReplayFast.packedGroup 6 0x1fae10992b68bb71fac5188f3f14ae4c642ed47aba5a640ac8b645db8fd628c479f8a5702721ac408386c90bb6139c2908ab70e6a0ce481a914710b2216c26d8fe90f562aac4488c3b057a1494080924f06420a1c15182a102b64b8c69d47eb821a176c27387eb14ae262c7828aab09b61aec2ed84e7021a1fac52b86b10a422adc39a86c70dd23df4762914125664114425926d07ee0ab41928619062e33d46ef8891043e084c94a4f058bb6139c08687eb14ae35fc927858b13a64d8c44847eb8d6214848bd900f156e212429986d70fba1fac55586bb090e3f941ec83db1546421c40d873b17d91fae2448fcf210e0e0c9aa8aa28bb72a3427083eb0d62176c4d287eb14621b2479f917114ae2aac09c852509ca04048508891232e20fe190815a8bb7119c270807b0b7241343728aab075720fc6bf85db07551fae3588a8d08ce14841f582e726de295c9b88aab0d760d7c3f585b31566224414192fd1e163c149bac7350cea4dce36b833f12394dc629284e50202428442b9366a6df14848bd8f4b156d4db641b88430f4e1f0c15e82a306994dae13a85b50ed94da62c383788fd713843f55367821a0b9c096517d8d9245f29b2d35f14494d8e19e913aa1730cc43639275069a12b485c87bea6c3043404482e71ebd4d7e2909012a6bb0d149adce9b1ade0a9c6e4535989ca493c353935782620ca418c9353095a318a9aac3db01864cfa9a9c32902620c647a08c63268e1efa9a8c13106520c649224ff58d8e49247fa885b095a42e2835c16321a64cfa7ecc4e120d51fae24a87eb1eb2176c41c8fd8a69f16d436f534d8d920cb4613cc270dc14d2e2fa83e8a6930f5c28a50a5866242929a3c4b521714d1606983a6a6870c7c380534186623f6a99fc459086541ae83590b90fbd41ae23383db20d50b1e16384d2a2370d0488d418f86b2063a99ecfe90e014cee35d86b1063e3aaa816c6e7064a40b299cc5f90e014cde28e9046a66b161c2be83cca6671b5c1a1872ea23b1b5c1a1911ca66302c4088475f8ebe038a997c197050249a2996c6d706861cb2995c6e90dd62972994c57d0ba14c9e0838c62a64b19a4134532386620cb4525531186524c42986c4ff26194c863578702a63f03cc974531d8a22056a4c9c72913261cba98dca4b065a4c5298cd26711214c5e1908a18a62b1484940482d862e0d3232fc6df105a197a989d31314ae0cc453f531386520cdc55b5311865a2892987c5510ac61ae2986c51302b54c2e02592b4a14f152485353099d560ab46db4d4d9a9a36bc74282a71ab11ed63da900ea60f153c2b086b8a60b142422853039656068a96dc54925b54c062a785570ba140ce3599033020e291291bc1d1246d4bfe08682e29757083c3094b6d85c60b6c369829c96a32db45a882a7175541860299060a5fb0dec1bc8fbf008e16040f552fb8cd61c9a97cc54b0aa6174a886d10d06720af297bc3c90bb140ce3598b0914ea40cc52246fb8a96153437d52f5809a056a95fc0ed0539224e29284a51f5a4afc44952f393a61452978c6a10db54bbe1de885706f905160a28514a5db05bc0b9823088030a846db43fd87fa13a420052eb9ade0ab46e452ada57e4ab2972d2e50b0e145437c860c9fff0eec7ff52e989b6414a973c1390dea0c42972c5870bd61832971c58d0426274c18952e1807e15ec1b192df8f9a1e040bc52dd8bda183296dc5530c191f9e37587e6a5b31bf478e52d78d361bea96ac19903cd4b4e2a5855b0d714b4606184328f0b4af43c252378b1a087c91b52cf8442184a966c2db05c6043c14e52cb8c8a1202964c20d256d4b1e02685dca58b1b5c39650ad8dd63f9485652c38dd61ba453f4ec39ca23b0c3298ebca583089c30944bb8976145295fc5850b0e129295ec54d0ab618327f2c52f1fc92b3626d84e115994aee22b91b2a57316247e2526da4da1b8295bc09f017d4ad62c687a0a5671b1c8a352898a4a3eb494452b18b0a1ada799c6bb0d623b123b8c7711e654abe1c88450a55b3eb41be84a4a557149428a52a983f209aa953ca5f0b722672952c53107123f3a950c1f904cd4a4629291a3a3463eaa826c5b90a3a0d7c826528f819200aa87ac6c921e94946345863708fd49367ab900ea2f71ac4948900ea23f11ec92650f589be1b82874c7fb0fe6137c884508d8c021592314c5150c5218cc1f449f3866e42d2463c47b24a120d61e990e907a1119655984df0a32254c1f5873b254245ec519810d106a2a3c2328f5b0a6e2ab43fd8d7f0a4a139408090a106ba215c87a812d0b720b9c4d34835a542146427389f31576447c5568d7f249e162c37486c709be232446385391f7220d43fb87fb062e296480087f302721c3c36e8ffb0c3216c436c838b2119447e95086c709be447a4f9c4e7021a232446385330dae414452c8131251e12246bf924f1f9e421c2c5838307162a948138457018627ca947d05114b24a3c556517ba2f64a8635792a109ca2ab2951c7fb0fe641f2950c6a70d5e493c556517b8d922acc26f851922f54a7e36484df20814a762c3915ca537071494cc06701153d6e232835f1eb614da94bc58d0d714a5618582c504cd4a4e226845107121212948c849066e4004852528f8a42137c29c848721561abc3fc8fe90fee14bc29081310dd613dc1f686fea51b1b24820528b93a6) (q (ReplayFast.packedGroup 6 0x44660d69206906f04147d642bd89be0cb48988837054a0af2871c17502e60c2a86dc04f2569432e03681a2a173161c2c2849e8fcb1f943bb815ca1370e1452950998dd213da84ac5b30b72269a835d01d0fda14dc24a84532231418e82a8a1ea0bf149c288909b1eb90e060378380a09b1a1439d504780c600aa822c52121b540d626d90338d5e41f24f6c9ed08453fd620990949fc7065c934475f8ebe0582525c51f0d5e404a383c4df13f61fe47f4851b0e061b9c40187c3069a292c3834fd98dae0d0c4c94f918dea216a7a3d33d0ff127d609889f49e730dd442b8f389e7b02741f44f39a3560152757c6412665392626f89fa984f147c9744b098b721b7a582c3671afd2bce13983528dcb0c7c42586e5242529fe26185149083147c80947ad84f2030c92242bd8d92041c15e87ad203a3e4453f4837a0fa20dc4208f83203a29fe79c84ed0a71292e36186d7144a137c79789fa948b0c8c51dc609017a109a4fdc51b0a71273626f9144914f41449ba873a90b718d4999484f83ba1762421d34f04ea418c421484b863e1ac41a687bf0fe620e494084ed18c520e625690ca887f10fc26948018c8a4cca3f4ca1b24de1eae31b868a8ee307e411a476d895a4d1a370c6b1063e415493e834d0dc229e437383250d86264a383c32513251b9636383310dd22ca2331c3291e810d4613983508bb7137c898452d8672489a25ac35f0a590eae1ed933e86ef0c7c93942bf8d6212d415f85db07d60ddc364832d0756198c37284e10dc220dc421884b1f061f0c84e834d025e0c5c8a046e5a6ae297a331d26702720fac4fd84e10dc2210c50887c3105a45021d5c32d10010dde25a82bf0bb60fac1d58663148a1db46bf90a106ee14942728101204a229c45487aa8cc70eac25a8a3b09c20afc2ed835f0a5a3d643f48839109e1b84361916d26c90eae3b882bf0bb60eac7a5935713390eae25a85db034a09cc3838a5f254e119c270904d00f61b941d58a748a5b136c28e8494896b14b42ed84b510b6198c35392850d66408c53a485b8bb614b425a93110eda041c98a85da90974d5c53a4801820e1b2426d851d21c64db4370476da6ae289225ac4b50d4e4a1415f92670d662842331c6a7250a457a25ac4b5057e499c5088d7f02023eb48b6836d0da21ae225ac51d09b612d429682bf0bb6499c331827913ae241c50a86c90b9e45b479e835d1ef9198e26d852d057e176c9a6926713ad12d629682bf0bb609cc331931106a21eec7c184b50d4e4a143578a7521ce291225ac27326220d443df87f30f763e0c38384b50dbe28942da810714f6058c06080c320be29ba331c2bf0cc61a9c942876d24ce28423b6c6b30cc7069429682e9057e139c2ed834124ce198c19689d68cc709cc0d284b51d623abc724891d0d320a1426686890d0a1aec35c836d079914b615f86630d4e4a1429686b3109514b633186a7250a1dc415f85db04e6200453a93510eda030406185b515e614b482f8b0490031acc331c7710bb620043319357133a29d408093608cc7176c13986630e0f1c1c2568c4e8cc7176c13988010ee20afc36b84e71bda043429988b314ea12246bf8fcf210e0db41c1838b14de409c061845907b610cc3f287c306a20c94331872e90031dc415f88010bb51c1e19490988cc709cc30c84b50e0e0ca431a864514f6198c5374801a6ae200442acf4b1339200628e827310024ccc373831f24ee1c0a400d3570c3218d4383880114f5212e7a589c48cc716d40618662896b09cc1a884b50f7e12b4254884a896b09cc1a88c270f7e12d4258884b8fe6411436f85b50a591dc615f86d722da0afa383c45908da14b631a864515f10afe15f852d14fe176c9ac852d057e29fc2ed8b090d664d5a296c2bf0a5a1a9c9428707206514b62ed885b057e1c1c2968ff5025e3d1c5124707857e176c38386a7250a3f8a383c6c7057e4c4c42d85db07d63fd442a8a5f04e613844ce86e126e220e453a8f59266d0afe42d85db20d62b5c38387711496041c991914309c240d44258fd90dc20a0457e88370c6e3e0c3d38a1902c60afc0fc91808e0f41ac38387718d4e4a148b0470790b641ac56b813907d61c1c584931722811c1e08684e10a3a41341af89cd092a0b9c7ac88390e0e1b82296c5db06621b1c1f590b9062e450456686e1106e20e43f990011eb21dc42968a45147613ac82351419afe4284292810125e944d66638c55019a3432835d3410bb5216e273885b0d4e493c8b084e710b61a9c927906b0bb63f8e359904f14e9216e83593130bb63f8c8a084e710b63fd442a84ad095209e4139904514f62674537808922693f8e83585db1fc645069ab8a7ea133313c25a8c269fc7176c83593131fea2154138827904e629ec7f1899c90ab1b1c42a84ad184d216e991914309ce212c81a86e1011244d442d506b8bb641ac99190992636041c52550999fb6176a835c6b10e6a04e42ed906b120223fc18f8a1906423bb485386bb1afe0db47fd506b8bb604e419890b9062e0cf4781928b0d760db46bf504b8db24262822c0c307b641aa7f1c08905ce173c7f15035a646450c3708c270fe609e4523877116213c1613989c890b720dc7c1885b14962bf408380c302c5216e3f988370ee249c40618a4090974c8c8a186e1184e1fcc139904b0ee22732383c6c30e0d) (ReplayFast.packedGroup 6 0x1fcc3fc8f590fee400437284df0e6a26ac35d86b113224c6c4f9c6df1d8a0e840928c9493574a1427281010d4e4a4458486d30d3a2aa44cd89f313552aa608682e716f112769428d7f06e6274c24e4a8b8dca262c09c84970ff61fcc3fc8fe90dca1cd4554847115163ccc35d86b1203e425436f4f338a4e137c942810109461a9c0ad85b3062e3f9455d4aa98e6a04e424b87fb0fe61fe47f487f70dca149c7998aa90d761ac467a906302b60c5c584901f1fca26aa80fc2e7203d418e35886bb0e6a046c64a80d91d0609fc448501f8e6a3b127f2c51b18752aa609c8527250a13940808f0d0d4e4a440ad8563062e18bc5544f338e6a2a2e79986bb0d622a2a799c13908e2102a549cf3314b1264655889f314a910ce52980c308c210ca24bc6e50fee1fe47f48a930d621fec3f98f590a4e137c28d89910e76125c828931717de4ba424380f3149e29649b08f33a1e6266a24bc6e50fee1fe47f48a930d62146c7ac8527092e4cac98b86ff1f7217e418b8bef25d242ac079835d13de056a5f7d00f14a9125e37287f70ff23fa454986bb0d62264439d8bed17de146c7ac852702722a2c79983df0a2a1b9c37f8fb90bf20c5c213815b08a611dc24b4f3399ea146c3ee8f8309be2aa418b815b01e6046c8298c9515622ab455080db21d92a2e09c8f329323146c37287f70ff23fa454986b11516262c4c84a8b8a361b943fb87f91fd22a4c3588a8b1323224405e900f149e264452a4a8b8a361b943fb87f91fd22a4c358852702723f94373850f0dfe3ee42fc8317203e109c0ad845308fa125e24b8a8aa03f1b9c7dc8139029228e27f2c6e50fee1fe47f48a930d761ac439a8bed17de146c7ac852709be14541ef8f3319ea2aa451c80f30236414c64a8a8b01b611f478c4aa98a3630ec7dc89eb15513cce0a4814f14723bb2549d2851afe0404353858b06ce274c28d900f149e04e451c8c3b1f722a4c4f59051216e2a24797c6330e7528e618b91d3112128ce3738fd889471f543f984e50945289e35386af250a2952243c6eb0a361fe47f487f7090e1abc8558fe50dfe0d7480f499188fa2642510c3df0899264628b8fe91eb2137c35790ab24ee0d7418b933908491b964c882bd0dca137c51084750a7928864c884df25651b964c891250d921b942938abb0a663cfc82c8a59155a04e437a84890a2a0f7c55284df250a11843538f2f0a7927661c184df0d5e42ac36e835d073216c452784e71e7527561ef90ae907f04e441f49938dd6146c4fd8f570e0926464c886e50e7628cc26f89d51e66474c09c813513260a5c23a853d0ff6276435d86b11d4a3bb41518d7a93b335fc9428bf906ba1a9c8e88a391441275626f83170642264c13c847520ca14f24c9ca270652212a4c8c6e50e7628cc26f89d908ea14f43fd87f31e66264409785130272264c4ea86c320813cce080811d1e6526464ec84750e76149c4c8832302b6102c35d86b1063e3bb24c8c4df1322276423a853d10061f0c293906302b60c5c1a9506389be14f43fb90010a4e102c35d86b120c61b9c37a89dd066242ca831cbef17da4c4478c440b8a4e12246bf928506e6104c20589d317ba1452519c6e5146611d483884df146611d429e87f91fd2149c98b851b20c604e441f8890a0e303cc0809070a637145c24a49d58e521c9c19286451f962752857c515098a2e7c394824d0e4d264e26f8c2b215e27724c8c27913b11b9698d82bd2636137c4fd87f91fd2146c4c8831f0dca1ac482a87069323137c4fd87f720024c6c85287f91fd2146c09c89910d86264c19091d30202047499d4993909649f419286e71326277298dc4df13f61fec3f987f91fd23d6428d8527266e04e44c886c90d624c5c98d831702b603cc98e5337a51a418a98ed2e9020228ba98dc4df13f61fe47f487f71f721c044f585f9145a0f7c23c8426893b149c244849d1afd4c5e05e8890a3b3067c133512381820f7c891462f891214c41ef84790c5e4762945c4df13f640ce3fd87f32065263e298898e93d7118406187dd1f0613d427889eaa1db030c8764f398b164a2a05cc0b91e714c5676e86fd1e294a3e063928e93df149c4f75311880e14524f7c511028210a224bc52701e605244f78496a5eb133403a52e38f922042875c0c321d54ade26f89fb25671fec3f9928ca55312cc21b52a78a4e02f4305823b0b1e10a282fd05f02b54a561ef847721ed028e0518266a36f146c82a47e1868218ea3b9c7731f061f843fb91b7086547668ec93488c5711e41ef862f0a620e24315903b0c0a0da44ef503b8aca0f5c81d4f4f89da14da279c0c31f061f740b18f4f09e54a0626684c5097e149c29981410a2a0f84205902b0b920f3240dc3df103549de293849509320d740799273a63a108a938c29101e1489e23792269c1b32046e681a91c190c3608684e506e6134c369830ca48716cc921524fa49e2162937c45f151140e6263810b207141c68388a2e840704ec101802aa0e716d4839526d94aa0ccc517524f8f620bda913c45b1549484e2c385dca3ef119454d4b2f82722cba85bc6d7216d46063ff834ea2f71ee43c65171821a0d128b0c32923ed457e15f89b6a28f0cf49544825809e3e623fac7f510494516083832d02c5450e127933298570cc4909427584ea16d46154a39a6a61a9c35992851471))))) (q (q (q (ReplayFast.packedGroup 6 0x139c6f6433f8b92276215ec04b0fd50ad60668c7a825f0af407984df0a3627ec3fb87f90ff6200c8008f591fd21fcc3e19053025e0ad485281010dc10ad6097851b09be0af407989fb0ff23d648298fe902021ac44d5412f8a36137c15e80f313f61fe47f487a5027e052c097884b24fa40b4358831f056904be15e851b09be03cc4fd87f91eb2414c3fd87f3027e052c0a6812f02021ac435d928d152e28bc2358891068e14cc37a86d720a20cfc4539101216e0c44352873b17b220143144347857a040435d86b10a36137c07989fb0ff23d6482987fb0fe63fa43fb9001029204bc39a8ab119ea43fc83191f68677130417242bd825e0d1c19d84df13f61fec3f9916b057a1ac4820831f0d8645b4383434786761cd426f89fb22d61fdc3fc90011fd24294219834706ea29b41bb8a8286eb137c4fd87f91fd2146c19e849d06ee49f4373913b14350d1e26f89fb0fee400485287fb0fe61fe47f4916b0a360d1c358831f24fa27ac36f86e50e020dd42d8827f0bf21eaa1a3c6490866137c4fd87f72002429440187c30ff61fcc3fc8fe91f06146c19e83470d620c7c93e88390dbe1c041a984f502ba16c42fc82710fd10d1e190827f22761bdc25186bb0d623bb474183471e05127693e86e72276281a219c4df13f61fdc80090a50ff23fa48b582bd0a362684425927d064a1b9c89d89dc8677137c4fd87f91fd246dc26f89fb0ff61fcc219873b23ee0cec4f284ef13e63d2c5138a92867710cc8fb873b09be27ec3fd87f30ff23fa43fb90010a364a7c24e833b14ba289c87f449d8a36137c4fd87fb0fe61fe47f487f72002443c51b44338cc6137c4fd87fb0faa1fcc3fc8fe91eb21fdc3ee851b0dba04347a5885b0dae142c37386f10dea128c5288a271336295423586ff206e12741f69059149e12c4273908708651b7628d84df13f61fec3f987f91fd24c6499b466389be27ec3fb90010ff23fa43fd87f30dba1cd494f86630f2a146426f833a8f2b137c4fd87fb0fe62974513910886773fa419e89fd0d761ac4781889103f244ec71f86e70dfe1c443ca87b722120cea4fec4a30dee44ec4484663a4ca3fa436e85190e6a137c51b86e90e1e1ac433146dd8e6a137c54f851b0d621b1c374870f0cc71b7433186fe93b3170c2b2452f8d5e4d3a277c4df13f61fec3f987f91fd21f643fb8f8323ee1cec297851b13ca11a42fd89f3144e287c37f9045020e1b2483984f509de0d744cd909d0fde35fc4ec926c93e71bd493383410c261cac965909693cb4c6452849a189be27ec15e87f71456400485246e59fe62792331c619112217e42d8827f0d15158e085812c82bf0f8c054412f89be27ec372812f0ff23fa40af8fd90dce146c93e44a389ca4a4224ec4df15510c362459120825f04bc0af86e509be1cd4251849d13f61fe43fd88031eb21fcc3e186bb0a3645ac3588563150629e498f830c8ac70c7c76283531dda0b9c1909278861b149c26f851b22d6158c53c931b04f20d749a7830d072e490c2fc89e5090f02f424344a38d62128c26f812f02be1cd44fd88030f861fec3ea87f30ff23fa43fb86bb0a363e0c26f847120820c7c93e883913e612c41a984f5268a0572251c4df13f61ac42514563a2d61abc53c44a38dca057c0978735093a04343fd88030fe61f0c35d85630cc6128a2b1c6bb021a158c331c4e708fa198c1738ec48cc73c645f684df20821b0c843866291b70c7c0a78eec8cc711844e1831f15e5158e18f8eed064227f2251d16b14c50c365319361134104be0af812f0e72137c25189fb250a1a9c6bf835d093a162c24485270fee1fec7c187dd061a158c580916b0a620f7c541813925e5158e23791d089470404582849d0a4e2b6c8b5847514c604e4205883f13f9127626f86c7066240fa1bad35714e50c363f9845b070a20e486a412f89be27ec0af8101160a4a143538d7f06ae1b945bc88db06ea1394244852710061f0c507849d025e198c29883df08f2109c2ff92d70a2a04dc09a92910ac600ac1c8830c825f1fec3ea8d7f06ba4a14353810109ca149c26f845b070a3ccc25183a7062e16e403b815b26ce04bc8b08fca893b283c40187c302be040458292850d4e35fc1ab8b7911b61cd40a08bef0cc614c424e46638cc629ca507c15f02024a143538d7f06ae2de4272852702722b2c41f815b25220c5c2b1862f141e3cce3fb89eb1f712b2e372814f067a2b2a5f7c45b08152b2e09c8d7f1e724a1246dc52709be236c4fd916b0fee298c09c862f159627ac7dc831723a627f25bcd2850d4e137c363833121d214e4275908e95531acc98d4aa186620d32545c0f3107d057e26f815f13f52a262308a88932311c423a8a8e892f11845504487885210941ef848282bf2a2c24b87fb0fe61fe47f48f590fee1f747c186e50a4e137c98b899102be1aec35889ab0a2e4c6c8aa835d090e49dc4f980f302b61cec33f89ee93bf19fc97d448789be1fe47ac931b0ff61fcc19184870e7627ca243c609090d26ae28d8bee890f1fe47ac87f70fba137c98d835d13be10a41ec8487213610ca0afc6d70a6604342938489250a13946bf81011e1a0dcc1ba86a72522134c4e985630d3a26ac0978f5d00e6057a4d5c3830dae14cc086851524ba0f641f183df005610cc039813102bf0b94192883902bd264654584970ff6) (ReplayFast.packedGroup 6 0x15fc80d869d0ba6455c27186bc9aab130416880709a9f1604963417f843a05fa69cc5a300e3204c0d1807109a5342e1e18d0a9a672a3422e8aa29a5f34bc74b8d4f055e0a846aa4d2f9a5e34cc6e182ab1b4934ce15182b11b5534be6978d33054a34e26a7ce971a9e0aa46b54e9785660ab41538e969d1b193c90d4ded859e07841744d8b8c9a486a6acc3c50bb11e363c687991a63064400281f29a1716042eb4c3b89ce063c0158081079d1f9e28f87e69857062c136479589da1e525f7c6cf22192f666b182a71d1d2de60d481b31bdd2c5658a8b791a760a8c6d64b79855a0a846ab4b159b8a35b41538e98961b31d41d08ed29607162c87043e587ca114257bc6530cb23c8a371c4df0dc52b363a487a10b060f4a565ca0f237e038a563c851203a445a558cab11cf6194473a4ab18caa194c7884aa98d3a0a620b2c131020e0ccc0b24a3b8a4e0f7c23c8a3a953f15a42ca83a30cae16fa549c56d0f8a0d84547c7c90f0d29fe230843288033a342008eaa8fcb11843f24a7994e6400c9244a7389be14f2536c045030d29760da91e29487365c6d981af1b0128e669882ab1b6d286e59590ee941f1464235853a9413122424686be86eb1b5c397437388c2102c3fb837506e5058e3fb816293eb15fc85385d693d700bc2b483f713bb0e841b04991842a4ae244dc991151a11cc55948179ab235841578d3089670c9c7a044af84f24194899449789be45a20b0c1310652058221ac331086910de8138eae886b40047c184ae82c7058c0b084ad1e9d102e3ee8f8321d50dce29d853d09d20dca070c497025e03842308471154e2b243758b051135038624b8131086a04bc0708aa70652146c18d87ff0a760d3c3fb82731f0627048738f4b1485038624e8497086a04bc29383290a36038488b8817081503861948333146a3f64287850b1e9626a436b810d1196233419280c30a661fdc3fd88031f061f743ea8767141e12b425984370c321cb439d80e11522139c825847d2252409a070c07b01c20e9c055835d1072224224bc435061a04bc53880c308c20c340978a5b0a36277429d832d0fee200c51489eb0ece3d2c4cf827301ca01ec5308b05107629da21ac30d025e28e424b84610869125e097830d1472286c0988aa716061bbc8068a090a2e1fdc57b89fd092d10d60978a1b13ea10d251cca8514b629c4515c331144f118424ec49d086b1fdc21a4a1b866e286a4facf8313ea127450dc3291579283e098815d1fce3e123e9c1390fa524de6158936888b144422249f389ae4c6a4f2c4df159927560b8920c9343146c92348f189b64522402c52120ad1f9623a8471158d1eae872872c8ee71a44208868a8dbb137423880c30ee518161f085f68a57146c92689fa89e704c48008f830dde4902277c6b514ed12a67798ef10c963bba251c10709dd125e5828ac8886b030c23089dd0a7a13b427484a902c2434c9684373895a0dca205caaf160a2a421bac4ed0a750dce06187e508690c361b9812f061a146c39d90510dea04e429383750946125c2798107065a102c36e8af7202213d444d44f3a0a21bd429981390a4e2934521827913a9128e39d86f5154e102e4c784c51f990dd628d873b0dea030c23089dd0a760c943fb872b0fba13cc30c92a8861b146c18683730dea04bc42d851b0a4e04e437a83750816499c50643758c660dd224bc6f50272149c2449285131e1a9c3d58a4288172774196926713b50c361b986f5025e0c3442d8a34861b04bc465852702720dcc29986f5061a041c8b68805098a1b4436a8aa70a2a14ac1f08a910aca11f43028369250210921b9c12f09460dcc58a8abd08ea09e428d853b0ff2200c7f487c308160c9424b86e72276287224bc51b092e20ec5864497a50a1a9c18f870288170c7c1a7437388160dcc24b83310dd220ec28d8b0b04f24024899489b90762bda24bd2850d4e26821b9c51b02722ae455384750a761fe47f484970272149c24492851afe263c1b989d28dcb3ff4372440b8e6e102a3b9c3850ee520e63048428894704bc251891d1439128e097873508161ba409c85271136128c3fc8fe911e2146c24bcaaf13ca20e2205c42d0a3604e420584970662277224bc51b155e125c8bf87f901e63fa441c440b8a3604e4293928502021184353840b0a76056c3fc83171b1523c641d89f289473cd44fd88f311e22bdc26e84a2913704e429381011e1a26ac506889b0c5d28261988fd4940f118424e44af82c2058c27a84ae93fb11c48ea49f3923a0cc437487f71f06400425787131412058c30c912293cb03cc8bf48398d6a20e461d49dd88c214ec24e87f693b3182423e8426935704e419091d293430c7c7f944979e6a125c29d491d817a18240fc827f064208da41cc31f1471201631b83748fd3190c228452b88c2030c26e8817070a1fdc3b987dd0a551ede1a0891c8f570c7c7cd47a598c60d343cac4f5224e1ef238acf8320021c4c38a84f5247914a619887bb0f8214a4800901d22b612ba383c237100e08c2372c7f70a751b861ad835708511b7e37487048dbb11d457f46a5994a03646854663891e123414d462ba03a27ea314c3df255d11be2379227151d11be237926e89df1b3c7a444a38c5618bc567449d8fba3e0c061816302c212cc84244338a3614ea1bac53107be11e453f86c0868f)) (q (ReplayFast.packedGroup 6 0x582255c87310f221ec22f855d070a028c43485570c32191c205887102c2127622b8519095612c429b90f11ef5116e13f914688ab14641ed885d1dde1c3c3fb84ab0a6d10862fd887088171bd4299835b091604e487e4385814622ec439835710fe030c47e84611afe23cc88b87f71f06102c50383851156451446643858c324dcc482833111990d1e35788ec82cb05942d985b91119059646a85b5110d058643d84df0a3614dc3fd87f306ae470481e874d0d4e21bc1d38874814710841c280a302ca21cc22a845b018605843bb886124920d1c480445588aa0e140b2887308b6127479f85f0893b04c4194831b0f59116e210887888ab05941c2905b08aa0e14051816509160d64273921d1b3a222c480827318891156051816508424874454888b04e61f5c43c4421870a416c0b243a789c644f21d2c4e71b390e1647e887308c223f40518a73158e23ca0b1c879057e2382051c0a302ca21cc39d8163070a0e9447e88f308be2b1a1d2c5610a9e0594051873b02c61adc98083a5182e314447643a590e60594051873b02c60e1422f89e50a3614dc3fc8fe91cca404a1c2c8d5120623e4477845b222e1abc47487f882c721cc0b188d5120623e422d86eb0a36475493f87f882c721cc1ab835b02c623f446c845f23aa1bac18d851b0ff23fa4402870511c617e429184830841058e375831b26021ac49838f211f72305a051c1650146234c82d88d881470e14051887302ca137495d87f91fd246dc0b140a3870a028c4fe87f91fd2146c1d240a390e605941c2845b09ba0bac41c83a70a7a1fec401889d0faa1f0c2599067111e241c1a186d70502028a1d3c839113a29e444f43a5a0aa238a1c2c38511c220e444c438591fa21cc1ab83eb08aa11fc24e83a5070a0e841d380d3050239a21d3c357004a007c0658d1e870b21cc47e845507b60e1443684e106ae1f7c3ea861b074d21b69688878874b0d5c6bf88ed0a3a1acc1d2461b86be35fc476449d91fa005c2ab854f003e175c445808b0b7201ec640416391fa21fc46c84610652058a0b2c165110a2334439886d118a122c1ac8461093a186c19b83330ff6233c45087d51b3a419c27388bc94e7138c709461b86ae445c53941659bae186c439835702ca29ce6bf88c082cb23244628463222e1fdc7c18f4b114221b4061816490bf0d5c6bf461b90e6232423188cd119e1bbc30d90bb10be407453988c49073149c1ab835b017a20e26ebc8c510e6118428d921d117a375c4664a6d89ae3d6a51cca6d23760aa451c4da38802368c7424159828e056283dc6a7215936de7e0921e91d71ffc1a642f5864e0bd2474cfe9108121ce47488eb025e21ca6b0c6e9107529b68dd8d61054e36da312c1d914d9188e285850509a5150e31185430c492a0e1948a82a0f3181c846456b8ad60e840c4507384123232838c413201141962f28626a0c7033c68c4ac78a362b1c88a4433a03a10ca82cc9fb0956428a82bd18d0f41080e5978202a0a71394080929091e31acc36488f09437286c903504b89b61abc8be5045990a1f1250dcc8523c90c1e1838a1a874b13641af8455070a0e9236ec3c90909126628f849882c7030c36e8a0702c537de368829893bb00cc4ee4de99bee06d46f4449989b21262317c5230c5d410623d90f6a07f15f4333860ea0730be414c46118bce19b43084e0d877638327ffc4131ffd40de2c090e0a05b134c1699302a01b164c2df900d101d407e3b58620893f139424f501b8d121cea808c0410136494c12791e7252a02fa807c6890509062601e81889f87160c7e14fad809a0df47d685dc991b0114646500d8eae1f124b7caef025e25ba38ac3310e294026850837a9fcf0cc4279831b20f53f5e08084e50259291e3828fd70e2524ce377871289d3137c36384f109d244aa3d5d1750f5517c6523893287d317c41f44a4da01e21244288f83203a3f9c25689fa948f291c0978a4c85b705d40b882da93bb15b44ee4d318b2e179469850038eae10ac7c38543051538360ee85d49b0f400c6c381b11c19400e0bb81b71c193f9609782be9fc715f43064fd58a460d9c21040a3832e3f8c31a80a28e3b1c741374fcd865a0ca45144fcb8bc23bc40498f8e9f4f00dc7c2c5e1012602bc419cfc103e51f5e0838c4e8f6b123414e47b386661ed23d4c067242d1db63eb906685eb1bac358831f05121b2417a84ed24fa41e442484ad10650bd636482f50f521db43d94e658d623e12731c6b10d6a25e204ec5330e3202747a785149cc33984732864b1cc53e6e7d380ae9b3b14cc6ce43958d621ad45574069876a01a41ca4f858d6a23ca7b1c17102e609a27abc10920713d3e7b1843b07d13d262cf8f6f0bb13cde7a48f371daa192c76b4f499db23b8432b8ee490474b647904817902e208c9844da3855e368a7a0c2a508013a166d782a91d093ce60e98fb69e67072c9154f0d8252045c26941938062064c6428f2882ff073c0bf4ef3843a46f2778c57523c53bbe3ee90011ef612c4387462b8c562142757cf5723653a5e196884a892f1b2424b47b58dd60a2418e87b49b87092c13186908a531eec29487ff200212ac8624dab8d8e2ca23bac775213902ee93d8804816b02d405d802a8e870d543a14897912e0a2a58dc48b091a14242858b1a9b4b17849014d6b87e20e741b046bd8bb2) (ReplayFast.packedGroup 6 0x2afe2b2819f25992a4e27291a294e709847024a6d809e061a521c1b71b051ed624787b4908f0ef442349f98ae6279632785df07ee17f24e8cb5f036a2ef24e7c9cf036a06cc59649cf962e06e45b349c98a12122427d90611f7a0eec21349b5835e47aa470c6fd17d9201e24484c30972484c9b4804707a9151633591da8307165c7dd41818a8a07ca0bfc5e523fe194c2c987990f72187a0bbc17716aa0604312817716aa0604022817f16f614242468489091e13ec5c588e1170e060c59b88e917222dfc09081d5168e201c2498b8d08520fdc4da81af05562dbc5be82c5053523a6246848922a1060e0a7818291c305dc5aa81830b1e23a4244817716aa3ef40c083bd20c2060c28484fb084e08ac7b3418182ee2d540c18b7f163a05fc5bd88e103ae06044e448e1963a05fc5bd8b8b11c22722482c7cd103e205429f85be91c305fc5bd8b1d037205dc5aa818316fe012c11488e10302452c0aa8fc522c63d9c0de8b8d168e159c5c88b8716de19642b5859512034b8c2df48e9809608a47e24183891e1234285850d03060c4c14d831105862dfa469c1d7030d0a9624484c309720f4c1ea841320c1060e5c0848d091e0a745be817716aa12241529151172105fe0bb8b5511d205dc5aa817f043a1434285848d091e2dfc0c1829d05360b0c188418382ee2d540bf821d17022df40bb8b5505460a945a390db172105fe0bb8b5502fe060c0bb88e916a905fe0bb8b55172205fc46988e9839e2dfa469c177104a2d520bfc17716aa143427d8b7f039e234c5c58583247205fc0ad48d3968e05dc5aa8b7f039e3e5c5c3849311a62c7426184b90b620e841e9848913f1234e5bf817716aa46f40bb8b550242143427d821f043a056a2bcc67f0c1905de5bf812502ed121e0239212839715bc0d585950b7d05de58e84871712241458e817716f6091c5b781a90062072a243c17716f62c740188487048e2dbc0d481ca890f2c745a0805911a605dc5bd868716fe077401888e90a12130c27d89010af21e043a889cf13a20e5c242848308a21674521848693a300c403e49cf8d0e142426183bb0b023834241859d08a1240658e81a916de05dc5bd850b098a498c39c8b9291a705dc5bd8b1d171624041cb83a311c22e2459b80cd11a62d0428584c517261a2439c90d1090524065c58b1d006206dc2bc87810ea224045a0896f80b201f2480c17716f62e2c58e8031036e072e2bc87790eae24020bbcb1d13ca2c740bb80d3168105de58e827112de05dc5c581cb0ce20e5c371c4430905072e58e827112de05dc5c58397006206cc2bc87790eae2dfc5c7911916de034c0e585a31682290c371864f171925be58e896f1393036459b496f963a06cc018857901a62d043bc875716fe25bc5c58a6d14e61b8c386c67122f11b8e5c58453163a00c40d985790ef21d5c5bf850b09122e3c88c8b6f1726072c0368f330d06271c1659333139227444e78517170a1c343714a738c9245e45c791190c9e2dbc5c98b8d03962e524b7c1b3006215e40698b410f061fc43bc87570ade47f45c782610f8a2dba0bbc8e902ee23844b7823494db0fac209863f170d290e2be867b0ba9279606f8b8892df12241cb83a1170e10449b445799e5215e42b78b9111da2e2a482c0d5168124061278247171e481c5b748e18912238243fc3a110fd23b624684891ee523a624488e90d762e42474c4890d6a4412470c39707420e8c5c38ff51711234e06680d91682092c5bd448b8082122c247809b208d12ee25c84ba919f165c8fc88bba2f6188245ac585141122ae2388475158122a624492aa91432a34548812f1291227e2368475157d1c9626687250891227644e8ce31e0e0fd4784489d913a3c541f98cf0913b0fc41fb8cec913325bc578440191323a1420048999e82368a012c0190046009404d8fb08327165c0c9488f9ebe1212446c18d1f921c42182c5e5240e3f240f94303860a0c0a146c6d30519222e1cd863e896b1abc25a48878cfa4b02442c67722f114a61988528910713446aa47e18dea1f8243fc033152520e628f88388c7f00fc31f48758ae635aa439c51914d90d962bd836490df179c81f4577858640e20c4c577031121b634c909e888b14242224869843e48ea116c22d2385029e053934a90c7135c835483989b63df23efc10717dd1eb628f91148a5b0cc42964365807e0d923bbc1e5024a079a3a6c46b15951c3e098851b06364602171c19f05c51c1629385250bb918fe2bd863f02f1186e0268631083a466c87c45b98aea3ca22dacdb30362360229ec2a70556377a05cc5230171138629e84e1148514f66f48d8089c3069c0d58e4c8967319c0d48db88963320c69d44ab9aee0a9c75144218aea4792205c9750d5e25f21c2c94f0d5e2552051c54d211100a67888f150c963c5a00fc029118a00a4051801f070a0afc470840b12020586198884a8147028c45a8029870a04bc00fc873070a00a400b801f004a0584431887909be0d5c6bf846110ea40cc88b416190f20e14439816111061b1c1ab8d7f08c221d428b86b31399058605188691f220584439887910f6117c1c284df014621a421088830a364564864442190f60d5c2ae85610a9e35fc20588750c1a108435b8f0e82c3028c434887310f221ec22f838509561cc400b8029004a007c9b988630d92))) (q (q (ReplayFast.packedGroup 6 0x2ee05d80c522360ce4309833d0e45184e19c911b144640f476281070d9e49d219cd11b0672397c4b4895112fe14842058ff1126227a4756440b8d4e4a142054339a2360ce430987239d9240f41988ec48c271924175824b049a08fc1228d191dd638b470280970bca165c0fb87990f72030c310433984fe2492062c0bb0c26499c0628e5f0eb61d743918ec906720b9c75647239cbe1d6c0d280bb0c2607e47168a01085a0bac3ef8d1904c609747758e050bca48d42cb878d0f261ee43c48f572232195439147df9cbe1d6c06b80d30e451d764bd827912a11d6e7428ab304ee26920f7c0df1db9031630981f91c5a2804216813905d61d6c76490e32342031406380c9049e091c7758e050b2e48d43cc87b920ca07bc198903c83df21e47f78fff02b6089c77440c58c261d6c89d850f03f20c2c764827d1c5a499c500842d05d63464949809703de09243c987971c0a1e243ae805d018a0ce415b81950b2a3b8c2ec810d17962f3c1c484e709a60b247564339a6462adc19c8a308eb7184c0fc8e2d140210b409c82eb049609341228d191dd64a4c702809703de165c287805d0eb61e4c3cc8313018a1e243dc8287032a1f7c83247239dba31d404484848c6718cc39187268eb717943ad8fc703e53fd65868ee29403120476e8a0115da116457c4a0189023b74236904a8177280405d4aeb94ae1dbc5184a0194022bac9899055207a40bc7624fc5a2be272a762caef057e2c4a575ca0112a225fc4be904f1281280650090550262447481e8329264e288e51f82bf149128064be911d12a23f1449849e992a209cc173891289e7092470240bb81763ffc77489e912f902ee05d84f28eeb1ad477640bb8eea0afc5878ab514fa09e419480ba8eeb2a645348aed144609e40988ec90eea40fa279d3131d92403472f8a0115da3fd42794a019d8a09e466e8a9915d641fa309c61314023ba282aca69057e29f2825c48115be118c76e50478d5e4a0a81fc343147d40f654c9033857e2ad2511c32506520cb45118279258a397c322824f226e2992541c5210dbd260e4c1903315062aea81cc1cf1d59260e4a989830656250a819c331066e2962806c345047e09341258245056e38b47758d191c0a489420f4ec581ba033c06c8edd1a3231d4242917907923bac3298ee295d7184c5e58bcf016205440a08fdf0df615f428a8ee30ca619747758ec51db913ce5888aed14f625ec29084f315d53ffe4bd85fb12d13fd62fd82bf161d3f0612b8ec8942b3f048ff4a01942a17ec500485790ae079a171c1ad1b1903ee36c82e2817302e407d4ea389ca3a8c81244a38672128a100c3d704011db63b68b0885bf13940868a93204a1b4c34e82de9fd7191c22182649fab189463a4fcd957217ec54e4fc99c8a0a9c6d04fc585ea25027c8cc4d019a34227bec5e500b63dee2cb819122f6187a7b9d0f904753dbe0cd8d6a84030804188470f86521c3a22ac45708a93d6e02690709eaf165c3104ec58a123b127a7cd55233d2e162b48b84804b00440124f418ca24862441c4c711052a7e0d88a9e96f700c45bd4b8187ee2e0243ac03310e929762b78a5c8173139405c4f33809a3ffa222c50308893cb6058861290c7145c4314f0f8a3e412a782c1b120193bbe2658f569d8b13f47a74b7f8b262dfa757c18f07a93a8e34e8a929d332cac6b548cf885e233a747c0cf180d361e36890149877361c39e477184fe1dc25fcce67019e347207dc47d01f63f525a3c44109a503ee1f18bf906ce11f407d8c3a94cf409c397435986b20d6c533463b968e18ea081c367084902e608180b89d0b09e47824e69891242e47ef4e4d81f64972721c09b04d1388e1208e2c9c3f16042ea4e138c1647ba6d5c58707a11cb639d872c882f101c20b851499db08cc6f4823693f73fac4fd46418c8a007c3204775865a1dd2575c8490dbd2ba66638ca901ae33b2573d29309012a5e3288e5691ef13fc287842291eb23dc47a802a94cf114400f4433886621424ffc4130475259e54b8ae912ce2bac57389ff24ce45ac533496792ce1ba418f8daa92cf0cc44b34dab9b562ba261ac1ab1869383696f83649bd3012c0c34dd782ea05bc6974db398ea37140db8ee29b471a6436d4d819b023a3a6cec2b31c8536066dc82a91d8935ae31682669ac736e487d8c669aab0d641ad8449003d18b631b801f0c59350626f85369a3f350471182ab1c3d2f665ec8db89907455c2eb4c819656455c2704c519d8a358c1598db8988b463c6444bef84e2037c06986a497db16cc9704bbd82720c42332c4750cc92e4e37886990e5d2e461858f2d062126e623a846b13712e3e02792bf0a9a1e825c6c5490aa64652391c50f0e4611425c5ce4d036636ca402c51b100a11a486b43158dea0c521a7c34f0f761f045c4d001203a416249acfcd126a0c9c4a24b8782620ca44754b858c96486a5c0c57300720d825bfc64b217d2df62c48221191a10441108fbd1f2e074c1ea4b7b8ade06dc7944b6f812606a41824b678b023dbc2e845238a4642425afc58303a617525aac01f2322191a5a3c6f10de619048ca4b418b2a225a596cec9165a3a6259bc17102e6099a596c2f31c592c762348eaf040d17c63b785f09487290c61b4b17a17218324f4c78513d12bc635d8eec9597004c0454ac1864e3b22521ca431bfd) (ReplayFast.packedGroup 6 0x6cc21080d31a321de43ab91190093094c702400998ea02ec047809101d600249288484801302ec0478dc51cbe06cc774842101d6114c3bc876b08561d5c5e48bcd206e3b4c004863f25c214641f691170fee121423f86490ce210b477591191c0a0fbc71691ff013242642a14009811e40dc7698dc50062397c0d98ee9084203ac3c1874b0efe1da43bc842b0aea0fcc71682330bc2369468c809b017e121402486490ce235b42fe8eeb06be47fc00480f687e7397c0d984210ef21d5c24286711dd6446470283ef81a629ca075c1ef1cbd02467748dc50aea31d40488edd07de108407587790f063ccc026876b0fe23b8c9648e2d07e60e5c1fa8eeb110a346480184f287e73b74242847f0c9219dc2168f451dd50fbe6e28c7517962f3c0d28db303521a1c7028ead0902121412385a31ab2220c1c484d305a6028c8dc8249048a1eaa075ced31dba15d463a803102f21e043c187510fe203ac242839707de02dc48383f31dc60fd4775888512de34621fac64b23f50fce0ee8eac87df3b4c76e8c750aea05e43c187f101d612141cb80ab259238b4970911710061d9c0bc8779085609c41f78e05048e369468c43efa006038a075c6490d0e19dc7718eeb074247ea048cdc518ea2f2c5e7845301223b4c02680eb034a36cc0d490370b020efc1d78e051d5a495c2d188831f9e0b4c2e9930304fe471a075c04d0aea31d421087830e9611ac23a92c91d8a17f2048cdc50aea31d41ce83f110ea18fc3e681a9103e38146c582491dd5023e3548cdd18ea3e6c0478ed301d602441108f6681d7337463a80911f36371466e84f718e902460478ed301220e5c66e8ee907de0ef46f883f51dba03ac80681d10e9103ae7718ee91dba195c66e8dc507e63814075823b0d26280a075c0d101d50fce0d581cb23123bc21f7cee919ba31d47cd808f1da6337404883ef18ea0e5c1f98edd07763b8c2b485bb1a322214775864b1e0a38140dd87488b77033466e43f39b5633721f7cc751f36371463a83971b563b741dd8ee31b66033468c88851dd6192c8c5408f81220fbc1cb83f3011e337472f861d1dd21d6c1e48ee30ada114c01c835501761e74716816b01261c8c28c80cf1a321ab477586530bca164c8ff817f0f2604f47d28f8d0b760d8c36586ab13991e7602289908eb7397c66e80dd1db918761cb83f50ae62e043e680dd0e46033c40f8edd0126346430e8e2c811f0fcc1f7808f1dd21b3e2c482211919023e1f78091072e33741fa86cf1dba0f247718b810f9a207c2b98723170a023c77588851a311b3e5c087cd103e15cc3918d8b0126023c363ceeb0d9e38b21f9c3ef19ba02441cb8dc50af61b1c77483f31cbe037476e83c91dc629740da87830fe2033c3acd1fd1a323bac356c66b22f10fce66e809107de1b1c77487df1b8a15ec1cb80bb0e460fcc76e8681076a0f242408ee3175638b43ac8eeb0b261ab43ce81ab0eb51e762f28f8f02f11ab677585e50af6059c66e803906aa3464228841f09fa14443c9815b1f4a3e3407983630d5a20aa3acc8850492346470281ab20061de40bc4723807227aa363c039072e0fd45c087cd0f9e207c3ac80af0126023c7168d190c3a3b7406e82411cbd18761e4825b1dc62e1477543ef99ba31d47cd809107de18743638681259d1b1e11086c68c3b31d466e803901220e5c77483f717021f3c3ac861c8d8f0d7479c83d08c3b03340578d190126388a1f7cc7519ba02441cb8dc507de3ba427bc0db09ee3b722f1c0cd1a3113de3ef84f71dc62dec3bc842b019a346444282411dd647fc71644f78d0215f44728e2d019a120468c84430e450fbe6e28c7507ee18fc0d483879c0a04ce06680eb848e3462048ce8511a23a1430e8e5f19ba024402280cf1a32018c04580ad83aa3ab204ac39b06c102468258649070e337430e8e5f017637142bd85d70ef21e043c1877b1f2610ac3b58faf0f9a1fc43ce80dd1dba19ec335847f1dc63bac21681b50b2647f42de839909ba033c68c8bc9179a27f43fb87fb025e024428c83ef015a47fc71682571d92150c13d8a790d8e1c2c25b84f701d604ca048c03917922f3405783650122025428b84f70bc618822ebcdc502f229740d281a71dc638142be85a30bad0e1e66e8e850c3a40fc76e904b070e397c23f9063008a018c8d681d901150e1e825903f19ba18747428077017608ec77483f71cbe27dc26e86491dba15cc23f80cf13fa10b468c87fb088646b43ea8eeb0b62177c4f283a910320e1c80f504ba07e121476e4fff8b3a3ffa81fccdd0c3a403606e8e5e9fff07648404f9b81b2397a762c5e11c593a1630e8e5f19ba036463a4a7384a634624f5cf9b06c11876354861c91a33b4c02390088e87093c68c46a9824a3ab230eccdd14e618747748c750d02280230ec64918ea036c76e86870cee3bac30e842d08fd18762ef8ee30b2631d405d861d1da63efc6e28db30842407c3bc461d8bbe164c2b4802f07ee0e844f588d10f8e1f343a1876b102a18742dd86c70a361aa44e647df8126023c3ef4dab81b631d2539cc7519ba1214500c0db1db927a62c390e090f318347f18daa8fbf388c68c43f587ea0fdc76e875d877a3b4a3adc2471c091c8e1238eeb16de3812367c25b1a31184e5398eea8b371d2476943399ece3b4a062c39708fd01862cd80610321)) (q (ReplayFast.packedGroup 6 0xe472f83eb019e02bc68c809303dd001601e80090832371466e84111da600e472f83eb027a3b8c0da8a5d0b261de43c087571f5e033c0578d19000a024c7168191009104f601e80090832371466e84111da600e405d8e5f07d60f242eb87790f021d5c7d780cf015e346400280931c5a094c70281a723e500f609e8edd1dd214fc77185691cbe196400483eb007a060c70281af0b2a035c2cc41ef84b638b20c1c3ed1dd100f67748eeb0bbe04f429f8edd1cbe3b8c32c80bb03de00241f582bb170a20643b5803d1c0a06bc7ab845d16fd00f60318eeb008a0fac0df808b072e00f42cd413d9dd214fc77185691cbe19640f780bb00120fac09e8cdd05a6060c77583991c0a06bc2ca85431c5a0e7e12d906283073ba400480bb03de14fc09e8cdd05a6397c771865907d6177c2c98b8510321d2c3ab842b0ed61e7c1cc8e05035e26d469881830c3e09ec68c8e2d065e3f021ccc04500ce06fc04542d38176397c30e875c827b3ba477183eb082604f42b48e5f0cb20fac1698e05035e16542a18e2d04263ab40ea890685a701145e58bcf00ce06fc2d4808b021a0ed41e384d305a63ab209eced31dd23b8c72f8bc9179a3bac2dd8e05035e05a42c985df06aa15a432c8b7f170a0e7c1cc8819103a1d2c3ab876b0a8e04f43cf81830322187c36686ed0b7a09ec197805f13e242ca2ddc0451dd2019c0df808b072e00f62b48b85103a3ab47d28121007914fe0f783a98c4a02ea047c3c9011d07be6e28e5f07523b8c0da81ef1dd23b7432d857500120fac29f8e050b2a136406b8eeb0b33346412d8e2d0a871784896878c8a7f371472f83a91dc606d40f78ee901760024863854304aa08cc29f89068a8702ec0338e5f1dc606d400483eb1dd62dfc1cb808b0a7f072475643a99cbe07bc76e83a909ef037466e43a99dd2397c0f78edd0cb600246e2857507d60ea470281a709b23bac06b8d1904b638b42f085fd103220742158f93243e000c2dc44d9834e15d46c58819103a1d5c7c991f3000216e21d4cee91cbe07bc76e865b1b8a15d405d800907d607341d483ed84c2095468c8e2d0bc23e246d243a98176397c0f780090576026c929929523cd0aee07b8edc83df3ba472f8dc500120fac0f78cdd057638141d48ee30cb206d47ca85df0bc23bac12a8e2c857700dc72f857500120fac0d385b90ef21e0c215874b23c20aea1d4c0bb24460fb475642bb819e3a3436341ef9dd2397c6e28575017600241f584131da600fc0f78ee30cb206d42dc8e0d0f0612443a587f10a7e16f43578af083df371401f8ee91cbe15d42d880bf1c0a069c2dc863f1c1a1de43c184d90eae1d2c7468eeb03de08cc131c90703c23ab20f7c45300ee2f245e6825b1a3201748fa8061031a16641d487d10fde0aec12c8ec8817f019c0e683c4817702ec63a8e5f017e07ba12fcf5304be2d5205fc0090832098a05dcc751cbe098c63a8e5f03de3ba405f8c751cbe00241f584131da615cc05d8fc31dc619640dc8b0d120a277205fcc751cbe002405f82631cbe10640f740bf98ea397c05f826381b2337205fc00907d6397c7748dc50aea31d401881b30b721e0c3a58e8d1dd602ec8d28dc51cbe31d40d980310b721de4215875704b609847168e050bc2016c0f8818d1122098c56040bb817a0022047c6711ffd002605d808f00121aa405f43ff836a072e2b785950396203c40887570ef606440008f2887bb45343bc8757085634c420f8e051a32073492940bf87ba089c1ff804b045a21a42c481a503763b8c3088eeb09ee3b743288eeb1c0a012c3f580bf1c5a026c2f288cf1a3113de11386811e5a02fa1ffcdc509ee3b8c2b78db307fe3b7463a83dd044e2f2c5e7854307a201342c38705218617a430a4543874602644f4889f0cda3b4c77585930b7e20443e4846b13b913de44383dc87ff0f7434092c087bb452c63a8e5f03de31d472f8dc507ba3b8c1ff839716f615bc0d987830fe2034c3ac43ff9b8a15bc63a8e5f036612143358eeb13d23b4c58691fd10221dec0bc43dd9b8a397c7998ed30af619ec242839708a606cc2fc80ab23ca4b8431f87790a2e445c3ab842b0ff2034c3ec8d1907fe1ab41ee8eeb23fe44640248e2c89e70b4c26943f38d0e1b72004c6a9001100f61b0803d1ad90fbe08c808b076a0f1c81643ed858a048458a43c5808248b207bc0d71a31026623588aa8013023c004804b0132087c07b83b3834a3e6207bcee910d23b8c10f804b259202fc716809b0bc2346448381bb1682381204cc08f0012012c63a8e5f013206940dc81871dc5026672f8c75013207bc72f8c7501ee0e5c8d28ee91dc615a472f86590096026c05f82131c5a17841af8e0504c23bac34591fd0b261204407842d203d0d7e2ca85bf0fe21e3207bce5f18ea46948d784848133397c63a8ee903de397c63a91a518ea02641e283b3072e3ccc769803300961c3477580f71c0a070456640f780b644643c580eb8ea201f204cd1a50b06012c242847f0e1a19242168eeb0bbe024470281c10f41024688c917b1ead002663a8ee9011e02ec6e285750122397c0d984210f061fc4004839701a6346404c8ee30cb247f40e58612813307bc0d98421072e034c68c877908562f245e684531e663b4c31f92e10a320fb488b87f70e1a3bac0758e2d23fe02647da871081d7) (q (ReplayFast.packedGroup 6 0x2562c985971bfd023e1cb837c8093037c0698d12801b165c45d9206801305440a08514800b0014006808f0d9e31d4004809519ba073400483eb000a0124006808f04421b3c63a8f391dc609240c18e04812b40e4116408f809200140068dc5011e06941248e050356472c771408f9b8a0034024800500120fac0478c75026638b404a8cdd006e04f43aa8f931e5205e42b78ed31dc6077c1e18fa2812b09247028dc5044e093c68c886f1dc6165404a8a8f1f0d023e0248005011e3b7406a8742811f3714006800907d6104420c8ed319ba15ec0998e2d027a45948f2400d801a0612046c5e1112d00360068ee3001200140248ee9011a337404785e283771e243e2408f800a093c024408d811a3714025821f076602346e282431c5a17841f5808f18ea09247028595043e07447cb8ed3246e3bb41248e05048638b4808824d1a32025c7c387871f8e1f240fb880d05d62cb45c78d6c811f02346e2821f07d6092470281bb011e3b720ddc3eb0826060e43f8ed2811f2a7c40887c913ba0ce2046c2491c0a06ac1248e050b2a090c71685e1112e1d0a006cee90092001400486730b3a0234702800d19ba06ec5af808f000a01241218e2d012600241f5802f030506ee004800500920234702800d19ba3ba41f58dc502663e9c7164133800a090c024408f98ea023c1e18424801b16743398ee907d621a46e282431c5a17840dd81a51d5a06a463a824f1a32017404b828b0f2600340998ed2801b00fc00641bb90d237141218e2d0b3a19cc1278d1920061de4210817918ea3b4c0ef81338786387a046c04904920012024c00500120fac775808d00921b3c63a81c71dc604cc70281b10376337443f8ed3039b104450041bb8b2631d41f58419083a3b747698b0d0ca215b448089dc8267001404680490d9e31d40dd822d026633720e3c005011a01241108f38812b15bc1f58419083a3b74769803f012903de4df80ad88ea26f2024cdc5015a3b8c02480f71c59064609e916523c503de04680f7030b1aa463a40f780120fac5bd87811f5e1f3409e89dd01ed01266e280ad1dc615bc0468eeb000a00241208d19009238140d591f90f0e1dec0bc91e301ef3b4c20e8cdc815b3714056808d000a002433e80f7030a069414241859c5a3bac48381df038e31d47028b6f240e33743c3841d0ef605e476940f7800a023433e8dc5015a17b4810400d9f4a059c1aa8365001a03d40908d6c815b0234775800500120fac113820f19ba38b43ef85e5106604f2046ceeb1dd2177c002800907d602b477185930c962e1440c881d08561dac7d280f7030a31d40c88e2d083e47fc3108d19011a10b48f3419183a241cc104858d0b1e3bb4769880d104a35b20c2c0f71dd600241f58b85103e3ebc40e8fa510321d5c4ee8ed3030a1f147024185800a00241f581bb047a3e5c716821f19ba024c01780ae81ef3bac00483eb170a20642158757000a371407b8e2d083e34641238e05035634c209ec0371f3d03de00483eb170a20747c98dc516f631d440c875702e6012470281ab1de216e48fc817919ba00ec68c8ed3013e35b403183571fdd02b677480ad1faa00144348cdd00120fac017818503a608247db40ad9dd23bac002800907d637140568c75027a337401b80f7030b3e1471641839b6e02ba07bc009000a3bac77480ad01ee31d209ec1df1b8a15d42ef83eb01ee38b409e8d19083e1e643a58d8b0bfa3b7432492f6827b15d40319253078a0e5c1e18edd1da6362c01f87cb06c103de6e285750bbe0fac120823d1a3238142cb80bb1dba19346c5842f203e206205dc1df0d0e4bda056cdc50aea3bac00280bb19ba02b41c340bb8aea3bac002800901ee38b405d80310aea0fac12381c71a32107c3c987991f4a1d2c6c58edd08263b4c1b283610d6a0e5c4fa8eec81ef15d402480bb9c0a02b60d48a1a809308f4002403d80020642002ce5f000a3b740568ee3009200f405d800909ee397c32e83eb083a08b476981a5037e15b41cd8e050b2a16fc40788110eae1f240c8800106c102b61d480499b8a397c0248ee3036a001476e803d00120fac05640499b8a397c00480bb007a01240028edd09ee397c07b8e05034e199c2ce83eb083a3b4c31f8397265103de333859d0afa179c0b881cd1f46098412f4049800a3b7472f8eeb0caa00f405d800900920ea477180f71c5a179427b841d045a3b4c0d281bf073615b41af8e0481ef012401e879d017501260028edd007a397c00483eb1b8a012477181b5015b037466e841d11163b4a024cdc5000a3b7472f80f7000a3b7472f8eeb007a02ec00483eb009238140d380dd19ba10740568ed31c5a18fc1cb83dc815b086c1314049800a3554775803d017600241f58bcb179e094c71680ad19ba00dc02440ad839a488c2d181710afa010404d925302220edc1e585d309a617fc369833e800b00f400280bb0012106466e84111da600e472f83eb015a3bac335808f1dc615b409e8e2d012602bc3918755072e1e241cc8e05136a1b8c68c413d815a3bac01e8009083233741cf8e5e815b00f4002858901760114004841919ba1044769803907d601247168215015a0612024c093142a02ba002c03d0012106466e84111da600e472f83eb1b8a15ec00287551f263e9462d85d6800b0014775803d0012106466e84111da6) (ReplayFast.packedGroup 6 0x1e9e28d831f095d1d7600f835706b6149c05e914e8dc3149c370475ba4ce058211bc23702c111e66ca8d9f055634b2191c5170a750b0600f84790c6e355211cc23902c322440b087a70eb6248c79a87fb0fe6241c48f81610eba0b044c58322920f05844ed812f13ad1d6e94281010a4a1e9c160891f02c20c8c549875b0d3204bc8b689288eb70b04191891f0eb628723d3c1610f4e12b426b84df12464a1435382c1062e058428d89270f4b0cb43d247a782c20b0418b9131256e249a3adc98b13b51c4628d8a4c86a3137c9518e488583246c3ad898b1242058448c89db0eb6246c448832d144e2834083830d140a283c3fb88031f061e9c3e1914506a20304483834122da1c4432291010d861cec143828118560b02490c9e51233249c4908918923705844f189f11235278e0b089e3112227740b0475b923e24a43ad816093cb04bc0b049e3825e278a490d2b702c114a62948aa0923f27944f4892302c24a143538891063e1ba44f5875910a2137480e891f141e2c1449049e59122058428d89e912460cc43b489e493e345ac49349eb82c2146c4f4892313cb279494240fb867a03ec7fd49e9912235840b049d793ae24624f0c31f06a5275e81a892687670ecc3fd4925863e3ab20b0c89102c22784492831913d6275c0b089e111220ca409889e906863d2c93c92450182030c50587430c8a0dd42879019089a403c72949eb82c22784811889093d32864448816113c2413c50b47b382621eca4f2c6a72009058650b8161143227944c589d693cb249474b889082c324940b088908a5b34ac37e8d28866f0cdc29690b493bb146c4dfc31b170d26d67978734831f44bc0c78fce92472844491812f14252566138895912d501ce03982d09323323c0d48e1492e719443268dd51c2206a4645496f95623a0478f865d1e2d1f463e88e6d1cee193473c47d18fa2195c3288e7c8fa31f44737496b9b12195432d8f1a92b3194c32e8f12926f24dc06780d719a124de68880dd193d24164a5812f153924061f0842691cb090c120835891a311cc73a449f89ca1d248d592b5093d233e8d591970475128e27584a287671fcc81a409981320ecc569846715d922ee05b93308d5302c435442db85b62afa455c46b08e2256244fc46112e51b8e89a86e301a60364654488b817a474c30483c8910f1ac435a8b069107195c72b487f8d32134a28bc5190a2e259a43aca7d12820afc53447eb88d61faa426d30f1bad16ee2dd9056908f38bc74d4775863a1dd2171c84d108e2de4171486f9cce31ec06c8ce0909b211c61681a71881211e62a8b791b4120ce20889fe904b3f1448947078e0e20fa40fc0bd23a61c1e383804f0461207667886fd19e920366dd82a71d2119c614d8400886710cc33847ef80362b2a3f5c47512d51f7e311872e8fab118455247d18c9639c23e7c4bf0da2468a3e6cfbf1ee510ce23484328f97066c12a8a66830706b40c1413d839204f20e5c1ab03951f169778846885f06a421743f58ad20fd23d5c4cb11051e7620e89e88df32df483041938352064a102c6f9040914a619885288f0704bc542478192ae04bc55e477f88c22a523b4c84917122142294c7bb0a523e0c80084ed09d648fa3aec9290eb704bc50e47598a3627ea315c51b0c551b363668743003d18ae31591928eab11c42358a868e871914996472599ee343c1538cfc8db7331c36d8e7e8e230d048d4470d854e317a371ce8f17f91b7663f8bfd07ee324236dc3f71cd51b3e0d58c408d9b0d0c31d46c79a56033c74146ad819e03746934335926e0cd2355cce11dea037473346218a3e1882354c1fb24b11a7e8e482ba8d2733ac64380d91ce5185682386148cfb2434905899a8a5b1bbc9274335866a481451b43358a5a0cd233bccad054e332a19ac335125919ce6128c11054e0282338c5fb15050c561a083148cdb14847f846218a42259a30ec0d701ba2fc230bc0db1939185628f93208c27184c69280db194d184e06a80cd19d1178e2f18cbb01aa326a2f1c0cd01b6340a1cdc39b0bc513ce0588f5d02924662168c2d109e518466108c0f054e315a2ffc45908d62a8a1b2c645003e05cc1b245e39daa31b41d08eca8baf01143d045bd8a4e49ca2ddc013052d16a6293905e8b371124392838f222507de81581f686731a6494b41338266366462681b71cad0b4e02482d3189907be0f783388b33177c7bd453f89a24bd2280c569153e178485e44f786ce3e02169c2d31ca912961cb8484885f400c3bc842080cb019442643ef825604648ab43ed808a4ad21eec4ff21b10f262808f4c878f120c3148484876711cc44f43a39bea31840d48dae87370e6c76683a318d50ea6049872287370e6c1ce8c6e873f119c23589ae870f0e1c5214399a65a09145c681a2870f0e1c0d581b118410e1e6df8c6f035237fa1bec38b071e11fa1b2c2590c750d866028f4309490ce67c88cc086131a7c36d42d381aa342215dc127022a134a14fce931b7a0a9c6b3428b82a23cf400441899f4a0622024c04918da035c600428586121a8c14f42638196073430b4261898a142c393425f898a00220fbc5af222507be0f78bf5019e30020f7c0d301b232820e6c06b0195071e5e38bb709262d220c2c42b1a61060e7c59118827b019c02083ee826704cc61081b91b7d04ce0da81b318dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b452f48cd8c7e259a465c12f14ed1e964258a7c8bb7408c18b88cb0bb6007c196900b14ee0cb40838c6309da4a1435387a491971dbc00f8e9714f923265408a61223e29c2463c8c7068a09b2463c26905f609b2462c329205d230e13f801d043247643ff48c181e200aa45fc6a7250a398a2dfc5690b2a06c42df48bd97de1a940668cc28fa31f444ac865912d522ee2d785649173333465782ab19e922de6a58e4505563a0a459c1fb015122c67f089f28eb33cd435a8f468d530c843548977025e2c2a354c6a9250a1a9c3ac8465004e3fcc4c04759a50a1a9c3748b0523be1d62354c31d063e2964232830d12a5119654d8465157105863548160909b21340b048af919e0582456c9d902c122968bb81609117222c0b047078e0e058205ac0b502c1207e40f8160906720cc0b047cd8f9a05823b8c77102c113ce2798160840308040b0445b88b60582417c82f02c1228e67681608fff1ffc0b0489194760582444d2a102c122064d5816090fb24740b0483f907e058243dd2a702c121de89c816090e327540b04867a45e0582431d1d302c1180e3018160845708ac0b04221844205820bdc17b02c108961128160843b08740b0422f845e0582114c22902c1084e1098160842f085c0b0421f843e0582111c22302c1089e11381608437086c0b040bd817a058205bc0b702c1086610c8160842b08540b0421184220582104c20902c1083e1078160841b08340b041fd83fa0582105c20b02c107ee0fd8160816302c40b046018c020582141c28302c109fe13f81608c1318240b0423b8476058211ac23502c1182e305816082fb05f40b046078c0e0582118c23102c107fe0ff816090bf16142b24337820a3eaa190c3211622058442f897b15660ca419b485fa4ce29ea190c7090e6e2acc190831f00090c865598161064229ec195897b066f212c587418587c600aa0abc757030905160ab814481f704c419b4017802e03ea426c01711750b6e00b82da907b005c94740b5802e02d221bc017086d1f2e00b87ca89e7005c2794399802e0e620fbc01703ed166e00b859a8b53005c2d44837802e46d2100c017040102e600b80b8905f005c709463b802e18ea146c01705191ffe00b90788fc3005c41b4769802e3bba3aec0170fc1080e00b8202867f005c19f4731802e40ea317c0170c5d1c8e00b926a820b005c0824111802e04422f7c0170bdd04ee00b813a8b9b005c2e64639802e18e2370c0171fdd1b7e00b902a8d6f005c81346af802e3ec2340c0171eb90f5e00b83d68cdb005c7b64665802e3daa2b2c0170ac900ae00b802a8cc33af46dc81b718cd18fe4ba82bf160d07e60fc81608bab0e5c2ea460f8b0a3dfa2e8cb5b17620aa45d145b38a2a263c29986468ac3052c62844939c7e350c2498e308abb050c28a4557843e3e5a259c4b31bf1153e2988481062a2f72258cd5f1d160aac75f435b8c8a1cc21a7cb6316ca145218ac347062a11642308aec868f118c236847515bd0c5657c846b15c1007600e88cb003a21ac0978346804f146c26f924a803b007418b8347004e0c54440898910f90c5601383470962009c43381390629009e1a389dd025e22e400f801d909a00741a3802701e627748bf8101115d009e2588866803b0d1c00e90e3064a05cc0b7831f004d00761ad90e3064a220418f801c804f1da428d86df069e17e413881648047146c257401d8a36009c00a8023003a0d3480587bd0ffe23d47f484f50a7b4a1c381431582e605d418a452f829628e2258d16b10f9126608682e4868f0d1c461887702e605d424c88b302720c5224cc329109623ea1adc6f5165d0d663408238868f230c47f8347066221da1a3c8ff068e09c4461831f0dd20d2c3dd9001216623ea1abc53d09610d1e1a3814b029206ea1a3c8ff118605bc0ba827d02a6053c47d904f02c220fc459427d8e6a2c52119c31f0cd906ee976816082cb08cc0b04163a276058200fc32102c1005e42f801f06b6058c00b8165119a230445f86af10e622f44638165119a23043578017117e15842a786b70aba183439d9031119105967328163002e06ec1a3801f0c6e355422983230ff23fa43ec835b118e146c13e86ff09e21ba41fc816511b90d1e471812f10e109f60dd8163003e18dc1ad88c70ac2153c35b827d0e6a05960b288f310e6236213ec3571e160fdc46d8cf48377058c0dd8903025e21ea0ddc73b0a9e158435b81bb1cca09e474141bb91ca09c439d854f002e157430681630a3611d489987fb10061ff43f98767105e058413e83470bf6198440286651c7a18642f2835903e2091c06087931c2e06ec072434791c6259c2978888858309f40b0416582c6146c26f8d5508a614dc3fd87f30ff23fa49af907d02ca21cc45893731149059645693731145005e160855d0a9e1b8430785f907d6058c00b835b0a4e02f43ae89ed08a639940b288f3119a218c428934282cb15842a786b70aae174439d8f2119ea058c28d84df02ca14dc0d287f91eb23fa41a388c911de23545258499151622da1a3c3571e1615b42d988bd0e4618fc13c80931bbe3a0c1048e3e82c7058c1a386e18dc205821a3c8c5112223e413c88fd068e15842a786b70e763a0c0b1855d0aae183c113820f044a1d7441e8c171e41224616081628d8f1b1c67a416382c623f2370c0bd0dc1) (ReplayFast.packedGroup 6 0x8641158225003a20bc35c8c51050e15dc05282668087008430580990456374c6b982b3054e3c647e88e9e80430264115801d0042181c0bf80430cd218b4335869d0296119a021c04302fe08641128287028e007c7ce4287858a0b0c133414782fe051c35086a300860a1c0108099045608bc11282e906960be439389df0cf21ddc0e4825d117a02821a5c17f028e1a8434e86a304561cbc39a834a85f30be41a2434b803e1aaa0a3c04302fe00843038219044a00743ff85771ad6230c052c19b05d1010e0bf80210c0e3f440bf8021013208ac1a5867f0cd202940768043053a3cac17c88c28087051c10c822500420d2c334822b013219fc052817f2462007c02140a59b6235741598eb6808748a400e80ed00860294015434b828e05fc0108099043208ac112801d18a22ed475c80ed008619ac914802b003e4afc052c6a3091a3e740ac80a504d60b541344147804202640a3867b0cf23ae20a3c17f050e008404c822b044a07ac1be867f01421cd401086690cfe05fc303860101320864115822f044a0074384834b028e3f4472581b308b21c4c42d83430d46230a389c525052e3e7400992ac86fb05fc01086071fa208ac2b0417f804208ac0bf867f02960df45ec46779f92352a1bec14b004205fc33f866b0c0e1804115801d06ae22d45a8801f0cee1b7c3938f0d06fa1ada33bc22b004205fc33f814b16a20d5c45a866b0c0e180410c822525ae129c0a183490d721aec3698f0d11521104052919c894f0cd49ae4349869209aa0bfc099044a052c0bf84a71c820a9c6a344a782fe08bc04c814b0cee08ac04c814b23ba0364092873c82ff08ac04c802102fe129c00f88b50c020864117822519622d946cd87130d2218d496b814302a6473c0678cfa8e2719a40a387018e121cd2253c099045619e46e986790132052c253417f8456026438041479962363c6cd8dcd1b9e024c0bf4021813208ac01081470e761e148b347018296102a2a7c80b08b1051e010822b0e761c4c38081470a9e138c242454f8a4a153c73447138456008439d92bd2562052c1ab47018f0a0d5a22cc76f08b2030c4d18ac7133511664888ac712150d5e1ab8dad08b23a92223c335068a3c0c6e482a91d35008600f821904560894380873b004109960dc8b8a80434af414e802100364afc3da87130f0a314416482c504ca099c2a780cb088e3c32389c34305861cdc3c28c508e03007c95e82988d570cd42f8cf031b920acc6b7440b881637446d482ab1a6d102e2058e9d054e35c2253cd73054e3a7a233cdd31e320acc6b944598566355a205c2a90566354a1d3c6071d321ffa04cc40b08b2176c22c83a701860264304832108e61e9494a895c88b3102c22c85f9062e11d423084670c121f943ac8b0515e9119e230801f14ca45ac5714459874e030c04c84590e264a543f5445988160e9c0618609003e24f48b5896c881711ac2298099081611641d380c3003e119c3a190f70a1e25044be933305ea24c2233c01f074e030c4a0897f06563f6c4be440b874e030c235846712b90e9e1d3846b206625421d3c099074e182422985f9003a0c5c54c851b0eaa118454a8f5121ee032406383d91296007c3ac8a5112ce264c3f084a720f50e9e333889b081617c494a83a68be31d743ea440b86422a6494a875c86971b7c3db40998be20d2c20586ab0e020262389c47508e2257a380c34b0c6e0894117801d0c8620bc293848d0be21cdc0a1814b131e1a8c34d88b901ba22da04cc63723b602641d3c475153502662c2858701320e9c44c8d6112cd102e2f88317003e18642fc840b156e4cac4a893130e2621647f487010d622ad2205c0c30c3217e418b894112fe4b0c195871310b23fa420587008d570d2c31b866788d611b4190434b8be218642fc8783003e0d2c235877f08c20c5c2358ae514ca146c37486aa8697007c2f887830f5e186411782250bf20c5c19086670cd20d2c22c8aa314de2bf429092c30d570cac523434b88a60c5c5778a6915321ba419587130d5621846e187c315d203741a547af8bce192496d86468f0718242f887af064211845528b01004e2bfa2f8c6350e7617c23b7c913018626923aec47508c62a8a2f8c6350c8a17c430583148be318d4322801d0d9a1d743c187bb0ede17c452c476f95d6117c529876f14591eee4a8894d08be254a3c1c6450c6a030c3c187af88ea1e9623187428f07227c190474392e2030c55145db92d2030c54c45399c420a9c6a14529981230720aec63504fe09aa061c0c302ba04c419483170a3623aa061c15d0652212c0614349859609a2061c3490bb629247a589cb04e6030a1a4c15d062e14a2061c15d0dd6176c524813106520c5c7f38349248a2c4c3dd80c101861b5c1a18fd90f5e2bec28782f70c8a1d0c22681ed0e5a1a241354529918a2c4a27ac3170fcd12be3539285110d057600f815c895b0404549415d8f4a057409785290bb63d2c514415d82ba1e94097899e82bb1e94097851b062e210c25787c1203a3cd453f8a770a361f0480e8539095a27f43de8fe90f763e0c18b92850d4e1c0c27a815d01822322294c7a50a521e0a421c31715e514a618b85290f4b210c98987a49087233c1908a7d0bb6289418b86b110862152467c5db144a29f4358887502a6053c4488f4b10b629bc4ce850f0eda)) (q (ReplayFast.packedGroup 6 0x8a42df873502aa192492f860525124bf40acc1f5055505560a390070a66008400e8397067e173c3798155147212c410882290e920ea20aad04d028e29b40aa80210ba208d42fa81588753347c2df83a905550dd60a585810afe160c00f81470b6228e482687350e761a0c2a785c90b960ba49428fd90dce18520a3cfd3250a1f5439d866f003e1cd400e81470e460dd419285cf0f6e3f4c9428683209a053c3e986251f7a1a4c2a782f9070a22ac43a897d0c4241720a3c7b70e6a007c39d904d0fa6051c42d85ba8fa7053c3418021003e08d43e982da8f6f1cec3378683209a1cd400e87e505d2075c0f08723003e00840a782350f6e0aa23f2cfd3250a1cec3378683209a007c39a801d0b620b0c1ba84ff0dce143c37886f3148a0cfc30ac1250c2a1f5645f80c3072918560a783170d260be445588cd0c2a25f20a3c5830de6051a3e9c66f0f6e1c5c378871b0532094c96647b784ae0dd2294c529181231741598c0c8d0b1b7c39743758e5e0dd46fb42ab9d66356c1558e868b7f1edc65541d18d0a213a075c52703a100ce32c805b00660e842df80eb10290c061618300870b0e144a58949129e21cc4a847c184fe1cea3ddc7bb1aa60ab46d447bb85460a8469b47b799a60aac66447af8e6e0d5a3d2c3650e4d19361a58e7f1d02193473a478382220b92352c16f02e605922d9c5b30d491e0641e92af00551dfe41e8f4e86830d04973440d82a23f74206828a8eab26bc23589ac8bff17fc338c9051531100617484010ce11c4e0d88d7c8df31b7c39346bf82e22d6439846b98d7237940d48c468d7306dc0d58c2e8b6716cc70381a918f116ce0db85b28d4b1a946e346ab848208e2352cd850362308a2fbc32f065a245a2f9cddb1b1a06c461645e79a6611c4544449989320ba2117c22f134917363c08ab6897312e449a8955066628d22abc54d252112e649a8a5a854b042c0848e4300550a762f985e702c9074605e84288383018c01540b58a1a01943404083810607040e780b48383122414e906101061d240ea805311a613ec28482a5115a1a92041c29d01061d2205ac29d00a61224830858f02de143424784c309721be42ab86b9041227241de80b50492091c58d815f16b102d628680b5049e057c26340b5898613142fb4083853a1224830858f091a130c25c80830df2074c0e883d508fa087435f873b000a23845f240838b9a070414e848920c205bc04181e9017a2722041c509091e13ec1de8083016a109a2e6c1c1053a1224830816f091a180c2e6808903d107060e081bf0d551b362b485950a851ae624490610a12130c27d84b90df2087c21346ab854a122414e90610a1213ec45686aa8d0f02c401545f78b5e2c6a2b9c57304e609dc5564573934609e44e3429d8d0e17dc1cb848d091e13ec3aa88e9004208440bb883f053a1ae438986cd075315cc1fb83a88ebb02a4015475589f617dc286868702b51c4e59a8b3b05562ce2366cb4d17c20aac5d346b997aa2d2c1558ba48d571cec5d946878d0e17dc26184b9009e046c1e98acd0b9e1a9639d8b3d173e036459846878d0e046c343804f098612e41e981d315991a1e2fb850d09f608740ad45f7a296012c343816f0a16142424684c309721a941e983cf159a173c2e681c1042617dc8bc80b1098d1a960b7804b091e02c4040802a8d0f05bc28484fb017a10a401082150c060884286848d098612e440f85cd1e7505b60b4816b02da3782200c81701da100230ec1a10b5d15764dc832108da26da263c4c70986123c2ae435986b208c230bc6870cf608ea23cc11120ee00aa22bc45721250e66053919d02c90d861248398861f14941b0429382e211e20b0c0c702c1081619e90e307ae0c3c10282930ac916e60ba869d0ac9166e00e884486bf06bc1af44f3816e13ca1ccc17107310a062cd88368403438c100417d84fe065c1408d6b0ffe05f40b245b3835630e2140c5550a920a047b7455d80ea00aa2a7c0bd0c121092297c27f0475119e63a8c950dfa324216dc937197e341c0688e4a800f0a1c003846705b62ffa21fc0b702f608ea154c2870e7a0b6c21f8bfe850f0aa414344bf81b6315223cc09b00da00aa233c43f17de001a19dc4bf067510fe5f7861c882b296c52b812f12710fa621d83e8880b3e4c2dc43ed8a5e10021bed0db07da04b21a5c34b0caa196c791434b9e2a193c78b42ff8d6e1cba17cc0c311420be455a82bf0bb50be609784dd0a56296a16dc0d701a22fca154c0d511790a1e35280df0c2d0996299873516a108be4ca92b7135108ae23c822b1a8a0aa46a4422b854e3672112cb8b04ca06dc6cb421997d6194c5ef40438a6210fa010c14b0042182439d8042828f007436f86f10e360b6c14c4099882a3d82021c0210c06182c30482190456089400e8043082a101404c81471fa231441178555091a1a8c14385b305fe45ba143c2c50d9a0b0c7f5422f8042010c208860b0456182404c81471fa2314400e882f0b3a190c2d3822f024a0f4c241422f89ce120a0a3c405082a051a0bfc1e70a9d02660108043080a1054305822b0132051e1ab8b51116a029635c869b0ab902660108043080a10542088219045608bc11280990aaa1234351869d0d421c9c628828705f2099c13585f100da432c0e48055014a1f4c28a40a5803e484204cc0210c16) (ReplayFast.packedGroup 6 0x407429b84530a4610941b3846e850f03ec0f08021042e082c03486bb072a3c941328ab922d62962132ce830c9e3c9c12d86c681f7063c5188a570286085c10581ed00d20c5c2578ab512a20afc07d85db156e149c36b92c50e52096c37884ad0d761b1a0c7c18f14ae2ad479f8950831f0adc0c781430422007403484970a4a04049428ea31afe0ecc2c5863a831f0adc0a1821100d2124435d83951e06100c25c91a711e203cc1ab41438286084435d818f029601a428f8c50831f050c35d8211041601a417e814b06ae15dc128854d0d461a8412c87a504ae231a0a1c2590286052c29280690f9e1c9c3788a928287082c143825104b2095c0fd821102aa231c18082cd059e0784108801d0296050c3d7826501e2063c854433b8a9e3c7c78e864f1cf5078619d928503c1079667980d91925078619d81e5042200841058069094e0adc3ea8e831e4a377c2ba85bb04b6094c345868f1e4e38642298193034e32540f084588b7701a410b820b0d8d129e0f2833b03fa0084105801d00d20ba43ea840322e61c8c31a87270b961b7a201c069068a0cd4781433b8d7600841058069094e1a2c12a825903ca052c0fd82110a4a100c751801d0676468c34c849910ae1e0a201c211042e2aa420144a782960844034857f10da274c3d28fd1094e07940a582110afe3f4413282e706eb1aec43689f505d235fc08683af1f9d079610881550b760844010820b00d21a2c8b9825509c207941ba8eb08ac301a42b045bb84220084105806904b2055434542fd80d2360462882fd1f3916c60348ccd19660a9c65742fb85ce127a143c2fb0296008403482590d1609441088491068a16c416186770b760b9c354828704e62aea2ddc069096a153c75082a71bb516c601080690d16441c2708ec3050d153e57b8e7f0c961964740452980d22ea45b582a7169d147e161835689eb013c46944b59aee35e43258d748963395454b8e5a892b15442af860d0d49105e04f81410012105c9a5440b902e01a46284403804201a40a5877104fe45cc25343ab80d217cc61983ab054e06ac6ba43b380d2129a1d5cc33054e34f40db8c0a875333c432c8cee874b3c5478886591ce90e162bf85ee87070e0c32d888287073b5432c8e5486a3396476f86531dc903de07b91e908c60c82183c2b10566370217cce6105f219643278ef885f30ea477b42dd8a622d1a143c9150186269a131c5e106bd08be261848d117508ae14c86f10d4243720aecce719ca192c67440b989fa149c573406980d21cd439d815d018625f40f58021003e250417a89310172224405e822b12ea136c28f884110a21fb424a835d07ba3f62115c9710dae25f40f5853309124a140808d7f09ca2c14853869f12ba4d9c3b6876e8173030c4be82f5126207ac4b4822b017218fa115c0c312fa25a49af88530f8621443f682f51262136c27a84b501e625749b0884310490576034815d0e6a262c0f583170b6205fe28d80c3062e2514315901309ae1374428840b12c240745828a0f12d9057628d81eb0186007c0a384b9128a20b47fc9012828f137c2958351125502e6080852502b901a639a873b062e053c0f580690172051c229817f12a22ad45188aab057e1b247878671112a20e20bfc47108d611844508671103603844a64147803e0b7205cc1eb0286053c0a581530e6a14cc39d801d09124a1454987cf214e1bc428a81470042007c05c86710a42153c7f283b312a102e62728d7f0912224405c840307c61a7c45082630ce60a1c03d8283045d051e229873b028e00840bf89b504fe1a320f5c6a7250a1f52034c73b04fe01a20bfc01d0bfe02e42f3406982a6052c39a80690d76057654986f11fb101a600f80210e6a1b5c299873b028e057403486350d1901a6942814b08a60be4115806914720b9c09284590a5206e40d98dd880d3114c08687b502fe049c09282bb076a01a41838c81096211620bfc17f058a07ac75d8458845708ac7278125058a05fa0aed285003e008420a87350e76051c31a868d02ba0be6448847b05f20e120aec45304224a14010814f062e0d0c7a5933302ba1d2428580c107ba19c4310847f23260e94424885107061f7480e83ab06461d0a2d8ca331f71153e52d89550f6628d21d9c51b062e137c29b87f90ff63fa43f9919321ea287a16ec2dd092e2aaa16ec3b314ae2ad451887ad05ba40d21d9cac7222e296c1d98a1e892f2abc52a8497145d12c617381e4894731946258c1e881725e40618aae8753194c77e43758cfa030c16dd20912150aae37284ed09450616160827f0ef905560a5814718a23f4c5ec8147829e050c0aa86bb05561cd484f873b0cde2e4c34185330a4a0dd44e988ed209a00840a385151c9a061411a825705b506166bf8525003a189424f80531fae173c804810b03090aae0aa8735213e1cec3378b930d0614cc43690a70d7623b482680211afe053c09281170e82075c11a815984ae0aa20aac15502b24a140a3904d0e761a0c3ea83a902960aaa1d4d04d0c4a08a43498bfb01be3312155c40b0456053c09280df17f505660aa873b0d06413494287d50156049434980dd01b6314a0aac14b0e76051c39a900706ea00740ac86b702aa15920acc147147208a42df82111a3e008425886490b8a1d240ac4155828e28e41088d1f209a1cec33780210962))) (q (q (ReplayFast.packedGroup 6 0x3aa20a5c01f034a07140a54153803e47e40d592f71dbd053e00f86891dd103d613f801f00f631c401b820d1c52345420f87990f723d0476f81df00822f045e18ee901ea168c911929b076e0f2c168877d1b6903d600f861917822f0c1378ea9023204ac0e88ded210501ee03b801f1a2a00dc6e08c71006201640b380d51dae05246b4820d1c52025c20f87930f2e3e4c7d28b7b1dbe3ccc76783550af605e43a3807b01ea0d8a05dc2eb1ea900de00f8d1519b2054c0b6801f047602ec00f82390476370476f80370356053a01bc01f047208ec11e801f1b823b7c66c80371c0247e43c3877b20e905ee0668cd882db03346384155803e3aa20a9c01f1a2a33640688ed6829f08f4700414ba3f238020a1cee7003e0c1c081c1491ad103a600f86831dd1030e00f81ad0185039e00f8ee88187094c70040af803e0c7c35a8eda814b1314117408d803e1eec14f4073873e1d5423889b680d3042c032812c8067007c297402f89ca465c3b44023844a128a010cc31004230d460f4021836e16d200fc14b018601a4010801f043a00cc01181031921008e01980e703d6054c00f8073043a08a4010802f0e924ad494b80a5005a1a7406c802302da01a470e8d4b0db639ac6f78e4501263e7c1aa805b01d230fa017c21d045200840118069011a029401780d91c3a1b6c0a18f9e814b0084061802300d2312460a86dd006a3e12046c1d702f601cc2c6821d0186008c034808d1892305462a8c41191e178401a85690cb23e141af83eb011d02360bd80730b1a1c140eb81a514120874114802300d200bc06c8ba11c3a39ec6f780930b2a0c140468e811a1a050c05783eb088a02920a1c06900463874010875308560782019c0e7003e0874114802102a6030c011806917fa32f46788cc7197217840d6814303ae0ea467785690b2a00cc1af8543131a338a0a1c01f045208740348cc701862ff40738cb9035a00846788b3f03d6054c039874906ea338c0198cee81cf07ac0a9801f00e608a4010802300d206f41749297056e0b14165869501ce32f46788caf19c233342f082f301d20a3c3d181f081cf054c00f81bd03d601cc95a802d0e9208a407380210186008c0348c49029e3242073c1eb02a6007c03981bd256a00b43a4821d04520084011806901ce036470e40e781ce040e06c8e7e81cf3e1406c86da80e708741148154803f00840a981eb0186008c03481430446007c71f8c951bbe33d41ab8f25038238640d48fca803f050c11180c300d2039c2d88181003e30b46c68247019a040a00fc1810286088c07385b100d22d44294802102a6007c061818d03860ba41ba82cb02524d6c1238073020609fc1248361130612d4066870c831b01a46f982a71a7d06060a1822301ce16c40108069031606440c6935b0496040c0c080c300d20334616418d8042030c01180690302364c6168ddd1b5a016c17982b9111906060c08fcb0319064603480e716a2054c06181a506ea0eaa0c6c0690955060601180690a71039e0a182230042030c011806901ce364c6598c2d1bba00bc7e8858b1f0a0fdc6e540e78286088c01080c3004601a40738c4917fa32447e880370b16053e36e8f8481cf008c0a9801f15520b147b88f5501ce0adc0a18223004201a40a78de71c2e32e42ba8fd10afe162c70a8e0b036e0fdc0c8414f8062088c010802300d2016c0d4814f1c7a33c4049818d0f0e3f1c0c0873e829f06a402d92330841050e0a7814282ab030c0348c951d06036467a4153818601a4633814f19aa07d4034814f19aa008476080c3004638946dc815502a507d610e80d91ca1078666391e11cfd07060e18fa0831f0e5c7bb41538cc23f2a061c125018601a40a78cd4828f010404d81c08287008c0a140c3824a030a081c0690e49030e08180690186051c34e814b02a605fe54986ba828f049408185608287008411a410381563bcc092802300d239447128021046a3b043128ebd0cb2040c3a481f51d69040e76085690cb217840d281bf1bf216541af8543072e0fac7df926081f707542eb402383f2008a061c14b17b1008e08180fb01860784011894322d62602011c31701f6008c081c14701f6030c0a181e1064225040bf86a701860c5c4be818f12fe0cac0819048831f1aec24880c312fa1a9c1088021042e082c00e8069258a1b5c30c87290de20e144e988310b160f742ed889d0bf6114c6ee865f17da3c220bfc0fb018607841908021042e082c034897d0d620994792414781f6030c0a18069028e24c44a0832705123a6c8d38aa9042201a42f88f9d088d051e07d80c303d6051c0bf410389d613b4010820b03da01a418b832b1cce3bfc17b864f0f62216449940fb857e0a1c07d818f0286008410b8069062e146c1668a5b143e137c35882fd0e06214480e8535236214dc5278a5108a6040a17ec6e7202e4caa166c2bf050e149424480fb031e07840108217041601a418b82cd146a0bf41a583b3153a3f3458e8be909aa137454892851afe12b408683ad10fd0ece28d8021042e01a41d983dd01d60f641ef90c1154e10c455e43b3842e008417e86eb0a360c5c1b38a9123aa1fe47f4853c869739d478a834b0cb23f3478884250b3a13da17ec45308d2117c54e8523154d0b368b580fa857f0a1c07d81e10042085c55c846514b2137c8db851b10a2) (ReplayFast.packedGroup 6 0xa2c0a487690efe4974025857f1eea1b7c95290a08097007c0a4804a80af007c24688ed080100fe00f827f047602dc0b2809f0d4a18d43848649006a00fc262848f17962e5c5e2872f00561a0c128805713a216645b9404b85d2205a01fc01f0a6609fc352823b02ca02f405b8635000200fc35d81f903fa1c243248035082e00240a4847b087a10e469788172012049478686df0a82164434182e300f500fe850847b082d00ce41283230a2e1fe47f48033025e273436489088067464c4cf40018066000400f827f02ca095c352863503fa07e401f85cb0e461a1201fc01f04fe059412b8253013e1a940f38041028e018c7a58681045600fa000c01f04fe059431a81a50e12192401a804b04a201ec0008e5b1a2e1ddc00f868301ae3b62000c01f034a19242ef805d19f233fc2cb8f7b0c3e0004202882680bb007c0d2864900ba37ac06b8dfd0d061dda03dc01f1dd63464702805d80ba1662025c01f0c6a09fc01981650d4a012c27e850f0bea1cbc36f86d10b961a3420380a7223e05247ad817f0b21012e00f863504fe09b40cc932f0066059400f809f0d4a05240a0804b0de21bd421f802b05324972025c53304be1cba01fc01b0dc2497201dc01f18da3b646fe80911ca900de00f8c73186e30846268c6b07e2136201ac01f006a3b9401b8e59007e34540678cd900763ba433a8bc1009605040a8809d0e6d012e00f80371cb200fc68a80cf017a336201fc01f006a3b9412d801f006a3b9401d8ee90cea45e401b80bd046d00ee00f80371cb23b5c06f814a806f007c01a8ee50076007c01b8cd9019a052a01dc24f1a2900de00f80351dca087c01b859d030a050a01bc01f01ea31c410f8dc1006e380476f904516f500de00f803504923b9201ac01f006a3b5c01b8cd901b6052a01bc01f006e087c01a8ed700f6186401f8c7100761a3405c80bd0ab900ee01b81d9007500fe00f8037043e396401f8035803e00dc06180351c0206f47544035803e00d472c80f518e2062c061803701b23364025816f0c32084c06981830c920d440eb82a5029202f444740d3803e03d463880351cb2034c68a80e722321e1c7e3803701b233641098e29246a0bac2f280c300f609e47be800d0e1210b41a2809b039a0b9c0a480bd1ebe11fa073c01f006a396407a8c710316186401b80d919b2084c13340c3803e03d463880351cb2030c70091190f0e1f2406c8cd9006e040c00f804b030e1d249858edf1d9e15ac77340c3803e03d463880351cb2034c68a803701b23364036816f17822f0c754811702524c0c05fc2c509e502e60ea8ea8806b00dc104801f006e38a401a81cf1d5100d600f85e5006e087c66c809303e61e4c3cb87891f5e02e463880350d2e007c07380b918e2179401b821f19b2024c0f987990f721a241f984811dbe10b42c986270e121ce201ac01f00f6000401a803923e635a47678e01077a1ea205cc01f006e087c66c80b91c02091c0668d148173007c03d8037043e0c140498cd880f7007c03d8d15017e00dc10f8cd901a23b5c13f80bf018601ec01b821f008a05bc30c80b901020f1a05cc01f0d02046c05c815a8187007c01b80bf00f6345410f817b18e102fe00f81a5006e396405f80c318e206e476f82131145030e01b80bf0426007c754812b034a046472c807b0c322f045e18e2901863b7c0d78e0100ce0d2498140c3803e3aa40908d690256069401b80bf0096046495a8ee700f634545e08bc30b060fbc20f8d0b19061e4c7678397031102fe00f807b1a2a39640678cd880f7007c01b80f518e201ec05f8e59018608da05fc01f006e03d4638807b034a02fc75480e90b0609fc2e940e9803e00dc63882471c02016c0a98cd90aaa09041258e291d8e179404981f30f261e240ca82b705723a548c188d2817f007c07a8c711dbe06c405f407b803e01ec10f8e5880f7007c0d281b91bd23b7a01dcde9006f007c6e0803700f600ec0748c7100c604f4355823a827b007c0d28bc117860f1476f81ab027903a600f81b3035203a201dc01f0296007c0a7803b1c01053e00f8037029e094c0b2403b803e053c11d8e5900f6370488c8c850075054e00f8597017d053e00f8dc101ea31c401b82471c02481c3c3877b00f6090401d823880f7007c03d814b98e203d6092815481d3396405fc2471c0101ee00f807b1cb23b5c01b8dc1048e380405f82411c5102fe0d48031240e1e2c3a885e500b601f422e8473001901ee00f803f81be3b5a01bc01f1a2a01ec72c803701a631c201dc01f16f605e476f8f331d9d00de00f807b1cb200dc6e080bf0076015c0338e01034e47cc3c3877b02f23b3c20983bd1606050a01dc01f017e00fc01b807b1a2a03a476f8593003e1a9472c8dc1036a059404f86e11ad200ec83a801f17822f0c3bc875723ea04f205fc01f00f6396405f8d14807f007c03d8e591a2a00fc05fc0d71dad00fe00f803f017e072475440bf803e00fc0d280371a2a3704700805d23e61e1c3bd801f02f23b3c20983bd090900fe00f803700f6396468a8dc1007e380402e81a723e61e1c3bd81791d9e0ef47ad403f803e00dc020807b1cb2370405f92991dbe0e5c1de856f036a47f47678811007e1dec794407b803e00dc68a8dc117822f0c03d8c71041a38a420f87930f1203d476b814f0296054c09ece01027a)) (q (ReplayFast.packedGroup 6 0x121633f873a8253009c3ce81290736106424241118982044469c41b58dbe1cd2019c033036a0a7a186c3ef025304a418643d18c9e192c0e14265846a09941d0822e850f063414383a1053d0e6e1e8839b004d080609c8201071e058c28787e889bb08ec96e823089b3088421244d58712009a262c739000912e69998734869b318c3ca834c895b02f47ef44ab84b6093c118445b8c121cca21ac5b901e10cfe19f8f1887ef34340688e74810712240418fbc87df0f4401340898112009a198c3df065343dc01340a18ae231dc17680a0861b0fbc33f839a804f009c4b08027066210d42554027861a009c198812f15b1009e198812f1142116c1948331004e289c38783f704e622444d88ac31e96283c8888a3c88b70cc421a812f14c1009e198802708b6228421a8a630dd61c4441d86a7250a2b4222dc02712c510d645084350eb6116a21ac30d004e1d6c56d4399873a0e62186c3310f4e2282098c31b0009009e450830d004e2584530813113420cc2013c02711410c3645080270662258438488a1061a10d45618ad9063e10ca22dc45b086a009e013833088b710d4198812f12c510d61988add12c228ac1fb84ad0fee10d438a8ffd0182186422d8a3c895b04e446b8f35141e2b3c3178ac28663257454684ad14be1d6c19844b5858208ea256c95d151a0ca425644b1816e1a1a198cad7066212b64258ad4895745ac49d44a78e7600121fbcac512b604bc56441298cf219ec09442b985120fdc0ca41b5806606cc0da82b889471a8c34d8360873b02c41ce439387261872166c5b90599125e30482b3817a08ea0f5c2b303d51196232845e85670acc0904495858a31f40d1446f9eaa0d421cec1fb046104a61478129073a04f2233c6811181119615782ad1af5117e6ef8223056234ea22ec13905990ede0fc83b688b3265c484812f1331111e39a8445863e0012130c53304c21c9c7ee86de887f14440ad443981fe03e40b0883d255e1b82114c0350256192c114443199e234a40668c90803f007c258439b803e0e6a210c01f0b790e0e00f838286b3007c1ac441f803e125220bc01f1249101e00f86a4870f007c1c34401803e100214ec01f05390d0600f8340880b007c30b4403803e10fa1f9c01f08cd081600f82048733007c1cc42d3803e0b4a0bec01f02f90fc600f886287df007c7fa427d803e09f200bc01f002d06ee00f81ba87bb007c45743d9803e1dd21e5c01f25cd0f1e00f88a4878b007c44543b7803e1c1a1d9c01f10650eae00f87cc8267007c09941ef803e07ba1d4c01f0c210e8e00f85a8812b007c04a4049803e01220e3c01f038d080600f8200873f007c89f4385803e2e421bac01f1659009600f8024846f007c11b4203803e080a1b0c01f1a5d0d5e00f8f3686a3007c58a434b803e2cba11dc01f04750d2600f930c867f007c98a4317803e21ea189c01f21c50c4600f8d4c8617007c44942f1803e0bc2183c01f10ed0bf600f886685ef007c86f42f3803e4682118c01f04610b6e00f86ae859b007c33242bf803e32d215cc01f1b050a9e00f8b60854b007c5ba42a3803e2efa14fc01f1bfd0a6600f8eda851f007c7694289803e31aa143c01f1bf50a1600f8d1284cb007c768425f803e3b6211cc01f1cb508d600f8c72845f007c770422b803e336a114c01f1dd5089600f8e028447007c6e2421d803e08e20b2c01f02c9085e00f8b828423007c5cb420b803e2e620fac01f177507ce00f8bb883e3007c5e741eb803e35b20f0c01f1649077e00f8bac83ab007c593415b803e056a0e8c01f0621073600f8c688393007c76a41c5803e31ba0e1c01f1cad070600f8e5c8373007c75541b3803e37aa0d8c01f1b3106be00f8e54835b007c6fe41a7803e335a0cac01f17e9064600f8dbc831b007c61b418b803e3a9a0c4c01f1981061e00f8c4c8307007c5a14181803e0c4a0bdc01f061505e600f8e2a82db007c7134167803e378a0afc01f1c59055600f8e1a82a7007c621414f803e391a0a5c01f199d051e00f8c608287007c66e413d803e3b72095c01f1dc504a600f8c748243007c7764103803e397a07ac01f1d9103a600f8e5f20c63372073c01f17790176320805c81a719f48b082da818704240154005803e001205cc13702bd027600f809d101a359204ec09d1a6a0a8c6d3409d855a3542048c01f05960b546a6407b985225cc61d40739b62007c1568ea680bb1b7c3964057803e27bc431403d8b2a3e4c3c4803d20e900fe6488f1d0362385a01dc6f11b0d00de35b87348067007c8e68e57034e36fa000c649006a18d413f803f00ae000400f870904da1c6c72f8dc51c0a069c03d4001803e00d413f86a50476059404f81f9007e00040a48057006e1bc4289850f03fa18d401d88171a9a1a9c142801b00ba02f40659041228201cc019405d803e0e8c270833f0fdd00ee00f827f02ca00d4352823b013e00fc000805705d200de00f850b04fe18d42998649056e49a436b834325fe04341728c59017a02dc00d8f0d024a032c1c78389085a110435b90090ace00ec01b80df1cb636640c98dea8077007c76c85df0075015e00f800104fe08ec01f81490de213fc0bf84011a5e0b1440b404b8bbe165c2fe87f50c3d00fe00f8635266609fc0b281fd04761a94000803f0d1a015c05e80b70c6a4ccc299814102a2) (q (ReplayFast.packedGroup 6 0x43c93841c78c921cea0e2c4c32609070e67082b51a3906ce0d98bf701a2300a0d9c0d501b6328a0d8cd1b19be033463b41af870600d20d6c50702b5069e29986d509a506569078bdc8327054c235882480e701cc6ae41918e723d9438e418d85920b1a0c4c2530dc5061e8308fbd08223eca0bcc411242505b678883a11e0d05a620985dc82cf32441d08f08814707f40514153904a243c09789ba829f117c23281ea8297317c72280d9199900ee31d803b0c6a159436f838f202a18cc287825d050219ec0fb414789ce009a078c31d0829028e11881510abe154c2ad81650ffe03c405185e9053a152c0a3826b046205040a58164828f05942f48231028202dc2af85530ab620bc3ff80f101460a742a581470526099c0a5c3450e7609820a3c01b091e47b42988fde81e303c41a081650462156c2af8553015617e43ff81470a621ce418a8b52828f08c42a9855f02ca17ac2f4854b08ba028c331800881e302f411840a3846202f4118829d0abe2134051855f046205942f485eb01e2122c900800881e303c42a5823102ca051c2ad85530abe10dc15b85e90bd60a740a5801b091e002429891ec829702dc3bf8293062a05040a880ab0bf21cf41a7814b0e722d4a0a5c14102a212ec0048e6916ee2f5c31881930af62f4a0a3c1650c02059411885e90bd62da4004855f0462059405b839d083217ac14e848f0f021202078c60102c9028e134826b033a0b5427940958272060203ec32706662432001c003006901e612887ca80bb053c0a580d9028d016e051873925f20172019c57100660a12025c27f094d00ce06a80cd034d00361e98026801711f4013400387a208e432c822e800300cc33f800300021cd2001c0330cea012c001841308fa009c13282870cfe1924005800d0426054a006c0350bbe01e43808f7a8017012c019841308fa009c143867504ca0fac33f80350c9207b40b481888007012c019867f006a19d43448649057a00341cb816d000606cc112829f02ce177c04a83f50ad205ac40787f108561dac3cf921f246a187c13d800b0dde0cac2a386cb1651000e00181c3047215a4782400380b61784001405b82d205e2001c05b01e208bc182815700061d3c03e416d830e06340e281530ad2098a006c0271f7e11fc1438265085a177c04a800d02a63d5c3dc878c809700cc33f80350cea1a243248237047605b40258191047205a602d81688323016c06c822b02d31c042cc404b83de19240c381c5046a15a42ca85df02d2014c02583ab072e47f412b880f0fe207343ab876b0f3e3eec30f832f04f5012e2ef85950ad219241f5804b0bfa095c40c874b039a1d5c3cf870b032905a611a85df0b2a15a40c3816905120ae40c88355009620643a585470eae1e7c37681959f763fdc13d4191830e0a240ca89f9046905b60c681b301b20afa0aac72f0e6903c62b4835e806709fc1cd82d30306013404d8033229605bc2c7868d02aa3efc83084e307aa3abc267838d026a03f407887e10d3a18b20aac183229600d432483eb042606240b681c3036606bc280815482db037c0d681c90d9a05b20c4c18d038a1b340a9403384fe0b4c0c181e700661a3412d81648307060c0c881af01b606220c8c0df01b2069a0c1c1870ae203740ca41298476161426e41158e5e0b9419a40f78cfe1ce205fc05b009316540d59184808311b423189b2806705040a48151006619e490780410afa19e425640418cf2089c24482110c6215cc84581c6806700cc020821b042d010639d80410cfe089c094830d05a6186c1c481b080830524116801d008204943ce8311081635fc307404182a2050433f812700923f740a4822d024a0454188840b0b0a01040da90868093130c2448631079901062c2815102823f7420685b90a1e0e2c3f18734806701240938049044e01040f6803324a64c9439d4033890a089c1168041006605440a080bf01ee060c1c49335079a10740c84183817a02fc1cb81828323201c7ef4183844e08b4020803301ee050418a81af03e607240c881ad081a0ffc39c86530e32097a07bc53101ee07d205fc3970082089c1168649017e0a9c10582a307fe0a9205fc04902a205240a0822d017e0f3460984c3071610347ee84a3024a007442f840a817f19a40248227008207b420e88070762099c15d80918e3e1cd2024c129017e060c048804907aa3fb40d8c38d23d9024633f8b69012102fe0948227045a01041058211038606c40d984e702a205047ee8129072e02441cd841d10f219240e5409182a2050420c867f106a39a4318404182a205041138041041608447ee80910252060c05f84cf230e0f5420e85870af1060e2738128817f04a40a881411fba05c405f800f0032006c1c68eaf07a6134c33f858701af1b7c39c40bfa60605c40a480bf025902461138125029d01060b881d50082019c94c8127022a024433f83b516d212c4279848f02464c0a048c1d5024a062c0f681d5022a049c09281510292035c0c180bd00ce010494c8227045a07841e6838910260c548f68669012209aa0f0c80703c1060e900818283c3121c033930301220b7a0eac17102a205240a08129086a114c06f8049073607840ea830a886b04a40a88149028212140b88049073607d40f9830b813601b405b80bd0c3618c42c38fdd0056133c1c584350615) (ReplayFast.packedGroup 6 0x84c0e780c501fa014c2c5849b035e023c1ee87c5080a0d640dd86010cfe1b8c01d825704a621bc40581e701a5084e13f80fc839f03f4029827f076503f602982d3094a0f7c05e8411081e0ecc10e8173058207e411e823f0482090c31490690392144c3408047099a1cbc39d80fc839310e40ad41bd967a2cc40668b44835f01340de4187809a02f415e40fd8572070c0e680d2803f072400f865d0caa08ba078c77312de07aa041c1af074a01be2368475063e2a6200dc01b01fa0b6a029c0530b1e05bc3828187039e02f4304806f0d020b6c07980f9057e002c2cd406f82de1d240e780bd010a061c141858f00a60e0c04180190216084c15f8101250a22040d680690672134c037831901e1084e00582630615073e2c780530e0a0e0c3a4808302de41840478101250a02249b381cf042602c41b681411d460ce44e98467030206cc0348533060e1cd41ba41878b1e014c38283830e92020c0b7818720c2023c080928501124d9c0e7821301620db439d84a71d460ce423382df060e06ca0e7c16f035a0b6c19c81b2830f163c029870507061d24041816f017a02140c382bf02024a140d682db03d2073c39d833907021b8a0c3c7490582061a0f4c56305b5061e144816f0e9202f404281eb0b1e014c382838303d20b6c08581f5025a1cec0eb86e3030e0cec11b41e982de1d24042811d051207ac39d86e3075a104414f823704a607a21d6c6bb188a0eb41c7827907290efe15181ea8677082412d833a877b117403443bb83d61cec4b743b9817a18321bac2df06e90e865fc8ce085bf0e8416f40a1814200cc0d8825f85de178a0e4c01f0392194c12f43b588c611d452042f7814e467411b417d803a05340a4816303f20edc37b817d05ed0ebe1d781ea87630c54240873c875f199c23a831915310eb667a8c9501b63c621d5ccb3185a036c6e9416d82da0fba1d4c069029609041d0c3a9108d05d60ba8173062601a41ba83a107530bbc1768e20874305d40b9831300d2211c1ba439b83d6199c23a88de872f33846e48f0123163bea1c7c4bf198d052e43782ed02950e3603e8068871702f425a43899a4a34843258d228707051c27282be86ff047c08d86e10a7e06ca0f9c1f304c200321bcc08706f10df60fc816486f71d6c0344379810200aa1b8c1f900d10dbe120821c83df123c284850d116600aa0d9c10b03dd06c60d981b086db042c08484b086d707cc013416d88e605b2101c04d04050da618e806886cf0cec34581ea86bf16742ea435389aa440a1a7c32505de0f2c034433382ca1074118430b83ea009a17dc54d0a921252172c31b00d10b863e8868d03d50b7e0bd8068835b13e40d641f189fa10fa0dfc7490942436c89e41ab8dae14cc23c40af87be06aa03cc6df00f1022e033808a80d30b9403480ae810b021403f852703a903ce08082de81c30194269808b050101a6034810d01c24a14080852509ca4a4475186d3024a0b8418881bf06f9038603484150d760c2c41d86b5063e1b9c0908fd90e6901a620a806901c102be20a8069015e0386514812f125502be057810d082a038428c8a0f0ff2200c3ec8fe90f860c7c1859285020235fc2928ea31fae1a9c1ae82fb0e060d4c1d484f101b23cc2070c51b082a0c7c25380e109be04bc358924b1f7228cc4a340af815e03cc20a86b5063e22c4253875906ba03842fc812f00ae24f2070ca6b128a224407040af88d6124420a86bb03e220ec18f80af0dce129c0908675097107c624886b309dd03ce24880f303e10cbe32484c48657135422783218c6e07aa15bc60903d507c6415904309dd07be0fa84d283bf13ec286815a80d30c7c03441bd817a023a034c321020213949428525056e00745548069037a0c448d5849f05b601fc0858fd6837b0c84080852500d2056c09b8507056e122409282e9037a3c34160806f83de060c0378441019506f6942869920a501a615b8321003a4a14554810109ca155c6bf8525091205048cb925d00d20ba408b84f3017a023c0fa81bd02ff05fc13e86990a663c320dec1a5024a06f446984a7067200040f88f0c80d3007418881df09620ce4034432185ca0c8426b913125162512190c2e50617232c49f42e594fa0b945128a571d2e2502172c30b133a3d2c172430d84fe07aa185c30b0f7e1fcc53e887506420c3453a4321a50a35fc3538b0905110c3653e87bf0fe61ef47ac82e5206a309c51280f31fb2144c1f8430b94ae09cc4f08a5685cb250453e93131096295a16fc52502b50b5e26a844e83db0b5c350829a83d70c840f681ea8357135422540b58a0e02d20a1c81d028500f60d5803c82d3146422b40b9809a05a2059c0b30171022e1cb808a85a70e5c24142c7872e0de215fc39706fd0af61cb837a85730e5c2ec402787aa009a15ac3cf004d0a9e1b78026854b11dc01342a388f6009a14fc3bb004d0a761de802685130d9c013428786d6009a142c3bf004d0a061d8802684f70ebc0134265875a009a131c5cf004d09862e380268473170c013423586da009a116c369004d08ae1b88026844b0f0c01342178772009a108c3c1004d02060408026810f021c013420b89c6009a0fac38d004d07ce1c5802680f305c403c41ed8e7611120f5c953025e2ae20f0c38f0fd1075608d82da82db05b464441cd8be626440db86ce8397))))) (q (q (q (ReplayFast.packedGroup 6 0x12040f58217004200c40fd81f9046a0a9c024806902e6099410d802f04ae032417c80d300fa06ac22c402f80a600ec14e829f0096149410b8021006207ec0fc8235051201240b98037090209940f384510a1e07147b485310912496c017812d09e60634174404b80760a2401b84810a62014c10b829d053e008401881fd03f607e411a8049091205cc132825308a213f42878511013500de01d8289054e08d40188021053e099414e821700a609fc32481fd03f607e402481730a4a00dc11d801b0cfe00ac0c481f70dc64b5412b80d3072d00de01b821b03f207f413f836700d205cc0008251036a055201bc27f04360d9c0fc8069006e012c05cc25100030c74000403784fe07e40fe817304a6079c01b85650b5e1b6436a92d70801012e282827f091207f40b9826d0096159402cc36d1655012e0b980378aaa00da024c1730486095412c83e903ce012433586750c6a18b411d80d3028205245e884a31151012603484810c8a0c7426240318096014c10980b901c6012401d829d006208d407a824d00b102e613f80b881eb1224240801d0a6210ec31e86430c8a159439c80f505be070c351869d028a3eb2018c0530426012c071804900760a7c14e815104fe092412684810c8a05dc39c8e0900623bfc68e8c7b085e37220bbc053042606420a8c1650c6208c2071d179110a02e633581648097012402982130042114c1ae804b04e20b040a880c102ee02e42c3821d0156038c3b087650fb21ff419189b7122627143af851d07f502e60bb8053009609fc0a8824b0426120429880490076099410b915d017217740ef83490026058c125824704fe073c8a1810d16da1ce40c682df01e9073e14b809c82ef014c109804b04fe12040a880c9087a00ec132886505820a7410b8489054e149400e8681005604140e4836d1c9a0b7409682c905d1054600e803b04ca014c109804b04fe120422885110a1e13f443282c1053a085c0a8826f02ee03f40e28f6902b6496c01784f3025a0b0c17441c5a04a0414089807482ef00ec029804b04fe07ac14f85870b16406c1148f790dfa433a0a8c03b009609fc0f58049053e09140a885870e763bec780864b1dfd054601d826500a6084c025827f09021144287851109fa07141f28531042e026c07ec51109fa457405c815a813703cc942802f1656134c34c85648097012c7b1826900a608c402681650c62161c051803b053e0a7410b839d01364b540cd8681005604142b28fab0d3a497204dc053046205942c38213013605247d6409b80a605942fc823101460124109802108a60d7404d85330a6203f204dc6310912161c01d83b90546274c145404b803a00ec029821302ca161c1188631009a1c1404d80c9090219fc029821300760a7405181650462161c318804d0e0a0a7c024804b04ba079c04d80c9004217e4132835d03ee114c07e409b8136122434080cb0a620a8c7ef404b8462026c0b280a304ce2cdc03681050af24bac07a404980a6084c024804b014605942c385790009012e025804980a6084c0a8804900b306440b2404982a2073c029821300760a7c14e827f049e092424086450e7200c66c98c491c7634146f3803100b201220a8c1cf064a08bc00e8053042609fc24081eb058209c40bb8293043a0524010803b04ca219402680c5015614c40298213053a085c229836d09a604b40a88235055a030406480e308ce1d9416487fd08b20c8c4d2832d12250ab6298832504de1144168850f08b2058c1c6415182a2008401d8265042e3eb435380ab0a620db426986c3104a054c61e874d1352030422388290dbd0a4e149810125390a4e11382c1064a00841a481630b0e09fc192873b0c76034a117c0530426028c0b2823104d6099c59b839d0b0e18c403681050af2364c1568d42839f073c19282ef00d20c4c17982fd078e014c109803b042e0d3c09c80e70a161bdc1178165046209ac13392e5009a0a4c07783a6845f0c94073850f0a1604e418982f305fa0f1c0298213004200ec13282c104fe12049728451043a0324258829108b208062fb8820839f0bbc034834f064a014c109819102ca093c07386f704fe1204100858b043a1ce40dbc149029d06462c38544804300ec14f829d00a606dc40581cd0d120084121821306b61202010c03b053a06dc14f8053101607343448021049616cc1c3824103220d3c39c41918d7230643898d90804300ec14f829d00a606dc40581cd0d122c6401081cf04ca496c0c88481050e08bc1f881730d01064622881c509fa1444786815b041a0642141c451090106de18581b70076085c14e8265047a0924123827f02e2073c0d2822f090214c422884fd0a1e14440ad804d0ed20a0c096430b836e0924123827f039e14340e283f1090106de01d829f053a014c0db805300760a7410b8265053e2c8401182d10f2106260c4835885070b44174422f80a6084e05e8411043906de4e78b9b16ae06dc58f41cf80760a7c14e8053039e047401041cf80760a7c14e8053039e047401141cf8292014411e821d020205e20c7c0f70dc505a6237814e81fb20940a985190a761fe43ec816907f2270427489c28077014c07e81cf042608bc292803b031e06bc303837c831f014c11d883f0b0e063a117c053030e0b1c303823a807700ec94240c58a2204d43c0403b8a4a) (ReplayFast.packedGroup 6 0xa34350869905d20fb202dc1a504f60a1402980a316e20b8c5ae840702ca07ec02d81b509a5016e5b884d10366030a010c015000200c4017808f1be20082017c01b034a014c0178497057100be029801b034a0004018802f092e174a017c2250043014c00d85a304721cec171401580360694000803100a60054026804700fa08ec01782e30cf2016a00fc6df0b5e00da00dc02100fe099c000801b05c2086c59b8053014600c40fd801f00f21b7c01b8685072604141a4401f804201fc133800100360b8410d8031166e014c051801f06921a1403cc07909ba1cd43484079800201e4170401f804201fc000801b05c22224034929d0c12007c0f5401b8036052402980a3000200c403f8b3700360084133821b035e02441308263006e07ac399864c8123006c05e800100623eb4029807f1a9e06bc142802125221a6434e84990621022638282da8037008403f826703f622241368b37000200c402980a30136024413d80890912149414482a7003600ac3bf806b05ee0274264859f051a029c336813f1f55027624483810a0e03ca044c001044a060c13d80310136014c11d8069013a4a7430486c1019601ac04486230e5e014c11d929d0c1207ac000845b0759022636f828d2372035c044409d8002060c018809b00a608ec0d681df03e21124065800f0702177436f828d2372116c044409180a608ec010807f04ce07ec13680010062027416380910c12168460d409d800200c4010807f04da099c0fd809b00a6222459b80a30a4a04040d683491f56056c28880a70196112426784cd0b4216e408a809c814f1224035838122ae1b7c1468da2813712f414284e501230b1c15f86c120510226350814a80ff008403f8053000200c40518089005e013405e85dc8113014c0a88173000200c402391d7057e177417080a5042218241708047006203c406b8739016a14cc38d8808803f0c7400f407f8136011c2928053073a00040188101070602240dd801b01e60b6c1bc80b500fe023c04883c5057203c2044c00100620d7405580bd035e37c404480b905c1026e2928489004200040188053013600bc055804d017a06bc105814101c60b84203816504f60db40048257089e496c05384f30e420c02071c35d017317e40a9882503260ff43ed8a0e805f0004029823b005e08c204dc525000200c402980a303ce078c04d816504620ccc0d7820b04c62c5a04dc001006205cc0fc8257055202f40d7820b05ae09ec053852509120b9c1b6834502821c82017c21b02b10086000803100a6028c03e802f04a20594199808f013648a4112860d0d22014c05182510666000403e808f050205441058489046205c41ce87050d0204142588021024a0c442dc80ef034e1cd204dc053000201f4017825102a200c4199808f041608c4051809b073a05247d680b90193168c1b540b9891205c42b280b90b721a640ce830700e102e60b881050962068c08782d508cd026e12e800100a601f401882510666023c16b8151091205c40518197033606642b2839d0e0a1a04082839900421a6c2dc83070a2901f602680470462094c154402f805e05c4000803100a61c1403e823104a6026c16d80670551026e029823104a6000408d81b080fb052405e800100623eb42ee8489035e082c0178053014601f42dc809c80fb16b42d585a306d60b8410d8b9d057501e622d80f0805f01e40cf819b08b201f4017806880f30c940b880010062014c0518565006e012c0cb8199066a07e40bd83d7052a080c118404b864a034c01dc3d702c500de36f82fe8063161c2c082e0805f1d6c10040219f5a056a004c1010a4a3f5c1b681e880070fcc0a180cd0a59000601d8053006207f40fd802f006e0ecc00180010b0e05e400780cb05461832000c03700760a7414f80310006094c12d81f900d200841b380010e75000e0298037006207f40b9803b053e099414e82170006079c12a82510012012c2c3823b00f20db43ef4079806205cc0fd803b053a014c01b829f00064b540fe81e70012012c115802b091e161c12a8367047614cc1d987170e760a8c145404b82e601e2004c0370006002401d829d009a063c20140098062014c01b803b053a0a7c00181e704aa00bc0bc873506cd000e0298037076600bc01881f903f605cc010803b053a012c0bc85dd0476000c24080a70136095412c86750c6a131c06986fb17a2002204dc03100a600dc1d98003090200bc01d802103f2012c0bc8069053e0a741b380b900a600ec01b802f0766012c0bc823b0bba162c136814906c20bec205400380a600dc017803b006207e41d9804b02f201a414f82a303d6026c18e8002813700ec298802f00a600dc1d9803103f2012c2ee8179047607ec0b9829d04aa0fa432284c70df60022025c29d009a08ac11d86e30cfe137201bc02f006200ec132827f0482090c01b822b050e03f414140378062090c120823d041a09fc0fd81730076099414e84c7006e1204024925b0d0101261f8811300ea1b8201bc53108a2031427e837f02b500be01881f903f605cc010803b053e0a740298235054e0a240248037090200bc10680c501e500be01d8289006e12040298217053a0a7c010803103f607e411a82a7009205cc132804b0a4a0314017801b02b620f47b481c4805f00ec14e829f00a6012c0f38289006e)) (q (ReplayFast.packedGroup 6 0x5413f81eb004e11cc13d822508ea118c00c82c10002014c287851308920c544de83f10e760474259402f835e03ca013c0150f82005401082410496006413f82c10002014c5ed8bdd1ba604f47078f171dea0b7c71c87450f2600f47888eb90d7a0abc78c40218002009c0108053023604940394027802a09fc0f582c1000211cc231847505ae2a8c4b889bd00461d6c034936b15f5008e13f81eb08ea118c5518afd04ea2bea010c01b002a014c0108023004e00bc10e801d04fe00040ca80bd24aa122413f82c106da4a147a48184805f0004013873d0042160400c801b002a09fc160805302e607f40fd81f9047e083426381b1005e00cc29980370d0a3d2408983488067034c0d487391ba5009e01180210b02006400d801504fe07ac000847308da118c23a82d704f6239c56f8705017a109c1e483e30091008e0108019002a09fc0f582c10002014c113802308e6118c23a82d7137a009c01980db192e06a464c4033a09a301a013c0d101aa41345fe4023803200541078227004209fc160800100a61cf430985e3005e00cc0d48b650045008600c801504fe0b0400080530042089c10780270e7a30ec30985e3005e00ce182809701263292013c1eb08e6118c23a82d7137a2a8c1c381cd0e721d6c17240218032005413f81eb05820004029807b0066008423180ac804300541608019000209fc0f5801b0076008439e8389005203340ae820d017a052413785dd0416009c267873906860ba4096403b80420054000827f03d600cc11683150e7600a2010c015000209fc0f584730e7a0e24066802102b900ce00d8001089e113416b8a21097a0e441f382bd011e15442c58336805f34040668cb680472d8c2c085d31e92045c6d84019802a09fc0f582c10002091c122801908e60b5c0118069005e00ec910803280770054123800104fe07ac00c847305ae08f40b8801b033a00ec18a80b3062a02f437080888077008c0348015048e000413f81eb003211cc16b846308da161c2c0822d06ae0c6454a403383d611d4231831515460ed405e8327036100be0118069002a091c000827f03d6006423982d704e2067c0f5847508c62a8c4b887d70769008e00a8247000209fc0f5801908e608f4122817100360bcc01185490aa6168c2d681a10b5600bc09d821103a2143c311836d0065008e00a8245047a05ec000827f03d60064239817100360b040118047005e160401d404788e605c402981f5102604ec10282910b0e00ac058821c804705ec0b8806704220a04910813b021a0b6431181d08033005411e824502e2006c13f81eb0582000400c82270046019c0458147044a0a04026806905fa05ec09d81d10a16011c910810d0245011e0b880588047005400c8227047a091413f81eb058200040118069009a16042d185d50002005413f81eb048a08f400c8227004601a402682c1008e174a026c35709520bbc71a8e330c9638da023c1470191008e00c80bd002a000400c8021048a05c400d80230bba082c064803a80470054000801900420b042c08149004600be0a38026804704e40b881f51026072c2584021835e061c2c592848033014c00a823d043a161c122824702e2006c13f800100460064010802f00d2046c0504021847a0914123817100ce06840d88021007601a200cc053043a161c0b8800108361024301811b0362008403482fd02f603b4020801902721afa020c13b0eb900ce0b881ef05fa04ec39880a90d7e04245954031910201a2011c015048e000411e82450046006c0298015047a08742c3817100ce0222017c5870bba122417e82f302764b92011c1b1004201a4179883e8037011c00080150036091c0268245036208f4028827f03d60d240f88163089a01a40108473050e0c52010c73d04be00ca00dc04d00a207c400d8581002a09fc160800100a60ae42e9827b050e167c2248315035a077c786807280370004023801504fe07ac00d828708e600bc39e401b802a000413f81eb008e006c239873d0f82008200dc0150582014c000827f03d6006c023802309aa01041d8802f8e760086023804d005a000402980208047014402680150582014c000827f03d6006c0f88047005a112402083b10e7600861d58e0f017e3c4200dc051008e013461d8473050e0d1c26a81f108910056000805300360054010804700fa202a010c001002a006c0d2803100a600842aa802f0b5a16ac0cf805b00f201c4786802280e3014c00d8015004200bc0cf807100f306941748bae80e3000400a8031003606940108555005e067c02d85ab0b5a0aea02dc053091e12244388150805f014c405812509c1008600080150036069401880530146008490a880b09c200bc1c1811901c20074052402f80620ba416786d3166e1592010c001002a0eec000803100a6028c0b88565002a0b8400d81a50d2218242ee808f041600bc9188020805f13343699221004d0086000801505c2182401080310bba023c1058053014605c42b2848d0036069426980710502008c09982cb058a0f1c1b44021800200c42ee808f0416014c05181710aca123400d81a5099613440868070802b006c0d280010062014c0518015005e37c42ee808f0912008402d81710aca01e403f84cb0f5604446b181fb172a059203fc489034a1d042998b2305d20b1439a839e80f3) (ReplayFast.packedGroup 6 0x546bf846b025e2b1c5574025800e19c200dc3210029006606580690049002e0058950801f25340978aa6801740f4003c031004e02f4005801900a60054255800704860aa4574803d00662342003c0310032006c0ba80bd002a014c255800f000e0874118860b0582092431d80370386073402580890b4e01040244037806202f4013803d024a11cc021401b802a014c05e824d04b208c200cc031004e02f4003800b02da046c2104007800e002c05e804f043a006c0568424800f0adc0278037000e116c0058019017a15f402281dd00aa00542ce8047015212ac0574045817a001c092800b0dc63114038804480ab02f40058007023a1082027c0bd000e002c02984f5084100de15b81c7056e15f40038037017a013c02a81d706ca08c202ac037056e167402a404f8b3a013a01bc2b70afa001c01b85590abe029c0dd804f83ba015201bc2b70afa149c00580370a1e1bcc0538015084500de2be86030df1008e74181030dfa39fa003c031017a00dc0118007004e013c23a846308e6091c01e84b30582002c1a989bc800f009c027847308c611d4003800b015e04c4551404f806e008c0274037806e00c4013800b017a06ec0228071188a018c08d83a280e309e413b847501be037432a89a517fa33cc0ec84aa808b002c73a8473007a0e3a01bc031001602f457483f70067002c3564031838e009e1868030800f009c0038031801602f401b4027800e0c32011c00b10d200ca003c0070b3a0dc401184730016009c29883df015e18f426a9153049e015c0388041062e01ca013c371000e025c2ce800b0032011a003c371004611cc0188041001602f42938015216223dc2128027084601e402280070a0608c4125824506fd013e005818b001636c415782a11d6e3f4c744404380163ae2003c52700ea0104005816f042a0884029804f0846009c47b90b10a060114021862501da001c01581ed023e0e02011c00b06f6008c75c40ad84860052005c0bd001502ae33081cd001a091440982c505bd00de01b81ea815319241af40a78c920ee2052c6490949028e324848080d301a40be81ea812b025403440a18c9204a204ec2cd00d1026e32484a68133192420f4097868201a2048c0e700d1022e1e3806881130bac06940878c920c3a042c64916cd01fe3248fde80fb19247f1407b8c92356203cc34b00d101d641f806880e71cc40344071862601a2035c85b03d5019e453806880cb192496d405d8c924af202dc6490f0901660b1806880af0bcc03440558c921e3a028d05100d1013631a81ea808f1924323404583a201a2021c18100d1010609c806880770a4403440238c921ce200fc33d00d1005e1b7823a8023208c095400f87c604dc459400b803a005c01d803d054a002c000800f002203fc02a80cb00ae088439d86e2802f00ec01e81470002002c00b81f5021600340118005008203ac284850307c2134c8ab8043003e1594350838b03a608dc37181f904ae0ea2021c1f5007a160c159821d048208f492d4041802e00ec0a3803d021600040fa800d00460014021813f023a2ecc5da86030c16134c04c9157051a471418440238076002c39d40178076002c39d80010a4e0b6c37089e70c06182c1f1811301f20474340803b007a051c01181ff0082005c1c2824b076e07cc3988b3f166603645d0403d8a4e0204043801d03a900ee293800100760b4c1ef8429003a180c305803d0dbe011408f8113003a14c4023839109a6123431c8438808f00740b086e0808b00ec169801d007a1914293800107be10a4305801d0c061b7c1a4873b0e4d00f601d82d3007a110c26283df0872010e4408368807b149c000803b05a60f7c21480f70c1607ac01e817500860214022820f0742078402585d50b6e41ba022c03b05a6149c00083df085203dc01e81750086046c440806903be049c2988375008a18a403285a50d4220ba022c03d0a4e000401d82d307be10a407b81750086046c440806906ea180c30582db008a07842dc814e8087149c00083df08521b8c110820f24b2010c370805505b5010e1c8810b0c52092403a403d8a4e000401d82d307be10a407b86030c1614c40218881027200f408f811b01fe03e40899259003a06f4015873107222cac03a40438a4e000401d82d307be10a407b8069068a45c40f0801d105e12343698043008e0fc409a803b05a60f7c2938001085208840b440438872047c0214047863a03a201ec20f06062cf45a280cf173d00ee000860900ae047413f811b10fa0da402e40378c12006a019c05309b1009e27d85090845006e00d842480470da4002401f8b3e174a00dc0530475006629380bd0c06240200ac01504fe07ac000802708e600642c38581045a01bc1ab40198002005413f81eb004e11cc23684750042092c00d803300320c541cd85dd1532031c26a80c501e61124113850f06ae058c17240198066000400a827f03d6009c239846308ea0084120824b00320b0402980bd043a180c19889bd11ce00dc00f802312e100de02982810e760732019c033002a00841258163004e090400c801b04fe0b0401d872b00d20dd40ba81eb08e60a1411280370d021434283813f00d60e047a4812d05924bc201bc1750e0a00dc089876902b500ee3e08014806f01a40028375006e0fc41d74037823a03e45b68f9c8067))) (q (q (ReplayFast.packedGroup 5 0x1b6003820d05e20252030cef505da3a7a02fc6bb020200642729053037e1a741a8402980da2e82013c5e502d615b41aa8593004e055c8ff88970f1a0c143e3880f0f261e6c07283630b821e243b184db0d8a01848f9805f096d003626a800c801300a40044007800e020c004406f800e01bc0044081800e0294004407f8012001c051407d82da002203dc009000e028203cc00702a501de197800880eb08a4004407381360022038c009000e0262036c219001101ae219800880d3021c0044067810a0022032c8050011018e004800700fd0176003807d0011016e03d800880b30024003806480af0ddc0044055800e0174004404f8012001c02d404d800e4a22025c009000e47c2024c2070011011e87f8008808b194c004404384ee002201ec279001100ee32c8008806f17ec0044033800e259a018c65b001100be32e80088057195c00440278ca2002200fc4690011006e7d480088033071c00440158012001c2368475153209e400c8a3f12d2041c00a8c4f06f5006600a80070012114c23983470c8a20042878328802b002423a846d000e111c54c400f84161282004c00f002a0c7c00488bf0032006c35d81210e6a007c26b852b06f5007e00386bb02421cd44bc8967256e45ac235892f00ce0a6200dc007001212246bf92850a4a04047518053000205fc046846b08e2118426a89648033002445f80191afe14940808ea300a60c4200cc6bb03710026003800f0012145c4df800f06f6111a004c007003a003c2448d7f250a149408084e50aae1a9c85392d31d461c44020809d01e6393404f91970056023c04081f500a605fc0044015895e003c00c801b12fa24c400a82f506f5006e00d832d020e0c7c1a6401b800e288a00cc0191afe4a14292810109ca155c4e9806b1d46014c13e4019800e0c3400786bb063e04840e0873504e63d2c4124015800e25a44bf82331261003e0058007001e00546bf894f129611ac88b87f91fd21eb4003800f129611ac00a8d7f129e445c3fb900106f6255c00c8325003e41b4496401986e20104007886b061a016404580570a1e006419081c904d602dc41e803b125a4adc4aa4019800e0164373837100ae003c1bd89570082252c186894d08aa186400c8266802b001c4a5846b0a32006c00a894d0c3201341ed849d10ba43344ab400f804e010400780311afe4a142c5802e8063003c012812f155e0e54439400f804a283c401876708d6051c007801b06420efc26a832b056a112406080770236261c0f8400f804a283c3fb8027001e0dc4020830d06e6281c30c832504ce015c00cc26b00da0062013c0070ce2146488585cd009a) (ReplayFast.packedGroup 4 0xac01d833f00460004001821f0412050c00980391f0a057c37e8e3e80273c2c37e828e8007001c00280130bf20874008803b0046005c1218125000601d2009c0070bf20014008802b067e020400380050bf20044009803b00460834015833f000200dc00d812500e602ac03c401b8bf2004401d82c10045004e0a385f90056020419f400fa27a02041054005800e00142fc8037001e008c018833f0002004c0b2804306e20c741ec82231c1a0a3a009c02303ae18946f483f301b2050a007c005006e17e400381dd001e160c27a87490f4221a4104804d005a050c0198f850925003e00381b7000a001c2fc8037043a077400a8017067e0dc4121802100b644f41ec8032801304fc0a68062800b001c0028f250242016402a805d0afa17b42f4800e800b001c004805900aa01742be85ed0bd20014007c01d063a0ef404882c31e560a6c232801303ae1e82004c035055e0ac46ee84f51aed001e003857f00120774853801a80131aec003857f214e006c0eb807b11da21b4038801900e601bc0a48069001e2f741b68066800f001c02f8015069207c40d68019009e1aec4548041026a02ec6bf807300a60004030821d04b2002202fc1010d75001e0a486bb009e006402f800f000e076c03e858b1fa2274c039806f00d9003e0408001001d)) (q (ReplayFast.packedGroup 3 0x1aa001c31d0091000600c80070006005400282231bbe374c35886b50002003c18f8aae800b00140088001001a0022008c007002a3c64157813c801b0204092807c801304940a3800d00fd000e0018005000e004c00480111cf616248a580fb19de03646474009800e0014001801300a600248a58f25004600bc01e833f001e0e52004c007000a000c00980170b12012c07d80290036040c7418b9f00120ac46a5401b808a079200bc0130286008c09280d907e5004e0298221043e08240088f09028638f40098125012600e45f38be304e210c4123824f007e385c0138f22802704940b34003800a001c2fc80370022) (q (ReplayFast.packedGroup 2 0x1fe47f48002800b00147f280010032001c51a8051157a1ba401b8521141e1fe47f486ff0d4e4a141ca40078002001400f82ab06f62af2000c0010032105a002c521003e00146a087f91fd2000c290801f000a35043fd87f30ff23fa43fb900109be015c290837b12ae1ac4023400592aa01941bd8985063e) (ReplayFast.packedGroup 0 0x8025063e000c1bd80768007009418d8072800300040058005141e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30856 : (runProg 6 (evenMask 217) (s30856,get4 s30856 0) p30856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6699 := (m.poolC false [53, 63] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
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
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h76 h78 h80 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1077,(R (R Z5483 u22 22) u112 112),Z1077,Z1077⟩,⟨Z1969,Z6739,Z1969,Z1969⟩,⟨Z2764,Z7535,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z176 76),(R Z4250 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1234 87),(R Z5747 u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R (R Z2099 u72 72) u112 112),Z6869,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2882,(R Z7686 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4708 u112 112),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1503,Z5849,Z1503,Z1503⟩,⟨(R u109 Z2317 109),Z7089,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7816 u64 64),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5307 u79 79) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1782,Z6414,Z1782,Z1782⟩,⟨(R u113 Z2551 113),(R Z7401 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,Z5654,Z1134,Z1134⟩,⟨Z1990,Z6784,Z1990,Z1990⟩,⟨(R Z2810 u23 23),(R Z7587 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4476 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1312 26),(R Z5768 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2203,Z6892,Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R Z7726 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5214 u22 22) u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u78 Z1553 78),Z5984,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7158,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3250,(R Z7848 u64 64),Z3250,Z3250⟩⟩,⟨⟨(R u87 Z981 87),Z5372,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1853,(R Z6492 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z7433 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1177 87),(R Z5688 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2029,(R Z6805 u64 64),Z2029,Z2029⟩,⟨(R u87 Z2831 87),Z7637,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z300,(R Z4568 u96 96),Z300,Z300⟩,⟨Z1386,Z5792,Z1386,Z1386⟩,⟨(R u107 Z2230 107),Z6973,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7765 u28 28) u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5263 u79 79) u112 112),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u87 Z1613 87),Z6118,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2491 49),(R Z7217 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3320⟩,⟨⟨Z1019,(R Z5400 u124 124),Z1019,Z1019⟩,⟨Z1878,Z6586,Z1878,Z1878⟩,⟨Z2652,Z7457,Z2652,Z2652⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1193 87),(R Z5722 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2058 8),(R Z6839 u28 28),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2864 u64 64),Z7662,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4632 u112 112),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1410,Z5819,Z1410,Z1410⟩,⟨(R u43 Z2250 43),(R Z7015 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7788,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5282 u79 79) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,Z6316,Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z7255 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3393⟩,⟨⟨Z1035,(R (R Z5459 u22 22) u112 112),Z1035,Z1035⟩,⟨(R u109 Z1924 109),Z6694,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),Z7490,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3769,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1122,(R Z5488 u22 22),Z1122,Z1122⟩,⟨Z1975,Z6749,Z1975,Z1975⟩,⟨Z2776,(R Z7545 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u76 Z187 76),Z4284,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u26 Z1255 26),(R Z5754 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6873 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2886,(R Z7691 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5196 u79 79),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1510,(R Z5856 u112 112),Z1510,Z1510⟩,⟨(R u109 Z2322 109),Z7109,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R Z7829 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z934 u90 90),(R Z5316 u22 22),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1815 107),Z6426,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z7406,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,(R Z5660 u124 124),Z1138,Z1138⟩,⟨Z1994,Z6790,Z1994,Z1994⟩,⟨Z2815,Z7601,Z2815,Z2815⟩⟩,⟨⟨Z244,(R Z4496 u112 112),Z244,Z244⟩,⟨(R u26 Z1316 26),(R Z5773 u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2212 43),(R Z6900 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 Z2947 62),(R Z7737 u28 28),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R Z5221 u22 22) u79 79),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1575,Z6006,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7169 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3260⟩,⟨⟨Z992,(R (R Z5379 u96 96) u124 124),Z992,Z992⟩,⟨Z1862,(R Z6530 u64 64),Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z7438,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1181 87),(R (R Z5699 u112 112) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2043,(R Z6817 u64 64),Z2043,Z2043⟩,⟨Z2840,(R Z7644 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z345 87),(R Z4576 u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1390,(R Z5799 u124 124),Z1390,Z1390⟩,⟨(R u107 Z2236 107),(R Z6982 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R Z7775 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5268 u79 79) u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1646 u16 16) u28 28),Z6198,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2506 113),Z7236,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3326⟩,⟨⟨Z1023,(R Z5408 u112 112),Z1023,Z1023⟩,⟨Z1882,(R Z6597 u64 64),Z1882,Z1882⟩,⟨Z2666,(R Z7467 u64 64),Z2666,Z2666⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4212 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1197 87),(R Z5727 u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2063,Z6848,Z2063,Z2063⟩,⟨Z2868,Z7667,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z414 1),(R Z4656 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R Z5825 u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u45 Z2299 45),Z7024,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7793 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5287 u79 79) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,Z6332,Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z7261,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3417⟩,⟨⟨Z1040,(R (R Z5465 u22 22) u96 96),Z1040,Z1040⟩,⟨Z1939,(R Z6700 u64 64),Z1939,Z1939⟩,⟨(R u113 Z2712 113),(R Z7502 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1126,(R (R Z5494 u22 22) u112 112),Z1126,Z1126⟩,⟨Z1981,Z6758,Z1981,Z1981⟩,⟨Z2783,Z7557,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4330 u22 22) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1292,(R (R Z5758 u96 96) u124 124),Z1292,Z1292⟩,⟨Z2155,(R Z6880 u64 64),Z2155,Z2155⟩,⟨Z2891,Z7697,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z558 107),(R Z5202 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1516,(R Z5865 u112 112),Z1516,Z1516⟩,⟨(R u109 Z2326 109),(R Z7131 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3234 u64 64),(R Z7836 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5324 u22 22) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),Z6442,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,Z7418,Z2574,Z2574⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,(R (R Z5667 u96 96) u112 112),Z1142,Z1142⟩,⟨Z2017,Z6794,Z2017,Z2017⟩,⟨(R u87 Z2820 87),(R Z7617 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z281 78),Z4532,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u26 Z1326 26),(R Z5778 u96 96),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2222 43),Z6940,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (R Z7747 u28 28) u64 64),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z5253 u79 79) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1582,(R Z6026 u64 64),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7192 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨Z999,(R Z5387 u124 124),Z999,Z999⟩,⟨Z1867,(R Z6562 u28 28),Z1867,Z1867⟩,⟨Z2628,(R Z7447 u28 28),Z2628,Z2628⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1185 87),(R Z5709 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,Z6824,Z2048,Z2048⟩,⟨Z2846,(R (R Z7651 u28 28) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z357 8),Z4589,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1394,Z5806,Z1394,Z1394⟩,⟨(R u107 Z2240 107),(R Z6995 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),Z7779,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6232 u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),Z7240,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩,⟨⟨Z1027,Z5414,Z1027,Z1027⟩,⟨Z1886,(R Z6628 u64 64),Z1886,Z1886⟩,⟨(R Z2675 u124 124),Z7477,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4224 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,(R Z5735 u124 124),Z1201,Z1201⟩,⟨(R u8 Z2067 8),Z6852,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2872,Z7675,Z2872,Z2872⟩⟩,⟨⟨Z455,(R Z4682 u124 124),Z455,Z455⟩,⟨Z1471,(R Z5836 u124 124),Z1471,Z1471⟩,⟨(R u45 Z2309 45),(R Z7033 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),Z7804,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5293 u79 79) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1773,Z6356,Z1773,Z1773⟩,⟨(R u49 Z2527 49),Z7281,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (R Z5469 u22 22) u96 96),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1955,Z6713,Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z7517,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,(R (R Z5502 u22 22) u112 112),Z1130,Z1130⟩,⟨Z1985,Z6780,Z1985,Z1985⟩,⟨Z2787,(R Z7566 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4352 u22 22) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1302 u90 90),(R (R Z5763 u96 96) u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2178,Z6887,Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R Z7704 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5210 u22 22) u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1520 26),Z5972,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2331 45),(R Z7144 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3239,(R Z7842 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u87 Z968 87),(R Z5360 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1840,Z6460,Z1840,Z1840⟩,⟨(R u49 Z2590 49),Z7425,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,Z5674,Z1146,Z1146⟩,⟨Z2023,Z6798,Z2023,Z2023⟩,⟨Z2827,(R Z7622 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z291 78),(R Z4542 u124 124),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1371,(R (R Z5783 u96 96) u124 124),Z1371,Z1371⟩,⟨(R u107 Z2226 107),(R Z6958 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7758 u28 28) u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5258 u79 79) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1591,Z6058,Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),Z7200,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z1008,Z5393,Z1008,Z1008⟩,⟨Z1874,Z6578,Z1874,Z1874⟩,⟨Z2648,(R (R Z7452 u28 28) u64 64),Z2648,Z2648⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1189 87),(R Z5713 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u8 Z2053 8),Z6833,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2853,Z7656,Z2853,Z2853⟩⟩,⟨⟨(R u8 Z365 8),(R Z4612 u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1401,(R Z5811 u124 124),Z1401,Z1401⟩,⟨(R u43 Z2244 43),Z7005,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3045 107),Z7784,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z716 78),(R Z5277 u79 79),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6304,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z7248 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3380⟩,⟨⟨Z1031,(R Z5450 u22 22),Z1031,Z1031⟩,⟨Z1890,Z6666,Z1890,Z1890⟩,⟨(R Z2679 u124 124),Z7481,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4236 u79 79) u112 112),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u8 Z1221 8),Z5742,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2078,Z6858,Z2078,Z2078⟩,⟨Z2877,Z7679,Z2877,Z2877⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4696 u112 112),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1493,(R Z5843 u112 112),Z1493,Z1493⟩,⟨(R u109 Z2313 109),Z7073,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3151 109),Z7809,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z5300 u79 79) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1778,Z6384,Z1778,Z1778⟩,⟨(R u49 Z2531 49),(R Z7291 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨(R u87 Z1070 87),(R Z5475 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1964,Z6725,Z1964,Z1964⟩,⟨Z2734,(R (R Z7530 u28 28) u64 64),Z2734,Z2734⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1082 87),(R Z5484 u22 22),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1970,Z6740,Z1970,Z1970⟩,⟨Z2770,Z7536,Z2770,Z2770⟩⟩,⟨⟨Z177,(R Z4252 u79 79),Z177,Z177⟩,⟨Z1240,Z5749,Z1240,Z1240⟩,⟨(R (R Z2100 u72 72) u112 112),Z6870,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2883,(R Z7687 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z500 76),(R Z4712 u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1506,(R Z5851 u124 124),Z1506,Z1506⟩,⟨(R u109 Z2319 109),Z7101,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7817 u64 64),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z5309 u79 79),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1784,Z6416,Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z7402,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,Z5655,Z1135,Z1135⟩,⟨Z1991,Z6785,Z1991,Z1991⟩,⟨(R Z2811 u23 23),(R Z7595 u28 28),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),Z4480,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1313 26),(R (R Z5769 u96 96) u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2204,Z6893,Z2204,Z2204⟩,⟨(R u113 Z2937 113),(R Z7729 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z5216 u22 22) u79 79),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5992 u28 28),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2360 109),Z7159,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3252,(R Z7850 u64 64),Z3252,Z3252⟩⟩,⟨⟨Z986,(R Z5376 u96 96),Z986,Z986⟩,⟨Z1856,(R Z6494 u28 28),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z7434 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1178 87),(R Z5690 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2032,Z6809,Z2032,Z2032⟩,⟨(R u87 Z2832 87),Z7641,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4570 u96 96) u112 112),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1387,(R Z5793 u124 124),Z1387,Z1387⟩,⟨(R u107 Z2232 107),Z6976,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,(R (R Z7767 u28 28) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z5264 u79 79),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u87 Z1616 87),Z6136,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2495 49),(R Z7226 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3321⟩,⟨⟨Z1020,Z5402,Z1020,Z1020⟩,⟨Z1879,Z6588,Z1879,Z1879⟩,⟨Z2660,Z7459,Z2660,Z2660⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4206 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1194 87),Z5724,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2059 8),(R Z6842 u28 28),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2865 u64 64),Z7663,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4640 u124 124),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1411,(R Z5820 u124 124),Z1411,Z1411⟩,⟨(R u107 Z2270 107),(R Z7021 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7790 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z5284 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,Z6326,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3394⟩,⟨⟨Z1036,(R (R Z5461 u22 22) u124 124),Z1036,Z1036⟩,⟨(R u109 Z1925 109),(R Z6697 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2692 49),Z7492,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1123,(R (R Z5489 u22 22) u112 112),Z1123,Z1123⟩,⟨Z1976,Z6750,Z1976,Z1976⟩,⟨Z2779,(R Z7551 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z190 u72 72),(R Z4296 u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1258 26),(R Z5755 u96 96),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6874,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2888,(R Z7693 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5197 u79 79),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1513,(R Z5857 u124 124),Z1513,Z1513⟩,⟨(R u109 Z2323 109),Z7112,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3226,(R Z7832 u64 64),Z3226,Z3226⟩⟩,⟨⟨Z936,(R (R Z5317 u22 22) u96 96),Z936,Z936⟩,⟨(R u107 Z1818 107),Z6430,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z7408,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,Z5662,Z1139,Z1139⟩,⟨Z1995,Z6791,Z1995,Z1995⟩,⟨Z2816,Z7602,Z2816,Z2816⟩⟩,⟨⟨Z247,(R Z4504 u124 124),Z247,Z247⟩,⟨(R u26 Z1317 26),(R (R Z5774 u96 96) u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2213 43),(R Z6907 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2949,(R Z7739 u28 28),Z2949,Z2949⟩⟩,⟨⟨(R u76 Z611 76),(R Z5247 u79 79),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1576,Z6008,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7172 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3261⟩,⟨⟨Z993,(R Z5381 u96 96),Z993,Z993⟩,⟨Z1863,(R Z6532 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z7442,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1182 87),(R Z5701 u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2044,(R Z6819 u28 28),Z2044,Z2044⟩,⟨Z2841,(R Z7646 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z4578 u96 96) u124 124),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1391,Z5801,Z1391,Z1391⟩,⟨(R u107 Z2237 107),Z6986,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3011 43),Z7776,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5269 u79 79) u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1647 u28 28) u64 64),Z6206,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7237 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3328⟩,⟨⟨Z1024,(R (R Z5409 u112 112) u124 124),Z1024,Z1024⟩,⟨Z1883,(R Z6598 u64 64),Z1883,Z1883⟩,⟨Z2667,(R Z7473 u64 64),Z2667,Z2667⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4214 u79 79) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1198 87),(R Z5729 u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u8 Z2064 8),Z6849,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2869,(R Z7672 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z417 1),(R Z4664 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1466,Z5827,Z1466,Z1466⟩,⟨(R u45 Z2300 45),Z7025,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7795 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5288 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R Z6346 u64 64),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z7263,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3445⟩,⟨⟨Z1041,(R (R Z5466 u22 22) u96 96),Z1041,Z1041⟩,⟨Z1943,(R Z6708 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7503,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,(R (R Z5496 u22 22) u124 124),Z1127,Z1127⟩,⟨Z1982,Z6762,Z1982,Z1982⟩,⟨(R Z2784 u126 126),Z7558,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4332 u22 22) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1293,(R Z5760 u96 96),Z1293,Z1293⟩,⟨Z2175,(R Z6882 u64 64),Z2175,Z2175⟩,⟨Z2892,Z7699,Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5203 u79 79) u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1517,(R (R Z5867 u112 112) u124 124),Z1517,Z1517⟩,⟨(R u109 Z2327 109),Z7139,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3235 u64 64),Z7837,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z960,(R Z5326 u22 22),Z960,Z960⟩,⟨(R u107 Z1830 107),(R Z6446 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),(R Z7422 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,(R Z5668 u96 96),Z1143,Z1143⟩,⟨Z2018,Z6795,Z2018,Z2018⟩,⟨Z2821,Z7618,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z282 78),(R Z4534 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u26 Z1327 26),(R (R Z5779 u96 96) u112 112),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2223 43),(R Z6945 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u26 Z2962 26),(R Z7752 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z639 u14 14),(R Z5254 u79 79),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1584,(R Z6028 u64 64),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7193,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨Z1001,Z5390,Z1001,Z1001⟩,⟨Z1869,(R (R Z6566 u28 28) u64 64),Z1869,Z1869⟩,⟨Z2645,(R Z7448 u28 28),Z2645,Z2645⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1186 87),(R Z5710 u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,Z6827,Z2049,Z2049⟩,⟨Z2847,Z7652,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z359 8),(R Z4604 u112 112),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1395,(R Z5807 u112 112),Z1395,Z1395⟩,⟨(R u107 Z2241 107),(R Z6999 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),(R Z7781 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5273 u79 79) u96 96),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6296,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z7242,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3372⟩,⟨⟨Z1028,(R (R Z5444 u22 22) u96 96),Z1028,Z1028⟩,⟨Z1887,Z6630,Z1887,Z1887⟩,⟨(R Z2676 u124 124),(R Z7478 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4228 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1218 8),Z5737,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2068 8),Z6853,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2873,Z7676,Z2873,Z2873⟩⟩,⟨⟨Z459,(R Z4684 u124 124),Z459,Z459⟩,⟨Z1477,(R Z5838 u112 112),Z1477,Z1477⟩,⟨(R u45 Z2310 45),(R Z7035 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3145 109),Z7805,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5294 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z6366,Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R Z7282 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5470 u22 22) u96 96) u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1956,Z6719,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z7521 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,(R Z5505 u22 22),Z1131,Z1131⟩,⟨Z1986,Z6781,Z1986,Z1986⟩,⟨Z2795,Z7569,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4358 u22 22) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1304 u90 90),(R Z5764 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2195,Z6888,Z2195,Z2195⟩,⟨(R u113 Z2924 113),(R Z7711 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5211 u22 22) u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u62 Z1523 62),Z5976,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7146,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3241,Z7843,Z3241,Z3241⟩⟩,⟨⟨(R u87 Z969 87),(R Z5363 u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1849,Z6474,Z1849,Z1849⟩,⟨(R u49 Z2591 49),Z7428,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1147,(R Z5675 u112 112),Z1147,Z1147⟩,⟨Z2025,Z6800,Z2025,Z2025⟩,⟨(R u87 Z2828 87),(R Z7626 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z292,(R Z4544 u124 124),Z292,Z292⟩,⟨Z1377,(R Z5785 u96 96),Z1377,Z1377⟩,⟨(R u107 Z2227 107),Z6965,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7761 u28 28),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z5259 u79 79),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1594 u23 23),Z6094,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7201 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨Z1016,(R Z5394 u124 124),Z1016,Z1016⟩,⟨Z1875,Z6580,Z1875,Z1875⟩,⟨Z2649,Z7453,Z2649,Z2649⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1190 87),(R (R Z5714 u96 96) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z6834,Z2054,Z2054⟩,⟨Z2856,Z7657,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z366 8),Z4618,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1407,Z5813,Z1407,Z1407⟩,⟨(R u43 Z2245 43),Z7006,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3047 u124 124),Z7785,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u78 Z722 78),(R Z5278 u79 79),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6310 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7250 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3384⟩,⟨⟨Z1032,(R (R Z5451 u22 22) u124 124),Z1032,Z1032⟩,⟨(R u45 Z1892 45),(R Z6670 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2680 u124 124),(R Z7482 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4240 u79 79),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5743 u112 112),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2081,(R Z6862 u64 64),Z2081,Z2081⟩,⟨Z2878,(R Z7681 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4698 u112 112) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1494,(R (R Z5844 u112 112) u124 124),Z1494,Z1494⟩,⟨(R u109 Z2314 109),Z7076,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3153 u126 126),(R Z7811 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z921,(R (R Z5303 u79 79) u112 112),Z921,Z921⟩,⟨Z1779,Z6402,Z1779,Z1779⟩,⟨(R u49 Z2532 49),(R Z7292 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨(R u87 Z1071 87),(R (R Z5476 u22 22) u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1965,Z6729,Z1965,Z1965⟩,⟨(R u62 Z2748 62),Z7532,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1083 87),(R (R Z5485 u22 22) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1972,Z6742,Z1972,Z1972⟩,⟨Z2772,(R Z7538 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z181 76),(R Z4276 u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z5751 u124 124),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R (R Z2101 u72 72) u112 112),Z6871,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2884,(R Z7688 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z503 78),(R Z4728 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1507,(R Z5853 u112 112),Z1507,Z1507⟩,⟨(R u109 Z2320 109),(R Z7106 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7821,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z932,(R (R Z5311 u79 79) u124 124),Z932,Z932⟩,⟨(R u43 Z1789 43),Z6418,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z7403,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3820,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1136,(R Z5658 u112 112),Z1136,Z1136⟩,⟨Z1992,Z6787,Z1992,Z1992⟩,⟨(R Z2812 u23 23),(R (R Z7596 u28 28) u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),Z4492,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1314 26),(R Z5770 u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2206,Z6895,Z2206,Z2206⟩,⟨Z2942,(R Z7732 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z5217 u22 22) u79 79) u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1572,Z5994,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7160,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3255,(R Z7851 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z989,(R (R Z5377 u96 96) u112 112),Z989,Z989⟩,⟨Z1858,Z6506,Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z7435,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1179 87),(R Z5693 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2038,Z6812,Z2038,Z2038⟩,⟨(R u87 Z2833 87),(R Z7642 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z326 u23 23),(R (R Z4572 u96 96) u112 112),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1388,(R Z5797 u112 112),Z1388,Z1388⟩,⟨(R u107 Z2233 107),Z6980,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3002 43),(R (R Z7768 u28 28) u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5265 u79 79) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1621 u79 79) u96 96),(R Z6166 u64 64),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u49 Z2500 49),Z7227,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3322⟩,⟨⟨Z1021,(R Z5403 u112 112),Z1021,Z1021⟩,⟨Z1880,Z6590,Z1880,Z1880⟩,⟨Z2661,(R Z7460 u64 64),Z2661,Z2661⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4208 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1195 87),Z5725,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2060,(R Z6843 u28 28),Z2060,Z2060⟩,⟨(R Z2866 u64 64),Z7664,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4648,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1412,Z5822,Z1412,Z1412⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7022,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7791,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z750,(R Z5285 u79 79),Z750,Z750⟩,⟨Z1756,Z6328,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z7257,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3395⟩,⟨⟨Z1037,(R Z5463 u22 22),Z1037,Z1037⟩,⟨(R u109 Z1930 109),(R Z6698 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),Z7496,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1124,(R (R Z5491 u22 22) u124 124),Z1124,Z1124⟩,⟨Z1979,Z6753,Z1979,Z1979⟩,⟨(R Z2781 u126 126),Z7552,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z194,Z4300,Z194,Z194⟩,⟨(R u26 Z1261 26),(R (R Z5756 u96 96) u112 112),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6875,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2889,(R Z7695 u28 28),Z2889,Z2889⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z5198 u79 79) u96 96),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1514,(R Z5861 u124 124),Z1514,Z1514⟩,⟨(R u109 Z2324 109),(R Z7117 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3229,Z7833,Z3229,Z3229⟩⟩,⟨⟨(R Z957 u23 23),(R Z5319 u22 22),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1819 107),Z6434,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R Z7410 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨Z1140,(R Z5665 u96 96),Z1140,Z1140⟩,⟨Z1996,(R Z6792 u64 64),Z1996,Z1996⟩,⟨(R u87 Z2817 87),(R Z7604 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z251 8),Z4520,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u26 Z1324 26),(R Z5775 u96 96),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2214 43),Z6911,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2956 26),(R (R Z7740 u28 28) u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z5248 u79 79) u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1578,Z6010,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7190,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3262⟩,⟨⟨Z995,Z5382,Z995,Z995⟩,⟨Z1864,(R Z6536 u28 28),Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R Z7443 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1183 87),(R Z5702 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2046,Z6820,Z2046,Z2046⟩,⟨Z2843,(R Z7647 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4580 u96 96) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1392,(R Z5802 u112 112),Z1392,Z1392⟩,⟨(R u107 Z2238 107),(R Z6991 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3015 43),Z7777,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5270 u79 79) u96 96),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6218,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7238 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3337⟩,⟨⟨Z1025,(R Z5411 u112 112),Z1025,Z1025⟩,⟨Z1884,(R Z6599 u64 64),Z1884,Z1884⟩,⟨Z2670,Z7474,Z2670,Z2670⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4216 u79 79) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1199 87),Z5731,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u8 Z2065 8),Z6850,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2870,Z7673,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),(R Z4676 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,(R Z5828 u112 112),Z1467,Z1467⟩,⟨(R u45 Z2301 45),(R Z7026 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3117 45),(R Z7796 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5289 u79 79) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,(R Z6348 u64 64),Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R Z7264 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩,⟨⟨Z1042,(R (R Z5467 u22 22) u96 96),Z1042,Z1042⟩,⟨Z1949,(R Z6710 u64 64),Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z7507,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R (R Z5499 u22 22) u112 112),Z1128,Z1128⟩,⟨Z1983,(R Z6763 u64 64),Z1983,Z1983⟩,⟨(R Z2785 u126 126),(R Z7560 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4337 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1299,(R Z5761 u96 96),Z1299,Z1299⟩,⟨Z2176,(R Z6883 u64 64),Z2176,Z2176⟩,⟨Z2893,Z7701,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5204 u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1518,(R Z5870 u124 124),Z1518,Z1518⟩,⟨(R u109 Z2328 109),Z7141,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3236 u64 64),(R Z7839 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),(R Z5353 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1833,(R Z6456 u28 28),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7423,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1144,(R (R Z5669 u96 96) u124 124),Z1144,Z1144⟩,⟨Z2020,(R Z6796 u28 28),Z2020,Z2020⟩,⟨(R u87 Z2822 87),Z7619,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z283,(R Z4536 u112 112),Z283,Z283⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R (R Z5780 u96 96) u112 112) u124 124),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2224 43),Z6950,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7753 u28 28) u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5255 u79 79) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1585,Z6034,Z1585,Z1585⟩,⟨(R Z2456 u64 64),Z7194,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨Z1002,Z5391,Z1002,Z1002⟩,⟨Z1870,(R (R Z6568 u28 28) u64 64),Z1870,Z1870⟩,⟨Z2646,(R Z7449 u28 28),Z2646,Z2646⟩,Z3596⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨(R u87 Z1187 87),(R Z5711 u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,(R Z6828 u64 64),Z2050,Z2050⟩,⟨Z2850,Z7654,Z2850,Z2850⟩⟩,⟨⟨(R u8 Z360 8),Z4608,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1397,(R (R Z5808 u112 112) u124 124),Z1397,Z1397⟩,⟨Z2242,(R (R Z7000 u28 28) u64 64),Z2242,Z2242⟩,⟨(R u107 Z3042 107),Z7782,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z714 78),(R (R (R Z5274 u79 79) u96 96) u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),Z7246,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩,⟨⟨Z1029,(R Z5447 u22 22),Z1029,Z1029⟩,⟨Z1888,Z6646,Z1888,Z1888⟩,⟨Z2677,Z7479,Z2677,Z2677⟩,Z3654⟩⟩,⟨⟨⟨Z139,(R Z4232 u79 79),Z139,Z139⟩,⟨Z1219,(R Z5738 u112 112),Z1219,Z1219⟩,⟨(R u8 Z2069 8),(R Z6855 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2874,(R Z7677 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u26 Z469 26),Z4690,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1489,Z5839,Z1489,Z1489⟩,⟨(R u45 Z2311 45),(R Z7036 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3147 109),(R Z7807 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5298 u79 79) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z6368,Z1775,Z1775⟩,⟨(R u49 Z2529 49),(R Z7286 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩,⟨⟨(R Z1067 u22 22),(R (R Z5472 u22 22) u96 96),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1959,Z6722,Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R Z7522 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,(R (R Z5507 u22 22) u124 124),Z1132,Z1132⟩,⟨Z1988,Z6782,Z1988,Z1988⟩,⟨Z2808,(R Z7577 u64 64),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4360 u22 22) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1305 u90 90),(R (R Z5765 u96 96) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2201,Z6889,Z2201,Z2201⟩,⟨(R u113 Z2928 113),Z7721,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R Z5212 u22 22) u79 79) u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5978,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 Z2334 45),(R Z7151 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3242,(R Z7845 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u87 Z979 87),(R Z5368 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1850,Z6476,Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z7429,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1175 87),(R Z5677 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2026,Z6801,Z2026,Z2026⟩,⟨(R u87 Z2829 87),(R Z7629 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4556 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1383 u28 28),(R (R Z5787 u96 96) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2228 107),(R Z6970 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7762 u28 28) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z5260 u79 79),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1609 87),(R Z6098 u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7210,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3318⟩,⟨⟨Z1017,(R Z5398 u112 112),Z1017,Z1017⟩,⟨Z1876,Z6582,Z1876,Z1876⟩,⟨Z2650,Z7455,Z2650,Z2650⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1191 87),(R Z5716 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2056 8),Z6837,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2859,Z7658,Z2859,Z2859⟩⟩,⟨⟨(R u8 Z369 8),Z4620,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1408,(R Z5815 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2247 43),(R Z7008 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3073 u64 64),(R Z7786 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5280 u79 79) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R Z6312 u28 28),Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R Z7251 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3388⟩,⟨⟨Z1033,(R Z5453 u22 22),Z1033,Z1033⟩,⟨(R u45 Z1899 45),(R Z6672 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2681,(R Z7485 u64 64),Z2681,Z2681⟩,Z3680⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4242 u79 79) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1228 87),(R (R Z5744 u112 112) u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2087,Z6863,Z2087,Z2087⟩,⟨Z2879,Z7682,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4700 u112 112) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1497,(R Z5846 u112 112),Z1497,Z1497⟩,⟨(R u109 Z2315 109),(R Z7081 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3176 62),Z7812,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z922,(R (R (R Z5304 u79 79) u112 112) u124 124),Z922,Z922⟩,⟨Z1780,Z6406,Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z7398,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩,⟨⟨(R u87 Z1072 87),(R Z5480 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1966,(R Z6730 u64 64),Z1966,Z1966⟩,⟨(R Z2757 u22 22),Z7533,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3767,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1093,(R Z5487 u22 22),Z1093,Z1093⟩,⟨Z1973,(R Z6747 u64 64),Z1973,Z1973⟩,⟨Z2773,Z7541,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z182 76),Z4280,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1254,(R Z5753 u96 96),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6872,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,(R Z7690 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z5193 u22 22) u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1509,(R (R Z5854 u112 112) u124 124),Z1509,Z1509⟩,⟨(R u109 Z2321 109),(R Z7108 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7822 u64 64),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5315 u22 22),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1792 43),Z6422,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),Z7405,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z5659,Z1137,Z1137⟩,⟨Z1993,Z6788,Z1993,Z1993⟩,⟨(R Z2813 u23 23),Z7599,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4494 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1315 26),(R (R Z5771 u96 96) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2210 43),Z6898,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z7735 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R (R Z5219 u22 22) u79 79) u124 124),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1573,Z5996,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7162 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3258,(R Z7852 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z990,(R Z5378 u96 96),Z990,Z990⟩,⟨Z1859,Z6518,Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z7436,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1180 87),(R Z5698 u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2041,Z6813,Z2041,Z2041⟩,⟨Z2834,(R Z7643 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z342 87),(R Z4574 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1389,Z5798,Z1389,Z1389⟩,⟨(R u107 Z2234 107),(R Z6981 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3005 43),Z7772,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z703 78),(R Z5267 u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1627,Z6182,Z1627,Z1627⟩,⟨(R u49 Z2505 49),Z7232,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩,⟨⟨Z1022,Z5404,Z1022,Z1022⟩,⟨Z1881,Z6594,Z1881,Z1881⟩,⟨Z2664,Z7463,Z2664,Z2664⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4210 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1196 87),Z5726,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u8 Z2062 8),(R (R Z6847 u28 28) u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2867,(R Z7666 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z406,(R Z4654 u112 112),Z406,Z406⟩,⟨(R u76 Z1447 76),(R Z5823 u112 112),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7023,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3105,Z7792,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5286 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,Z6330,Z1768,Z1768⟩,⟨Z2522,Z7259,Z2522,Z2522⟩,Z3399⟩,⟨⟨Z1038,(R (R Z5464 u22 22) u96 96),Z1038,Z1038⟩,⟨(R u109 Z1931 109),(R Z6699 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R Z7500 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1125,(R Z5493 u22 22),Z1125,Z1125⟩,⟨Z1980,Z6755,Z1980,Z1980⟩,⟨(R Z2782 u126 126),(R Z7556 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4324 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1280,(R Z5757 u96 96),Z1280,Z1280⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2890,(R (R Z7696 u28 28) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z554 107),(R Z5200 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1515,(R (R Z5863 u112 112) u124 124),Z1515,Z1515⟩,⟨(R u109 Z2325 109),(R Z7127 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),Z7834,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z5322 u22 22) u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1827 107),Z6438,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z7417,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R Z5666 u96 96),Z1141,Z1141⟩,⟨Z2006,Z6793,Z2006,Z2006⟩,⟨Z2819,(R Z7611 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4530,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u26 Z1325 26),(R (R Z5776 u96 96) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2221 43),(R Z6916 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 Z2958 62),(R Z7746 u28 28),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z618,(R Z5252 u79 79),Z618,Z618⟩,⟨Z1579,Z6012,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7191,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3263⟩,⟨⟨Z996,(R Z5385 u112 112),Z996,Z996⟩,⟨Z1866,(R Z6552 u28 28),Z1866,Z1866⟩,⟨Z2626,(R Z7444 u28 28),Z2626,Z2626⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1184 87),(R Z5708 u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2047,Z6823,Z2047,Z2047⟩,⟨Z2844,(R Z7650 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z356 8),(R Z4588 u96 96),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1393,(R Z5804 u124 124),Z1393,Z1393⟩,⟨(R u107 Z2239 107),(R Z6992 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),Z7778,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z5271 u79 79) u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6230 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z7239,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩,⟨⟨Z1026,(R Z5412 u124 124),Z1026,Z1026⟩,⟨Z1885,(R Z6600 u64 64),Z1885,Z1885⟩,⟨Z2673,Z7476,Z2673,Z2673⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4220 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1200 87),(R Z5733 u112 112),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2066,Z6851,Z2066,Z2066⟩,⟨Z2871,Z7674,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z4680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R Z5831 u112 112),Z1468,Z1468⟩,⟨(R u45 Z2307 45),(R Z7030 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3121 45),Z7803,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5291 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z6350,Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z7271 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z5468 u22 22) u96 96) u112 112),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1950,(R Z6712 u64 64),Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R Z7511 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R (R (R Z5500 u22 22) u112 112) u124 124),Z1129,Z1129⟩,⟨Z1984,Z6779,Z1984,Z1984⟩,⟨(R Z2786 u126 126),(R Z7563 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4338 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1301 u90 90),(R Z5762 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2177,Z6886,Z2177,Z2177⟩,⟨(R u49 Z2902 49),Z7703,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5207 u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1519,Z5970,Z1519,Z1519⟩,⟨(R u45 Z2330 45),Z7142,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3238,(R Z7841 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u87 Z967 87),(R Z5358 u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1837,Z6458,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z7424 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,(R Z5671 u96 96),Z1145,Z1145⟩,⟨Z2021,Z6797,Z2021,Z2021⟩,⟨(R u87 Z2823 87),Z7620,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z290 78),Z4540,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1360,(R (R Z5782 u96 96) u112 112),Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z6953,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7757 u28 28),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5257 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1588,Z6050,Z1588,Z1588⟩,⟨(R Z2457 u16 16),Z7196,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨Z1005,(R Z5392 u112 112),Z1005,Z1005⟩,⟨Z1873,Z6574,Z1873,Z1873⟩,⟨Z2647,(R Z7451 u28 28),Z2647,Z2647⟩,Z3610⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R u87 Z1188 87),(R (R Z5712 u96 96) u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,Z6830,Z2051,Z2051⟩,⟨Z2852,Z7655,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z363 8),(R Z4610 u124 124),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1399,(R Z5810 u112 112),Z1399,Z1399⟩,⟨(R u43 Z2243 43),Z7003,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3044 107),Z7783,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z5276 u79 79) u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7247 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3378⟩,⟨⟨Z1030,(R (R Z5449 u22 22) u112 112),Z1030,Z1030⟩,⟨Z1889,Z6662,Z1889,Z1889⟩,⟨(R Z2678 u124 124),Z7480,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3656⟩⟩,⟨⟨⟨Z141,(R (R Z4234 u79 79) u112 112),Z141,Z141⟩,⟨(R u8 Z1220 8),(R Z5740 u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2076,Z6857,Z2076,Z2076⟩,⟨Z2876,Z7678,Z2876,Z2876⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4692,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1490,(R Z5840 u124 124),Z1490,Z1490⟩,⟨(R u45 Z2312 45),(R Z7052 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3150 109),Z7808,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z883,(R Z5299 u79 79),Z883,Z883⟩,⟨Z1777,Z6378,Z1777,Z1777⟩,⟨(R u49 Z2530 49),(R Z7289 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩,⟨⟨(R Z1068 u23 23),(R Z5473 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1962,Z6723,Z1962,Z1962⟩,⟨Z2731,(R Z7526 u28 28),Z2731,Z2731⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,(R Z5653 u96 96),Z1133,Z1133⟩,⟨Z1989,(R Z6783 u28 28),Z1989,Z1989⟩,⟨(R Z2809 u23 23),(R Z7578 u28 28),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4368 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1306,(R Z5767 u96 96),Z1306,Z1306⟩,⟨Z2202,(R Z6891 u28 28),Z2202,Z2202⟩,⟨(R u113 Z2930 113),(R Z7722 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z5213 u22 22) u79 79),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5982,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7152,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3244,(R Z7847 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z980 87),(R Z5370 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1851,(R Z6490 u64 64),Z1851,Z1851⟩,⟨(R u113 Z2603 113),Z7432,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1176 87),(R Z5682 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2028,Z6803,Z2028,Z2028⟩,⟨Z2830,(R Z7632 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R Z296 u72 72),(R Z4560 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1385 u28 28),(R Z5791 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2229 107),(R Z6972 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7764 u28 28),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z5262 u79 79),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1611,(R Z6100 u64 64),Z1611,Z1611⟩,⟨(R u49 Z2490 49),(R Z7214 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3319⟩,⟨⟨Z1018,Z5399,Z1018,Z1018⟩,⟨Z1877,Z6584,Z1877,Z1877⟩,⟨Z2651,Z7456,Z2651,Z2651⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1192 87),(R Z5720 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2057,(R Z6838 u64 64),Z2057,Z2057⟩,⟨(R Z2861 u64 64),(R Z7659 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4630 u112 112),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1409,(R Z5818 u112 112),Z1409,Z1409⟩,⟨(R u43 Z2248 43),Z7010,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7787,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z5281 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,Z6314,Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z7253 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3392⟩,⟨⟨Z1034,(R (R Z5454 u22 22) u96 96),Z1034,Z1034⟩,⟨(R u109 Z1918 109),(R Z6688 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R Z7488 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4244 u79 79) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1231 87),(R Z5746 u112 112),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z6868 u64 64),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2880,(R Z7684 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4706 u112 112),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1498,(R Z5847 u124 124),Z1498,Z1498⟩,⟨(R u109 Z2316 109),Z7086,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7814 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z925,(R (R Z5306 u79 79) u112 112),Z925,Z925⟩,⟨Z1781,(R Z6410 u28 28),Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z7399,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩,⟨⟨Z1076,(R Z5482 u22 22),Z1076,Z1076⟩,⟨Z1967,Z6736,Z1967,Z1967⟩,⟨Z2763,Z7534,Z2763,Z2763⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30856 ok30856)
