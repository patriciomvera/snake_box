import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s17857 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1062965521542905892) (lf 90117) (lf 90117)) (node (lf 133602810945683) (lf 846774597889441834) (lf 133602810945683) (lf 133602810945683)) (lf 8389402717) (lf 3162371)) (node (node (lf 1207006484530044932) (lf 846766899294666764) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 139100905971885) (lf 1062953978281427006) (lf 139100905971885) (lf 139100905971885)) (lf 9076870068535266164902) (lf 3473749)) (node (node (lf 1302559) (lf 846766899831537684) (lf 1302559) (lf 1302559)) (lf 128107668906181) (lf 9298226494919463764140) (lf 123156577386536)) (node (node (lf 128104447385737) (lf 1062957274937262148) (lf 128104447385737) (lf 128104447385737)) (lf 14027448521) (lf 1117027414004498612) (lf 138554572243056))) (node (node (node (lf 4630618117) (lf 1062972119552196658) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864341) (lf 127554758180906) (lf 64325255864341) (lf 64325255864341)) (lf 1585320401457348688) (lf 3375385)) (node (node (lf 9597722761) (lf 76969572433932) (lf 9597722761) (lf 9597722761)) (node (lf 106115691372703) (lf 127557308317776) (lf 106115691372703) (lf 106115691372703)) (lf 136904835899593) (lf 3228009)) (node (node (lf 123158188531870) (lf 81367618945044) (lf 123158188531870) (lf 123158188531870)) (lf 44535388872717) (lf 1144046262788374734) (lf 131953475846196)) (node (node (lf 59926403964965) (lf 9002776810074652622884) (lf 59926403964965) (lf 59926403964965)) (lf 1728659) (lf 2039929) (lf 100067101294636))) (node (node (node (lf 11208302727) (lf 765699906710355976) (lf 11208302727) (lf 11208302727)) (node (lf 31339772796967) (lf 104466221613104) (lf 31339772796967) (lf 31339772796967)) (lf 1925351) (lf 3211569)) (node (node (lf 3422773267) (lf 104463000387596) (lf 3422773267) (lf 3422773267)) (lf 106115624304800) (lf 16846282987) (lf 3506553)) (node (node (lf 1026919682631049348) (lf 1098981673104474132) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8707800064226900869260) (lf 132507192107241) (lf 1835104)) (node (node (lf 1062944631225090188) (lf 1044925280483213348) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2023635) (lf 16980599019) (lf 123158724870216))) (node (node (node (lf 9597722763) (lf 6051198665889813790732) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136309) (lf 11945836594) (lf 66524279136309) (lf 66524279136309)) (lf 15638241477) (lf 3293509)) (node (node (lf 3691241495) (lf 93468018163726) (lf 3691241495) (lf 3691241495)) (lf 15503843527) (lf 132507057873101) (lf 100066161770526)) (node (node (lf 26940786663433) (lf 93469226237994) (lf 26940786663433) (lf 26940786663433)) (lf 1712209) (lf 9224480056519836713138) (lf 136352864600136)) (node (node (lf 7449436175) (lf 1044926379994775590) (lf 7449436175) (lf 7449436175)) (lf 1810643) (lf 1139548161054703804) (lf 14161117196)))) (node (node (node (node (lf 1138821) (lf 1004396186532397094) (lf 1138821) (lf 1138821)) (node (lf 1089971177462849682) (lf 855777391849963562) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 15101305037) (lf 3547567)) (node (node (lf 13758472325) (lf 90169349013516) (lf 13758472325) (lf 13758472325)) (node (lf 138551150149804) (lf 15570796648) (lf 138551150149804) (lf 138551150149804)) (lf 108807751488355205487820840) (lf 3408215)) (node (node (lf 105014166282395) (lf 747678905225494548) (lf 105014166282395) (lf 105014166282395)) (lf 8560226109437932765320) (lf 8523751535) (lf 1409068)) (node (node (lf 127554691563656) (lf 15839002732) (lf 127554691563656) (lf 127554691563656)) (lf 123709085556937) (lf 8523817079) (lf 139654889193596))) (node (node (node (lf 10000343173) (lf 1826872) (lf 10000343173) (lf 10000343173)) (node (lf 99517816152213) (lf 97860293378096) (lf 99517816152213) (lf 99517816152213)) (lf 123709622460577) (lf 3522841)) (node (node (lf 14026924169) (lf 9395634188) (lf 14026924169) (lf 14026924169)) (node (lf 105565935550622) (lf 130857453863016) (lf 105565935550622) (lf 105565935550622)) (lf 132506789159081) (lf 3244397)) (node (node (lf 10773348927599102173188) (lf 1071938082557001748) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 100344827939109294114947084) (lf 62129856946281) (lf 1490998)) (node (node (lf 59926672416781) (lf 103365099257892) (lf 59926672416781) (lf 59926672416781)) (lf 186924762103828) (lf 13872496543863466164280) (lf 112162266251316))) (node (node (node (lf 7305658333200028598407) (lf 738665108900970504) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407757334) (lf 1062953972912341040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1876069) (lf 3424567)) (node (node (lf 12013756563) (lf 134149814779916) (lf 12013756563) (lf 12013756563)) (lf 5167980613) (lf 15772246187) (lf 3391869)) (node (node (lf 100616656707719) (lf 9003074038853966594068) (lf 100616656707719) (lf 100616656707719)) (lf 1695823) (lf 1085498367919587536) (lf 2080894)) (node (node (lf 4228259883) (lf 1062952877159186468) (lf 4228259883) (lf 4228259883)) (lf 1630359) (lf 2072701) (lf 138552156323916))) (node (node (node (lf 10403045515) (lf 7010429357724455305228) (lf 10403045515) (lf 10403045515)) (node (lf 66524279136297) (lf 129754318340146) (lf 66524279136297) (lf 66524279136297)) (lf 15906676901) (lf 3424585)) (node (node (lf 12282224791) (lf 846774596010393614) (lf 12282224791) (lf 12282224791)) (lf 40136939708425) (lf 132507057823949) (lf 112160789856286)) (node (node (lf 57727112241161) (lf 1062942981286101034) (lf 57727112241161) (lf 57727112241161)) (lf 53331750412361) (lf 8121131061) (lf 131955086458956)) (node (node (lf 7583703085) (lf 882808892198256678) (lf 7583703085) (lf 7583703085)) (lf 2056415) (lf 1139544861982818492) (lf 1071979316391034894)))) (node (node (node (node (lf 1204363) (lf 14161362986) (lf 1204363) (lf 1204363)) (node (lf 31339638579237) (lf 855787294702420010) (lf 31339638579237) (lf 31339638579237)) (lf 778319) (lf 3293449)) (node (node (lf 5301854223) (lf 765688905688498188) (lf 5301854223) (lf 5301854223)) (node (lf 69823350956087) (lf 9003074061943710777406) (lf 69823350956087) (lf 69823350956087)) (lf 136905372803303) (lf 3375457)) (node (node (lf 8191210140627843104918) (lf 8781397857995132813332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13893214411) (lf 132507192090831) (lf 131952938975276)) (node (node (lf 128654404575370) (lf 747687701855387684) (lf 128654404575370) (lf 128654404575370)) (lf 15101206733) (lf 17114800375) (lf 136350046027806))) (node (node (node (lf 11074117765) (lf 6124949611188743929864) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460773) (lf 11945787440) (lf 134702859460773) (lf 134702859460773)) (lf 1013431976714698912) (lf 3522847)) (node (node (lf 14027071629) (lf 103363488710668) (lf 14027071629) (lf 14027071629)) (lf 1581121) (lf 8855486620552901755048) (lf 3457393)) (node (node (lf 99517145063557) (lf 8707664924895688933396) (lf 99517145063557) (lf 99517145063557)) (lf 130306155323589) (lf 62129856716849) (lf 113261912113206)) (node (node (lf 130303739125925) (lf 1098968476816900132) (lf 130303739125925) (lf 130303739125925)) (lf 974871) (lf 136905708437720) (lf 105565330604086))) (node (node (node (lf 11342520455) (lf 8560036922513145774088) (lf 11342520455) (lf 11342520455)) (node (lf 105015642742935) (lf 13959299120) (lf 105015642742935) (lf 105015642742935)) (lf 7852630117) (lf 3408193)) (node (node (lf 98966046916740) (lf 765699907113009166) (lf 98966046916740) (lf 98966046916740)) (lf 1026932878649892996) (lf 68727060930605) (lf 3359103)) (node (node (lf 126455112851590) (lf 90170691289124) (lf 126455112851590) (lf 126455112851590)) (lf 131405666967695) (lf 132507124957392) (lf 123158187999296)) (node (node (lf 3288653839) (lf 104464611000356) (lf 3288653839) (lf 3288653839)) (lf 16711950553) (lf 139105067245805) (lf 131956428636256))) (node (node (node (lf 13624500363) (lf 738678309214519308) (lf 13624500363) (lf 13624500363)) (node (lf 3825639465) (lf 134153036005432) (lf 3825639465) (lf 3825639465)) (lf 7449944167) (lf 3457357)) (node (node (lf 153933104447496) (lf 738678309751390228) (lf 153933104447496) (lf 153933104447496)) (lf 57729259970569) (lf 132507057627309) (lf 138549069316126)) (node (node (lf 57728185999397) (lf 129753110380592) (lf 57728185999397) (lf 57728185999397)) (lf 62127843418185) (lf 139104664576181) (lf 123159127523406)) (node (node (lf 35737416605737) (lf 801734195516145706) (lf 35737416605737) (lf 35737416605737)) (lf 1728667) (lf 14093884496544365527102) (lf 122606956314666)))) (node (node (node (node (lf 2483101701) (lf 14966816816) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 9002866885365735079978) (lf 64324987412517) (lf 64324987412517)) (lf 1827023) (lf 3244301)) (node (node (lf 10671480967) (lf 7010528436916257636364) (lf 10671480967) (lf 10671480967)) (node (lf 4228309023) (lf 114362363281476) (lf 4228309023) (lf 4228309023)) (lf 136904835915945) (lf 3490145)) (node (node (lf 12953329823) (lf 8707628896098669903892) (lf 12953329823) (lf 12953329823)) (lf 13893197963) (lf 140203773485263) (lf 105565196386356)) (node (node (lf 26941055131685) (lf 765702100364902436) (lf 26941055131685) (lf 26941055131685)) (lf 16174948553) (lf 16577880247) (lf 7084360464600666636328))) (node (node (node (lf 13221798021) (lf 639585917098639368) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675319574676) (lf 129749620293680) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 942183) (lf 3326245)) (node (node (lf 114359947870348) (lf 1062952875548573708) (lf 114359947870348) (lf 114359947870348)) (lf 175926222979120) (lf 7315742763) (lf 3375481)) (node (node (lf 810742502202318980) (lf 1062930883168108564) (lf 810742502202318980) (lf 810742502202318980)) (lf 130305886822541) (lf 111225344864161882050265136) (lf 1572928)) (node (node (lf 130304812884133) (lf 9002812838871671652388) (lf 130304812884133) (lf 130304812884133)) (lf 1777863) (lf 2056315) (lf 136352327729216))) (node (node (node (lf 900812293645844612) (lf 882808890184990728) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1107989974220161174) (lf 15972810800) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7852564517) (lf 3522881)) (node (node (lf 12080816260) (lf 8707610878401625505806) (lf 12080816260) (lf 12080816260)) (lf 5302198343) (lf 110016382146554406048989228) (lf 3473791)) (node (node (lf 31338833174565) (lf 11007164452) (lf 31338833174565) (lf 31338833174565)) (lf 8191291231262545068174) (lf 16443662515) (lf 139650862661696)) (node (node (lf 4228210727) (lf 765703199876530214) (lf 4228210727) (lf 4228210727)) (lf 761883) (lf 139104664527037) (lf 1004392886252634124))) (node (node (node (lf 1207006482449645572) (lf 6272631652368769122316) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8120639529) (lf 13153894456) (lf 8120639529) (lf 8120639529)) (lf 15638257831) (lf 3490127)) (node (node (lf 1269787) (lf 6272631656766815633428) (lf 1269787) (lf 1269787)) (lf 12101532530700077023240) (lf 9298240007368016167116) (lf 105564391079976)) (node (node (lf 57727649128457) (lf 1310776) (lf 57727649128457) (lf 57727649128457)) (lf 114912858317001) (lf 139104664461493) (lf 139651802185806)) (node (node (lf 1466419) (lf 1062942977795948586) (lf 1466419) (lf 1466419)) (lf 9224371956932425629850) (lf 1148555360443547838) (lf 122606552743972))))) (node (node (node (node (node (lf 90119) (lf 1062972118612672548) (lf 90119) (lf 90119)) (node (lf 133602945163411) (lf 7010564482205951082538) (lf 133602945163411) (lf 133602945163411)) (lf 761933) (lf 3252619)) (node (node (lf 11610988683) (lf 7010501415318493364236) (lf 11610988683) (lf 11610988683)) (node (lf 105565801316524) (lf 12752224318) (lf 105565801316524) (lf 105565801316524)) (lf 1908841) (lf 3490133)) (node (node (lf 10551960982613777399830) (lf 8707601874500905631764) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128106595131529) (lf 9298240007367613317292) (lf 136350717116456)) (node (node (lf 92919873962120) (lf 13154648132) (lf 92919873962120) (lf 92919873962120)) (lf 132506252353743) (lf 1135041812513980596) (lf 139654083887216))) (node (node (node (lf 2483200005) (lf 14161428530) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 9003074050948594499626) (lf 64324987297813) (lf 64324987297813)) (lf 1585320401457348688) (lf 3408153)) (node (node (lf 10805698701) (lf 103363488645132) (lf 10805698701) (lf 10805698701)) (node (lf 140200686117047) (lf 129756331606096) (lf 140200686117047) (lf 140200686117047)) (lf 136904835899561) (lf 3309929)) (node (node (lf 1351717) (lf 103364025516052) (lf 1351717) (lf 1351717)) (lf 59928820162573) (lf 1144046262788341966) (lf 136351522422836)) (node (node (lf 59926403964941) (lf 93469494558756) (lf 59926403964941) (lf 59926403964941)) (lf 7852302357) (lf 66528306077753) (lf 109962706092076))) (node (node (node (lf 11208351879) (lf 1062937482117349384) (lf 11208351879) (lf 11208351879)) (node (lf 34638307680295) (lf 129754989428784) (lf 34638307680295) (lf 34638307680295)) (lf 1990887) (lf 3309873)) (node (node (lf 10134659219) (lf 107761535320076) (lf 10134659219) (lf 10134659219)) (lf 12953567392) (lf 16040943819) (lf 3187075)) (node (node (lf 1368103) (lf 12617678868) (lf 1368103) (lf 1368103)) (lf 8707854109071898132620) (lf 132507192107217) (lf 1966192)) (node (node (lf 1062952877763674252) (lf 1062939679261130788) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1728663) (lf 17114816755) (lf 131954818023496))) (node (node (node (lf 10403029131) (lf 6272559594774731063308) (lf 10403029131) (lf 10403029131)) (node (lf 4362543159) (lf 1071960077353467954) (lf 4362543159) (lf 4362543159)) (lf 15638241445) (lf 3342661)) (node (node (lf 10671546515) (lf 78069084061710) (lf 10671546515) (lf 10671546515)) (lf 13893165191) (lf 132507057873069) (lf 1294366)) (node (node (lf 57727649128487) (lf 103365502828586) (lf 57727649128487) (lf 57727649128487)) (lf 44535523156041) (lf 2007157) (lf 138551887888456)) (node (node (lf 7449403407) (lf 11140464678) (lf 7449403407) (lf 7449403407)) (lf 1810635) (lf 1139548161054572732) (lf 14966423564)))) (node (node (node (node (lf 1204357) (lf 122606955397162) (lf 1204357) (lf 1204357)) (node (lf 133052988022930) (lf 1062942977796014122) (lf 133052988022930) (lf 133052988022930)) (lf 16980386013) (lf 3178761)) (node (node (lf 13758734477) (lf 747674507178983436) (lf 13758734477) (lf 13758734477)) (node (lf 1564735) (lf 15839232108) (lf 1564735) (lf 1564735)) (lf 108807456308923179341512744) (lf 3424599)) (node (node (lf 105014166282383) (lf 747678905762365460) (lf 105014166282383) (lf 105014166282383)) (lf 8560262142083443769480) (lf 7584211023) (lf 109962706092076)) (node (node (lf 1400875) (lf 15973220462) (lf 1400875) (lf 1400875)) (lf 132505178579145) (lf 8121147447) (lf 6715425577628246376478))) (node (node (node (lf 11074084997) (lf 1728700) (lf 11074084997) (lf 11074084997)) (node (lf 134702322573477) (lf 103366038798384) (lf 134702322573477) (lf 134702322573477)) (lf 1013431976714764496) (lf 3359007)) (node (node (lf 14027071631) (lf 7010564465713276665868) (lf 14027071631) (lf 14027071631)) (node (lf 1144019871287656606) (lf 134155988795496) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 136904835670185) (lf 3309933)) (node (node (lf 99517413531813) (lf 1098959680723877908) (lf 99517413531813) (lf 99517413531813)) (lf 130306155323595) (lf 62129856946257) (lf 105565330604086)) (node (node (lf 59926403915789) (lf 855774093315014692) (lf 59926403915789) (lf 59926403915789)) (lf 778263) (lf 1693419988264484920) (lf 113261777895476))) (node (node (node (lf 1122313) (lf 8560027915313891016712) (lf 1122313) (lf 1122313)) (node (lf 105015642841255) (lf 1098982770468175920) (lf 105015642841255) (lf 105015642841255)) (lf 7315726437) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 666610813397794830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11953940561512800755716) (lf 9224444023324234301610) (lf 3416479)) (node (node (lf 127005875314855) (lf 129752305074196) (lf 127005875314855) (lf 127005875314855)) (lf 61028331806735) (lf 132507124990184) (lf 109964048269376)) (node (node (lf 3288686607) (lf 1098981674178215972) (lf 3288686607) (lf 3288686607)) (lf 2023575) (lf 14020088513050675347548) (lf 139651667968076))) (node (node (node (lf 11476787339) (lf 8707529812508821061644) (lf 11476787339) (lf 11476787339)) (node (lf 8120639543) (lf 134152364916786) (lf 8120639543) (lf 8120639543)) (lf 16443547845) (lf 3457353)) (node (node (lf 12282159239) (lf 9529917454) (lf 12282159239) (lf 12282159239)) (lf 57729259986953) (lf 132507057823917) (lf 113260301500446)) (node (node (lf 31339370061861) (lf 1098971778305130538) (lf 31339370061861) (lf 31339370061861)) (lf 62127843434569) (lf 8389566517) (lf 136353133035596)) (node (node (lf 4362477609) (lf 12617826342) (lf 4362477609) (lf 4362477609)) (lf 1826971) (lf 2089087) (lf 1004392886789505044)))) (node (node (node (node (lf 80273610948740) (lf 14966669354) (lf 80273610948740) (lf 80273610948740)) (node (lf 31339638579221) (lf 1062952877561839658) (lf 31339638579221) (lf 31339638579221)) (lf 1040479) (lf 3326217)) (node (node (lf 9961593097067773902854) (lf 6567806579146423091212) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362592287) (lf 129755123646526) (lf 4362592287) (lf 4362592287)) (lf 132506789404873) (lf 3408225)) (node (node (lf 8191210140627843104910) (lf 765693303735009300) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 15772262603) (lf 140203907735783) (lf 136350985551916)) (node (node (lf 128654404575370) (lf 8560036937906308562980) (lf 128654404575370) (lf 128654404575370)) (lf 16174948557) (lf 16712130791) (lf 139648580960286))) (node (node (node (lf 13221601413) (lf 630578717843881992) (lf 13221601413) (lf 13221601413)) (node (lf 134702322458773) (lf 12616925232) (lf 134702322458773) (lf 134702322458773)) (lf 1013431976446263456) (lf 3195173)) (node (node (lf 14027071625) (lf 855760899175546892) (lf 14027071625) (lf 14027071625)) (lf 175926223028280) (lf 9150634525732254580904) (lf 3482023)) (node (node (lf 125906229469349) (lf 9002812830075578630164) (lf 125906229469349) (lf 125906229469349)) (lf 114912724033677) (lf 62129722695729) (lf 136351656640566)) (node (node (lf 103915460059277) (lf 11006246948) (lf 103915460059277) (lf 103915460059277)) (lf 1540295950055555094) (lf 1121531563521933528) (lf 112162400469046))) (node (node (node (lf 110512261111943) (lf 103363220209672) (lf 110512261111943) (lf 110512261111943)) (node (lf 135802505322663) (lf 15570108464) (lf 135802505322663) (lf 135802505322663)) (lf 7315693637) (lf 3440961)) (node (node (lf 10000416900) (lf 10738581518) (lf 10000416900) (lf 10000416900)) (lf 125357748953220) (lf 62129722466349) (lf 3383707)) (node (node (lf 126456052375686) (lf 90170691354660) (lf 126456052375686) (lf 126456052375686)) (lf 131405532717199) (lf 132506990739664) (lf 131954281152576)) (node (node (lf 7449485351) (lf 9003074047650059616292) (lf 7449485351) (lf 7449485351)) (lf 16711885001) (lf 139105067245757) (lf 136354475212896))) (node (node (node (lf 7453250302387237781643) (lf 765699906978791436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639541) (lf 1540152) (lf 8120639541) (lf 8120639541)) (lf 16040927463) (lf 3359055)) (node (node (lf 153935386165268) (lf 765699907515662356) (lf 153935386165268) (lf 153935386165268)) (lf 57729796874249) (lf 139104127590573) (lf 139648580960286)) (node (node (lf 57727112224777) (lf 1310768) (lf 57727112224777) (lf 57727112224777)) (lf 62128917192781) (lf 139104933028069) (lf 131955220676686)) (node (node (lf 62125695672361) (lf 93462246850602) (lf 62125695672361) (lf 62125695672361)) (lf 2056395) (lf 14093884494345342271550) (lf 14966587440)))) (node (node (node (node (lf 4630585349) (lf 130856849883184) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 104465013653546) (lf 64324987412501) (lf 64324987412501)) (lf 2089183) (lf 3293453)) (node (node (lf 13892706439) (lf 8707628891700623392780) (lf 13892706439) (lf 13892706439)) (node (lf 8523341879) (lf 127556503011396) (lf 8523341879) (lf 8523341879)) (lf 136905372803301) (lf 3514795)) (node (node (lf 15100813471) (lf 9002776801278559600660) (lf 15100813471) (lf 15100813471)) (lf 1053955576194228362) (lf 140203773452495) (lf 109963242962996)) (node (node (lf 26941055131661) (lf 846770199440212004) (lf 26941055131661) (lf 26941055131661)) (lf 16175079633) (lf 17114783975) (lf 9150395800859894513704))) (node (node (node (lf 1006706695) (lf 639585917635510280) (lf 1006706695) (lf 1006706695)) (node (lf 1098977826827436180) (lf 130849266139184) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1892581) (lf 3162407)) (node (node (lf 114359947870344) (lf 12617613324) (lf 114359947870344) (lf 114359947870344)) (lf 106115691421857) (lf 16040960235) (lf 3408249)) (node (node (lf 1026919682631073957) (lf 1071938082557067284) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 130306960629901) (lf 13577312605488510795824) (lf 1638472)) (node (node (lf 130303739076749) (lf 97867541135396) (lf 130303739076749) (lf 130303739076749)) (lf 2023641) (lf 8523849851) (lf 138551351017536))) (node (node (node (lf 1138699) (lf 12617580552) (lf 1138699) (lf 1138699)) (node (lf 1107986125593821334) (lf 16375513136) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6778560549) (lf 3547567)) (node (node (lf 1237015) (lf 91268994875406) (lf 1237015) (lf 1237015)) (lf 13893181639) (lf 110016824881924623630434348) (lf 3506559)) (node (node (lf 22542605918217) (lf 765703206855852070) (lf 22542605918217) (lf 22542605918217)) (lf 8781650092566125297806) (lf 16846348531) (lf 112163608428616)) (node (node (lf 2886000655) (lf 846770199574429734) (lf 2886000655) (lf 2886000655)) (lf 1007691) (lf 139104664395965) (lf 122608164110348))) (node (node (node (lf 9887797121270128132100) (lf 738667307924226060) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106115557138605) (lf 15570108472) (lf 106115557138605) (lf 106115557138605)) (lf 16040911015) (lf 3293521)) (node (node (lf 10671579283) (lf 738671705970737172) (lf 10671579283) (lf 10671579283)) (lf 12101532530700077006856) (lf 9298240007368016167084) (lf 109962437656616)) (node (node (lf 92919941079177) (lf 129754989854828) (lf 92919941079177) (lf 92919941079177)) (lf 123709085573325) (lf 1135043461982863588) (lf 138553498501216)) (node (node (lf 11289920813158069854226) (lf 1098971775351783466) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1810525) (lf 1148555359906676926) (lf 122608164306980))))) (node (node (node (node (node (lf 1161938600137375748) (lf 14161313828) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 100067639189650) (lf 8707664936990316838954) (lf 100067639189650) (lf 100067639189650)) (lf 1024093) (lf 3350935)) (node (node (lf 13758472331) (lf 8707601870102859120652) (lf 13758472331) (lf 13758472331)) (node (lf 138551351550132) (lf 13154877508) (lf 138551351550132) (lf 138551351550132)) (lf 66528037642313) (lf 3539285)) (node (node (lf 10551960982613777399822) (lf 9002749779680795328532) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 128107132035209) (lf 1957999) (lf 138549740404776)) (node (node (lf 127554691580068) (lf 1062977066146562152) (lf 127554691580068) (lf 127554691580068)) (lf 15101206735) (lf 1135043461982748852) (lf 138555109113976))) (node (node (node (lf 4630814725) (lf 129757338239032) (lf 4630814725) (lf 4630814725)) (node (lf 103915996995749) (lf 129753781469226) (lf 103915996995749) (lf 103915996995749)) (lf 193520556818524) (lf 3424537)) (node (node (lf 14026924173) (lf 855760899175481356) (lf 14026924173) (lf 14026924173)) (node (lf 140200686117023) (lf 134154378182736) (lf 140200686117023) (lf 140200686117023)) (lf 136905372803273) (lf 3342697)) (node (node (lf 10773132750418941878276) (lf 855765297221992468) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 59928551661581) (lf 1144045712696983758) (lf 138550545711156)) (node (node (lf 26941055082509) (lf 801730896981262372) (lf 26941055082509) (lf 26941055082509)) (lf 186924762103876) (lf 1693419988264583272) (lf 136350985551916))) (node (node (node (lf 11208417415) (lf 10738532360) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 130854501072944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990891) (lf 3162419)) (node (node (lf 10403094675) (lf 114358605185036) (lf 10403094675) (lf 10403094675)) (lf 12953551008) (lf 16040943787) (lf 3219847)) (node (node (lf 3691323431) (lf 8707718968091217477652) (lf 3691323431) (lf 3691323431)) (lf 8707854107422429315212) (lf 132507192074449) (lf 2031736)) (node (node (lf 1062952877763625100) (lf 1098968476816965668) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1827015) (lf 17114816747) (lf 113263388508236))) (node (node (node (lf 11476770955) (lf 666609713886167052) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023607) (lf 12617924658) (lf 66524816023607) (lf 66524816023607)) (lf 16443613413) (lf 3375433)) (node (node (lf 12282159251) (lf 103363622862862) (lf 12282159251) (lf 12282159251)) (lf 1035941177416278150) (lf 130307900154029) (lf 105563719991326)) (node (node (lf 31338833174537) (lf 882798996190953514) (lf 31338833174537) (lf 31338833174537)) (lf 53331750412365) (lf 8389599349) (lf 139651399532616)) (node (node (lf 3288703017) (lf 1044926379994841126) (lf 3288703017) (lf 3288703017)) (lf 2056413) (lf 1139548160517701820) (lf 1004396184921784334)))) (node (node (node (node (lf 1138823) (lf 122608164356138) (lf 1138823) (lf 1138823)) (node (lf 133053122240658) (lf 1098971775351849002) (lf 133053122240658) (lf 133053122240658)) (lf 16980353229) (lf 3211529)) (node (node (lf 918828891447050372) (lf 8781397853597086302220) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362592311) (lf 15973449838) (lf 4362592311) (lf 4362592311)) (lf 108807751488355205487591464) (lf 3490135)) (node (node (lf 105014031999119) (lf 7231871355800711905300) (lf 105014031999119) (lf 105014031999119)) (lf 8560262142083443753096) (lf 8523735119) (lf 112161729380396)) (node (node (lf 11544125578) (lf 16375873652) (lf 11544125578) (lf 11544125578)) (lf 14027432137) (lf 8523800631) (lf 100066161770526))) (node (node (node (lf 13221568645) (lf 1827004) (lf 13221568645) (lf 13221568645)) (node (lf 134702322573461) (lf 855781789896425520) (lf 134702322573461) (lf 134702322573461)) (lf 8302034753247350751392) (lf 3440927)) (node (node (lf 10805682313) (lf 8707664920497642422284) (lf 10805682313) (lf 10805682313)) (node (lf 139650863194270) (lf 130857722298476) (lf 139650863194270) (lf 139650863194270)) (lf 9150666052579048063176) (lf 3342701)) (node (node (lf 95119098552453) (lf 9932505108) (lf 95119098552453) (lf 95119098552453)) (lf 112713566560397) (lf 62129856946225) (lf 109963377180726)) (node (node (lf 103915460059301) (lf 1044925280483147812) (lf 103915460059301) (lf 103915460059301)) (lf 974919) (lf 1121531563521933528) (lf 136351522422836))) (node (node (node (lf 4899282953) (lf 747672308155727880) (lf 4899282953) (lf 4899282953)) (node (lf 105015642841239) (lf 12751192112) (lf 105015642841239) (lf 105015642841239)) (lf 7047258181) (lf 3350935)) (node (node (lf 1220629) (lf 666610813934665742) (lf 1220629) (lf 1220629)) (lf 125358017413317) (lf 1941613) (lf 3506557)) (node (node (lf 100066833784966) (lf 134150351650836) (lf 100066833784966) (lf 100066833784966)) (lf 100949364644900102929465414) (lf 1085498367919587536) (lf 112163071557696)) (node (node (lf 7449485355) (lf 12617809956) (lf 7449485355) (lf 7449485355)) (lf 9076798002143725928598) (lf 1711436586065756252) (lf 123159127523406))) (node (node (node (lf 13624270987) (lf 9002677717688710758412) (lf 13624270987) (lf 13624270987)) (node (lf 4362543157) (lf 107764756545592) (lf 4362543157) (lf 4362543157)) (lf 16443547813) (lf 3375437)) (node (node (lf 3825393685) (lf 12617629710) (lf 3825393685) (lf 3825393685)) (lf 57729796874309) (lf 139104396091597) (lf 131951999451166)) (node (node (lf 26940786647049) (lf 11409817642) (lf 26940786647049) (lf 26940786647049)) (lf 62128917192783) (lf 139104933028083) (lf 138552156323916)) (node (node (lf 7583703081) (lf 104464745218086) (lf 7583703081) (lf 7583703081)) (lf 1728715) (lf 14093884496544902529118) (lf 14161182740)))) (node (node (node (node (lf 1089541) (lf 122607492284464) (lf 1089541) (lf 1089541)) (node (lf 64325255864371) (lf 1071960076816597034) (lf 64325255864371) (lf 64325255864371)) (lf 778271) (lf 3178765)) (node (node (lf 10671480971) (lf 765688906225369100) (lf 10671480971) (lf 10671480971)) (node (lf 8523358271) (lf 8560226106682844512324) (lf 8523358271) (lf 8523358271)) (lf 132506789404841) (lf 3440993)) (node (node (lf 8191210140627843072142) (lf 765693304271880212) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13758980235) (lf 132507192058063) (lf 100067638165556)) (node (node (lf 15704875146) (lf 765702099828031524) (lf 15704875146) (lf 15704875146)) (lf 132506252353737) (lf 16712130743) (lf 94569274638376))) (node (node (node (lf 11074183301) (lf 846753704886501384) (lf 11074183301) (lf 11074183301)) (node (lf 846776247694688404) (lf 104457765847088) (lf 846776247694688404) (lf 846776247694688404)) (lf 843877) (lf 3227941)) (node (node (lf 87970460827784) (lf 1062926485121597452) (lf 87970460827784) (lf 87970460827784)) (lf 175926223028272) (lf 1925227) (lf 3506545)) (node (node (lf 99517413499013) (lf 97866467393556) (lf 99517413499013) (lf 99517413499013)) (lf 130306960662733) (lf 62129722499121) (lf 138550679928886)) (node (node (lf 130303739125901) (lf 801730897383931940) (lf 130303739125901) (lf 130303739125901)) (lf 1777875) (lf 136905708339416) (lf 131953610063926))) (node (node (node (lf 11342520453) (lf 1044909887320358920) (lf 11342520453) (lf 11342520453)) (node (lf 855784546461073558) (lf 1099008059235991600) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315693605) (lf 3473729)) (node (node (lf 12080816274) (lf 747675606690611214) (lf 12080816274) (lf 12080816274)) (lf 125358017388676) (lf 68726792233005) (lf 3408255)) (node (node (lf 1384489) (lf 1062939682751217700) (lf 1384489) (lf 1384489)) (lf 131405532684431) (lf 16577896691) (lf 136352327729216)) (node (node (lf 4228259855) (lf 129753378816036) (lf 4228259855) (lf 4228259855)) (lf 136354476007624) (lf 139105067180221) (lf 9372081002112122585152))) (node (node (node (lf 1155085) (lf 87970325856268) (lf 1155085) (lf 1155085)) (node (lf 4362543145) (lf 1062953972912341048) (lf 4362543145) (lf 4362543145)) (lf 16577798375) (lf 3408207)) (node (node (lf 1261038683465875464) (lf 1062937482922655764) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 12101532530700077023300) (lf 130307497500845) (lf 100066832859176)) (node (node (lf 31339370061833) (lf 11946688562) (lf 31339370061833) (lf 31339370061833)) (lf 62128917192777) (lf 139104933028021) (lf 136353267253326)) (node (node (lf 62126769446957) (lf 103365501911082) (lf 62126769446957) (lf 62126769446957)) (lf 1663131) (lf 115457101795695841518534718) (lf 1004396186398179364)))) (node (node (node (node (lf 1409392645) (lf 1728560) (lf 1409392645) (lf 1409392645)) (node (lf 31339638464533) (lf 107763548586026) (lf 31339638464533) (lf 31339638464533)) (lf 1826975) (lf 3326221)) (node (node (lf 13892837519) (lf 93467883945996) (lf 13892837519) (lf 13892837519)) (node (lf 69823216672799) (lf 129755526299716) (lf 69823216672799) (lf 69823216672799)) (lf 132506789388489) (lf 3539297)) (node (node (lf 123708011454623) (lf 93468420816916) (lf 123708011454623) (lf 123708011454623)) (lf 1679437) (lf 1144046262788374758) (lf 112162266251316)) (node (node (lf 59926672416811) (lf 7010528450110397169700) (lf 59926672416811) (lf 59926672416811)) (lf 8855446076609906966728) (lf 17114783927) (lf 9150449844055423057960))) (node (node (node (lf 2617319431) (lf 6124985639985762959368) (lf 2617319431) (lf 2617319431)) (node (lf 1098981675319459988) (lf 134148203675696) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1925349) (lf 3227943)) (node (node (lf 114359947853960) (lf 8707718963693170966540) (lf 114359947853960) (lf 114359947853960)) (lf 106115624304800) (lf 16846266603) (lf 3424633)) (node (node (lf 1026915284316102788) (lf 1098959680723943444) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8707854109071898132676) (lf 13577312605488242360368) (lf 1671244)) (node (node (lf 846771849111306380) (lf 103365099323428) (lf 846771849111306380) (lf 846771849111306380)) (lf 1777815) (lf 17114833147) (lf 112163608428616))) (node (node (node (lf 1006739467) (lf 6124958620587021942796) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220062870) (lf 1062947375842525234) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15906709733) (lf 3195205)) (node (node (lf 253975) (lf 765690005736996878) (lf 253975) (lf 253975)) (lf 15503794375) (lf 110016824868412175078228012) (lf 3539327)) (node (node (lf 57727112241189) (lf 11141382182) (lf 57727112241189) (lf 57727112241189)) (lf 8781650092566125265038) (lf 16577880243) (lf 113263120072776)) (node (node (lf 4228210703) (lf 93469628776486) (lf 4228210703) (lf 4228210703)) (lf 614427) (lf 139104127525053) (lf 950363984375562252))) (node (node (node (lf 1207006484530044938) (lf 6567779557548658819084) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 139101174472885) (lf 15838576696) (lf 139101174472885) (lf 139101174472885)) (lf 16577781927) (lf 3375445)) (node (node (lf 10671579275) (lf 6567779561946705330196) (lf 10671579275) (lf 10671579275)) (lf 128106595147973) (lf 8855504637150434525356) (lf 112161460944936)) (node (node (lf 128104447402149) (lf 1540256) (lf 128104447402149) (lf 128104447402149)) (lf 132505178595533) (lf 9298276040563618513076) (lf 139653010145376)) (node (node (lf 100617462112403) (lf 11408900138) (lf 100617462112403) (lf 100617462112403)) (lf 794717) (lf 1148553160883421374) (lf 950363985986175012))))) (node (node (node (node (node (lf 1106053) (lf 14966620196) (lf 1106053) (lf 1106053)) (node (lf 133053122248883) (lf 97867943788586) (lf 133053122248883) (lf 133053122248883)) (lf 8389369933) (lf 3514795)) (node (node (lf 11610988677) (lf 9002749775282748817420) (lf 11610988677) (lf 11610988677)) (node (lf 138551351550124) (lf 13960183888) (lf 138551351550124) (lf 138551351550124)) (lf 66528037642281) (lf 3359063)) (node (node (lf 10551960982613777367054) (lf 90169885884436) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8560262142083443769540) (lf 69826572574799) (lf 139649252048936)) (node (node (lf 127554691580040) (lf 15570567272) (lf 127554691580040) (lf 127554691580040)) (lf 16174948559) (lf 2023543) (lf 139654620758136))) (node (node (node (lf 9463472261) (lf 1728568) (lf 9463472261) (lf 9463472261)) (node (lf 134702859460787) (lf 134151828045866) (lf 134702859460787) (lf 134702859460787)) (lf 193520556818512) (lf 3490073)) (node (node (lf 10805698697) (lf 1062926485121531916) (lf 10805698697) (lf 10805698697)) (node (lf 140200551833759) (lf 129757942218856) (lf 140200551833759) (lf 140200551833759)) (lf 136905372803241) (lf 3195245)) (node (node (lf 10773348923201055662084) (lf 1062930883168043028) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 100344827939109294114947140) (lf 1974385) (lf 139650057355316)) (node (node (lf 59926672416805) (lf 90163711967268) (lf 59926672416805) (lf 59926672416805)) (lf 186923151294484) (lf 1693419988264583224) (lf 109963242962996))) (node (node (node (lf 13356032135) (lf 6125057697579801018376) (lf 13356032135) (lf 13356032135)) (node (lf 93696104703966975552176150) (lf 1540144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 133056612319460) (lf 3359031)) (node (node (lf 12013707411) (lf 129751768203276) (lf 12013707411) (lf 12013707411)) (lf 1613893) (lf 16846250155) (lf 3375485)) (node (node (lf 10847144912192706764806) (lf 107762072190996) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 8707854109071898083468) (lf 132507057856721) (lf 2064508)) (node (node (lf 3288686631) (lf 11006312484) (lf 3288686631) (lf 3288686631)) (lf 2023623) (lf 1144052860663513322) (lf 131955086458956))) (node (node (node (lf 13624254603) (lf 846758103201513484) (lf 13624254603) (lf 13624254603)) (node (lf 3825655849) (lf 8707718984583891894322) (lf 3825655849) (lf 3825655849)) (lf 15906676933) (lf 3408201)) (node (node (lf 10671546503) (lf 9529851918) (lf 10671546503) (lf 10671546503)) (lf 1646665) (lf 139104396091621) (lf 109961766567966)) (node (node (lf 57728185999399) (lf 1044928582776586282) (lf 57728185999399) (lf 57728185999399)) (lf 62127843434573) (lf 68727597867061) (lf 113263388508236)) (node (node (lf 4362477613) (lf 11140530214) (lf 4362477613) (lf 4362477613)) (lf 1810587) (lf 9335178535360133824700) (lf 122605076348942)))) (node (node (node (node (lf 1204359) (lf 1071979318270083114) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 11408965674) (lf 1482805) (lf 1482805)) (lf 794719) (lf 3227913)) (node (node (lf 1171471) (lf 91268860657676) (lf 1171471) (lf 1171471)) (node (lf 35738356211743) (lf 16376103028) (lf 35738356211743) (lf 35738356211743)) (lf 108807751488355205353373736) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 8707610881700160389140) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5302231115) (lf 140203907735787) (lf 113261241024556)) (node (node (lf 15704883371) (lf 747687701318516772) (lf 15704883371) (lf 15704883371)) (lf 132506252353741) (lf 16712130803) (lf 105563719991326))) (node (node (node (lf 10000375941) (lf 14161526846) (lf 10000375941) (lf 10000375941)) (node (lf 103915996881045) (lf 1062947375842476080) (lf 103915996881045) (lf 103915996881045)) (lf 1013431976714764448) (lf 3490079)) (node (node (lf 14026907785) (lf 97865930522636) (lf 14026907785) (lf 14026907785)) (node (lf 139650796011678) (lf 134156257230956) (lf 139650796011678) (lf 139650796011678)) (lf 9150666052579048063144) (lf 3375473)) (node (node (lf 125905692598437) (lf 801722101290909716) (lf 125905692598437) (lf 125905692598437)) (lf 130305886871693) (lf 62129856913457) (lf 112162400469046)) (node (node (lf 95119232770189) (lf 1062939679261065252) (lf 95119232770189) (lf 95119232770189)) (lf 581655) (lf 136905708437736) (lf 9150449850652492824628))) (node (node (node (lf 9740205152082650513412) (lf 846767998537875464) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135802505322675) (lf 13153894448) (lf 135802505322675) (lf 135802505322675)) (lf 7047258149) (lf 3375425)) (node (node (lf 434197) (lf 8781316789903305113614) (lf 434197) (lf 434197)) (lf 112163609419908) (lf 68727060930637) (lf 3539325)) (node (node (lf 126456052383911) (lf 765702107344224292) (lf 126456052383911) (lf 126456052383911)) (lf 100949364644900102929432590) (lf 132507124990160) (lf 113262583201856)) (node (node (lf 4228259879) (lf 8707718976887310499876) (lf 4228259879) (lf 4228259879)) (lf 15101272265) (lf 1711436586065690716) (lf 131955220676686))) (node (node (node (lf 11476885643) (lf 81373255860236) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023605) (lf 129754989428792) (lf 66524816023605) (lf 66524816023605)) (lf 15369543845) (lf 3391821)) (node (node (lf 3825377289) (lf 8781713106670514438158) (lf 3825377289) (lf 3825377289)) (lf 44535120437257) (lf 139104396091565) (lf 136350046027806)) (node (node (lf 57727649128485) (lf 10737877040) (lf 57727649128485) (lf 57727649128485)) (lf 53331750395977) (lf 136905641320629) (lf 139651667968076)) (node (node (lf 7583834161) (lf 8781713119864653971494) (lf 7583834161) (lf 7583834161)) (lf 2056403) (lf 14093884496544902398014) (lf 122606553661476)))) (node (node (node (node (lf 872488965) (lf 14965735472) (lf 872488965) (lf 872488965)) (node (lf 29140480991253) (lf 12617859114) (lf 29140480991253) (lf 29140480991253)) (lf 1843423) (lf 3195149)) (node (node (lf 13892706443) (lf 846770197829599244) (lf 13892706443) (lf 13892706443)) (node (lf 69823350956063) (lf 8707800059272789360708) (lf 69823350956063) (lf 69823350956063)) (lf 136904835915977) (lf 3473761)) (node (node (lf 8191210140077751713934) (lf 7010528441314304147476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15772278987) (lf 140203907735759) (lf 1474612)) (node (node (lf 1417261) (lf 6567806592340562624548) (lf 1417261) (lf 1417261)) (lf 15101206729) (lf 17114783987) (lf 98967321215016))) (node (node (node (lf 13221666949) (lf 6124958618387998687240) (lf 13221666949) (lf 13221666949)) (node (lf 1098981675319574692) (lf 127550328602672) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 876647) (lf 3309861)) (node (node (lf 114358739894408) (lf 9395699724) (lf 114358739894408) (lf 114358739894408)) (lf 1441187619047669808) (lf 7449976939) (lf 3252619)) (node (node (lf 125906229502117) (lf 103364025581588) (lf 125906229502117) (lf 125906229502117)) (lf 130306155323533) (lf 62129454063665) (lf 139650191573046)) (node (node (lf 103915460010125) (lf 8707664933691781955620) (lf 103915460010125) (lf 103915460010125)) (lf 1827033) (lf 136905574121688) (lf 139650191573046))) (node (node (node (lf 13490266249) (lf 9127198728) (lf 13490266249) (lf 13490266249)) (node (lf 1107989974220161190) (lf 15838576688) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7852564549) (lf 3506497)) (node (node (lf 98966046916740) (lf 747675607227482126) (lf 98966046916740) (lf 98966046916740)) (lf 1630279) (lf 110016824881924623630630956) (lf 3441023)) (node (node (lf 26940786663461) (lf 1098968479770247204) (lf 26940786663461) (lf 26940786663461)) (lf 8781650092566125297862) (lf 16846332147) (lf 138551351017536)) (node (node (lf 7449485327) (lf 134151425392676) (lf 7449485327) (lf 7449485327)) (lf 1007709) (lf 139104664527069) (lf 950349690724188172))) (node (node (node (lf 1206988890263601156) (lf 1062937482385784844) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8120705081) (lf 12751192120) (lf 8120705081) (lf 8120705081)) (lf 15638257863) (lf 3457359)) (node (node (lf 153935386165256) (lf 10738630676) (lf 153935386165256) (lf 153935386165256)) (lf 12101532526851584983048) (lf 139104127393965) (lf 1376296)) (node (node (lf 57728186064937) (lf 129753110380600) (lf 57728186064937) (lf 57728186064937)) (lf 12396716465226540220488) (lf 136905641205941) (lf 138552290541646)) (node (node (lf 11216124835161333661736) (lf 855777391849898026) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 2056347) (lf 1148555360443678942) (lf 116009482977316)))) (node (node (node (node (lf 2483134469) (lf 1826864) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864357) (lf 114360618450986) (lf 64325255864357) (lf 64325255864357)) (lf 1843297) (lf 3162383)) (node (node (lf 927828394254614662) (lf 801717702841729036) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8523341855) (lf 8707908152260916215888) (lf 8523341855) (lf 8523341855)) (lf 132506789388457) (lf 3211625)) (node (node (lf 15101075617) (lf 801722100888240148) (lf 15101075617) (lf 15101075617)) (lf 59928820162629) (lf 1080995317913796814) (lf 113261777895476)) (node (node (lf 24741897609229) (lf 8707628904894762926116) (lf 24741897609229) (lf 24741897609229)) (lf 1990867) (lf 16577781943) (lf 98967589650476))) (node (node (node (lf 10134560903) (lf 666607515399782408) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 458800) (lf 1499191) (lf 1499191)) (lf 1990885) (lf 3178801)) (node (node (lf 3422724115) (lf 9002866868873060663308) (lf 3422724115) (lf 3422724115)) (lf 12953567420) (lf 15906726059) (lf 3449251)) (node (node (lf 1026919682362613892) (lf 9932570644) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 8117504253868195217548) (lf 13577312604388730732592) (lf 1687630)) (node (node (lf 1062952877763674276) (lf 855774093315080228) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1728711) (lf 16980599027) (lf 113263120072776))) (node (node (node (lf 2885787659) (lf 8781289767206029213708) (lf 2885787659) (lf 2885787659)) (node (lf 3825655861) (lf 1098976173398360114) (lf 3825655861) (lf 3825655861)) (lf 16443580645) (lf 3227973)) (node (node (lf 450583) (lf 846770197963816974) (lf 450583) (lf 450583)) (lf 13490512007) (lf 139104396091627) (lf 98966650126366)) (node (node (lf 31339370061863) (lf 93469226172458) (lf 31339370061863) (lf 31339370061863)) (lf 8781650092016033906830) (lf 16846315699) (lf 131954818023496)) (node (node (lf 7449600043) (lf 91263223595046) (lf 7449600043) (lf 7449600043)) (lf 1007643) (lf 1139548161054703836) (lf 1004407179904008204))) (node (node (node (lf 9887797121270128132100) (lf 738667308461096972) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 139101174472877) (lf 16375513144) (lf 139101174472877) (lf 139101174472877)) (lf 15503777959) (lf 3391829)) (node (node (lf 86871821664394) (lf 738671706507608084) (lf 86871821664394) (lf 86871821664394)) (lf 128107132035269) (lf 9298240007368015970476) (lf 113260972589096)) (node (node (lf 128104447402121) (lf 936856485370658884) (lf 128104447402121) (lf 128104447402121)) (lf 14027448525) (lf 1135043461982863540) (lf 136355548954736)) (node (node (lf 133602945179827) (lf 801734195918815274) (lf 133602945179827) (lf 133602945179827)) (lf 6510321741) (lf 9408965512754617893054) (lf 1004407181514620964))))))
set_option maxRecDepth 524288 in
private def p17857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92606f8248969f166c5a74bed8b7a2cba5e7c0cf179d11d623a84b2937b088411189bc96e710745b94beb8d061b321d7c417075d199e333866e97d3118c2584be78b2216c42da856f16952f9604a809900251096207842497c7105406e810297c3193c15a4bdf8b8216fc22346698d7e19a25e2cbc50b5d2f6e2738bda97bb102c5c04bdb89be111a369c5710af22dda368c6d308261b442f74b45882e2d125eccb410b552f5e2ca85750b612d7e2098b5e973315d42d74b81882e046c5cc4381883a0b6c1c08b8097ab09a45e9c58b0b552cbe20e82a7165d1996339866497a302240094bcf8ad22d525e6c417073610aa23bc5b508ee0f325e5c5910b612f2616482f4978308dc5e082388c6310543184bc781ba03ca5e2c5410bc12ace20a829d15652f0e06683a8978300d409e46838d361a0a339c6d30ce52cfe14d8b3e977f03cc3128652977b1a7432c82b88d631acc3584b43877a2d0a5ddc40d09da177a5dcc3f90bbe2e54276831a976f10342ef4bb5890e16aa0f5c1eb05712cfe0a282488d93105459f42578b4e095c3644bb396ba194255fc413157d2ea65d485a696cb104c5b24bb186220fe25b7c40f080216ec5b742578d961aea12ac2550796095a55fcabf02052ebe2ce8b9f88362e7a5d6cb3b05692eae20b8b989753123c35d4ba78b121b525a6c40f08022d32323c6d30c8d2e965b686b88d0f1b4c34383b296cf165c2cd84468cb70f7c5b346598cb619625d1c6d90cef1acc33b4ba189da0e4c1a14b9f8b7a17e25cec28d05652e6e13e82c496df17bc5b7842497330e6c2184b9788260a7c5af442186ea10821aec38706b90ebe204838f085503c61d780f0972b137c2e085de9727118c09d4631884a037434e81030cb618c2324c6bf0c91189635f86249723164c2c78446967f2cfc0814b8f8d961b242e74b6385222d8c5b44b3b96761b425c6c41b054a04441fb85f897170d4428f4b898b8a170c2234b87805e2e160688b8380220232317c39f0b861582315c62f0c560ad2522c1e114892e0604e83588d331a6c34c4b2b897615045954b7f818e08125bec26305652d2e24d8b4a959711cc22e8aca96f708445394b798ade15dc22345738b22106c2b685730b7a17dc5bbc50f0a26111a5bac41d054203a40884b7381fa0254087462384da188a325c65b0c9519fe15986990c571a6c32b462381ba033c07986210c461b4c365862b0cfe040c1ec83a896af0ff45ab4b7187a612942da4b6f8d222db636986d096d7103427685e496d3104c2c682910bdd2d5e0678b5696cf104c2c6829d0bdd2d962f78b638da21b4c5b0c64f05652d7e28485f096a3105c5a84b5d8d961b225adc6830d361b342e64b598cfe199e365866696af0ea45638ab48dab104c2dd8b370bde1b2436586d496ab0ea40798b538cfe1b2c3114b5187a22d125a7c4730bed2d362e684250cf319e43644b4b8b22106c24884470b8a143c2fb4b498ada15cc2234b478b2a16c25a2c40b085d2d0e1e585b096831a6434d86c0967f0acc59ec62b16771b4c3274b39883616442fc4b378b76173259ac025024d2cce13b80f688ff0194281447d88fe11f41e64b31898a1472597c59d0bf12cb6017808c8c4f1b0434d8626895f11742574b2b88ba13f20c9c0650366064a594c4bf00ca06d40c94b2780de0fe21a3c47b098a0d1c0a94b25897e063a214c3b9077610a2591c4730a3908b6063822d15d516ce1e984ab0b652c8603581908cc31a3c3304b1f811a2c76197833b07f12c6e23a844696330b7c0094b17888211140a9800f04192c56006801102a6110c1064b1380ba01da588c45f09612b2e2a084b089af12e422a84d68b6f00dc56545af8b5e0eec2db46a18d6e1a82587c4bb09f5185e36286168c03111428e40058c020012586c4c707f12c2e2ee85d515612c2619c82d48c8b00d411781408c531b0c322460981ee182431445e987e60d0a2f0c5e107ca17a2583c04707992c1623984b0960700c40db81389603010c0a846ad829a053c00684410329181630286ac8c771b0c31d463d807211bc09f44dd88a20c942b584dc8c07180c31e4aff81d60972104c46d0ab20504005820895fb12fc0c84afb807211bc1684af9807211bc1694347801a06421a0c34707c60d0257bc4dd00fe2bd6355861b8d1e186a579c6190cbf1adc32f4af1807211bc09e4aef8d5218d635b863495db1324038819295d715641054ae988da1564105800b0281140e262819089ff13fc21e850295cf1b4c3154ae588c212b2571c5590456160254fc371090a2a7a570c4470a2a13f256fc06b15bb12fc0ca4adb88f612ec2924429882e10a42fb83f306ad19ae359866a95b3105c1e7839708592b5e0038ad588d60b4a425c16302ae212a569c41707a210ba180c41706f60c441ac42fd86020bf41e64ad1898a147a567c4c703212b3655d8117061b03f40094309861a0ee41844acb88d60b52564c4c309820fe2563c693091f1b2c33f448d891e10d424646798d961a4a303c6070cf10eae1d883ab0bdd0de620c82db06220de41ac4389882e0e24204842a958b0c4419e4ac38abe082a291c4c50329148629184410a412b062ce82ac957f17bc317869b0db52af603781929577038c07d81169573117c2564ab784d6169a55ac40f07fa1092559c0e102052ac6031806707f1) (ReplayFast.packedGroup 6 0x32e40934c8f80aa02f2088c2a502212f961ff837308452e962a983510a951b7636e8c8f08490ca619486929747100421143db87b60d32586c4650af92aee103855f0aba17e22fac39909520c2a2d3c5a7174a17b2171cabb0bea045c35383f505c60d622fac3c901ce0d6418c8012822b143416c830f174617d2088c11102290c360c88aed161904565f28111022a044c073830c99bb2d9c2fe4cdb80aa01440094ca78062329a66cc3f30679335e035852299ab0b8c04d835899a711142c04cb780ae32da668c58d16dd044607d80e3022131f663e82ca819703ec0654ccf80220642666c6110d45332e07d83f8999306fc663c1c500ca06525aac0cf16a91e2e06f80dd0f15308e0738c2295c30dc418782d915c132f62048cbc998b0e142184b8d8b16162439b42fb85f610bc1dd83bd17191a3634685aa85f70f9c1f282a505f6330e15285f8998315945d4438f88120e3a65fc3cf072e10ca65ec39108612ea65d483a4992b033c64a4cbb888a13f25aac40516a92d6e5ad83a8997318d430c4cb789520e641844cb589de07124cdc99b196e32d44fa4cb78332069444b4cb5833e228a4cdc9a91336066c4404cb388861602658c035195f11b40a04cad853e1e32655c29905361e4a654c4ef037d19be1eb8424865319bc1944c9788be325a368c6d10845329e23481bb028132962b4840318990e9e16483a697d72fac59b4bef8ace16ec5f785ee96832d042114ca38012064264ac405192932861c184308dbb0f641eb8abe8c97192c36e438f871e10c264fc5790bc10df6276837c993b16545b846d18da21a4206cc4910b5d035606c800b01a9326e13e879e992b037c2b58c9497ef16442fc8bf70bf932661c980b6992f11742f04c9584be2d52649c5590b013246067825f01e5323e2888690991b191c3104c8b805a0b52644c51706ad321e5c485f6990b00c40a04c8388ca12ec2234acd96da2b32640caf3059512ae25585b4848f1a5431286910c8e037c07980f7019a012c11c818703f2050c1234c7f899e1c3263ec6630c7131ee28d8519088d31e623382d098ef0b941e64c75899e0b2454e468996ba1a22346c68d0d8131ce2b38a8e98e311ac1664c6f8d321092636c2610b4d0b6e16d835698d7145c2fb4c6989da0e4c2a94c67894e2e62632c2d91805318e25385b48d6b0ff41b782c90d693186169846706852b16021815286fb0df45624c5f8b2216d262ec5bd18b716442fb4c59883a0f1c1df85ff02120fe260fc58d183d315e23782d498ab0a2c2fc4c53897613f2628c3cf072a10ca627c2a702211b6633b86d90be531365d483a8989700cc1684c498826037c2c6868d0db617b217dc3cb02210be625385ae81e30bec17c83a301e1311e2b183a4988b1014067856b0751310e074859d054e0962620c59d054e17fa61fc6d701be0eca61ec0cf16a92f0e2b18bc2987709cc0798c398762169a559c40b0855196e2cc81ff0ac114465738b6d0cb62aca18bc3170a220d5a61bc4b70896122c26c868f0d3d30d62dd8c2d8b1217b2313cc2d0c4e2f4a619c01101a115ee22f8ab9088615ea5accb59074930c60358502985f16242f7435395920d4c18d4bd384d62f4a616c0df04d603da615c58916dd30a6030808c8d7f03ac35f4c2787a210aa612c5bb0b952b1e56383a497472e8c1a6434f869e2e8c2f846b5874e123c34984228c0f181c35a466785ea199c1934c2381c6004a610c589183f16ec2f74c1d859226022c2c31106ad15fe2c2843f0afd306e1e8843285d3162c2b28405156e1ae435d8687091e0ba41d24c1988462b1c1d440cb81c6032a60bc47b02a5305628485f2982716742fc4c11879e10aa607c0a700aa1a9a57fc14915fd302660485a4981b159455b4c0b807211bc0a04c09875a0bd2603c517180b16f42fb4c03861e0d325cbc03705a12d4e1888358967f2d4c1d3432b86560fe259ac40908552b86283834c959b16ec5cb484b88c20b32365c13302620b52362c6370c360202361c563099a172a35fc0e500251af61b384cf0d6f0c9c1a686730cd91ace25d8ae08d4f107456646a58b1a2cfa311c4150c450d7620c835c8d37116c59a442782c2212a082c4150209103e20784268bdf104c2f74107882a041a2f8c4130be117b620985ec8beb104c2fa434f88220d3a1a6c41106991a3634d868c8c1f1adc307465d8d8a1972319c6c50c651a3e36286a68ce31acc33843b38d7e0eca345c6bf0d7919be365866e8c9b193435246638c9a198a33dc68f0cf518463478610800b1b0c002461f8d86187a1d9c68b07651a3634683b28d131a241d94421881e1082600c0e1020710540814423881e108a5ffc18f088a06345fec011041517ce20985f2956f162c55b4b4f88362d3a571c46d15c52ba61158ae8841308ac1044bfb88f62b422b0c39f0ac1032e1d080ca8863105c218442f882e10ba216c417085910ae20b842a86b310641ac4433882e10ca1adc41906b50d5e20c835686bf10641af45ff883617fa2fbc41b0bed17ee20d85fa822b107408a410f883a043a088c41d0221044e20e81128bf3106c2fc45fd883617f259cc5bd16712fe61518bae8c5f165c3174389879e0e2255dc41d15752fde2e285c30a262d2c5bc85ae822f107408b4bf5899e26225f9cab50c121a725f8c3d3094a16b25f7cba50b4d)) (q (ReplayFast.packedGroup 6 0x6644e644ad88ba12b2698c12b1a61038613280e10d9107c60f882b8971f15942e6465185661b2432883df171d34fe14f8c20995b2b9c5b68cac8cef12141b8853c86bf19dc340415382a60b8423d835e9a7b11ec0c34c578072315a0b9c173059934ee01a813e9a73015c0c34d37806a34b269ac43d087e171a699c0c7041501c60388194997710fc65d4d3180a205240c14d2389a62622586c12b038926162ab85c689f313e45864843908634444c24c138546304a47ac977108723d4077884281cb095412e80e5041524c60c28d230311093e1088930849b093c12683cc9a5f16742fe43b7876e0fe22bec5590af913e621f844509f134b623481409a5711b409f4bef8b122fba122c38706b507e6135858b0d16192455b82450ac607e411c4c1984e63062694c1e512dd349e2bf893c9a4b0a8c15f4c258aca13546124c3b884a1a543458625187531b62c58c6c958f0dbc1648ac7084515f6236857c979f09cc5e74d238082054a669c43d19a5348623685e68cab1ac432a4d1f85661b2432883df16ba159c2e64bcf98320ec45e742b783de16242848295056d2ece5d982b49a370a5c68d8cb195ce2db46584d1d852e1b241ef8b649a3709dc5b04bcf88062f3a658c297195b30bc1ef8be2995709dc2d54a55892a127c5c44771832210f40a043658ee20d943ae49fb8106021c00946cb8d9606223b8c36306de1dc24e9c9d313f6069c0cc8a2293f729540d089fa994b0f041cf8b598416096a16fc2df00910bd65ac82f49753100c164856917511b562c482970da930660678ca4885b0e1421683b9077a0d641fa810e874f100c1d34aef83562bba134c58b04d12d562b58b5496d30ff460c49cb8442272a2f5ccad0bd632aa5adc27d16b51e462dd8b6884a310243c84045808a09424ecc06513b1313e035818c94df0f445e545fb81d2313a17dc11d05f5166e1198cb08b2f102c613453f88420dd434b86b10a7d0d4e2cd859717122ddc2fd434d85b20d32036c3f900da0d4a12bc58904ae2cda35bc30f0d6d1af618784070d7916a62c5826b0b5129b653788b1064a29b25adc5750bc124162b58b5a90a309ec162442791fa24f4108890482d30fdc2f2415b82d2056c213899302da214268cc3b10205339e13f82c49613215450581a713e521560cc81a114710ca61ff8365061e0ca4207481b914222d40ce889482b705a442a89ad02b62782106c2a304190c6604b831906b112f667384f9097a17da405c5050906152a3f3c4d10a7518c61eb83df0c611f963f2880b103607843f347f190321fc440640338066119c58447b799561eda59dc419083a1fee0038009013d0ade15b8b3b0be51fc60cc87fa8f5b00c43d647ef8fe21fba3f9c06503191fc63f981990fe1345e231803102792ef65de8ab49a2b205c0d488249a2711e40a747e3903e1f8c0cd88129a23118c0c0802b0279343e30886368477092c11d4d0d88f6053a0a6c0430299342e25b84d89a1301040a847e9808205323f2c7e50fd1341e020847902a1341601d804e9a0702cc2a84d018c3601da67fc5250a9533f6020847b02a11e4e14a82930f25051e01e8146901f0bcc24547e9901e072c3f44cfb8a5e2026238848a8fcb106420e81cd03a6075c40487e50086018404f4cf989ca111a67ac4190836131467a4cf78b6a16c42488b7899eb11ec2924cf388f62c02678c01f0249272e10e89ca99df00841658af300f133b600c812695df11546758aef09b12e2e25d847b0a862e2a675c01f024d211e23d850317be00240378071108e0fe221bc435086e13621e5c50d0be109461e585f70bf211ec128815299d3087410989a494bb297410e8213136d29764e1821714b9339e25d84f899cb23dc4ac821d12f1338e28a82e106ad331e1818461005a0b4a232c45d08ca16b2570c3870a991b662838ae10b1a1b6233fc67f08492ce61ba86d09353228c4d481ab14852aee663818e941300b4230830305a127fe25f8469036213f24ecc1af006202324dfc0ad01660cfa499c1b119c1169e2c485a691bb06540de484d8d621a5a423c40d05a905ce233846b0bc105a60b4816f02c605e4423416982d205cc0ae884c90932374523416982d2212246ec9cd034a22ea459c0090022034a3d6c469027909a613489328f230dec215424388da04ea0eec2bf167209f40ee87ad19c6097c0ee8ce3058609fc59c87a5048628d408c82990f21090e5cf85bd0bf609f413f88b317f22aec1218ce29167339450488b3032713140c948b3916606940d489bf11ba29d20eecce304d607746718bf904fa2aec13f85bd0bf629dc121c1c90485237625d846916cd090e4cb89ff0486276456281d511b933960cc819d033626fc53a8ca7116507766718bf904fa09fc1358abb0b7a17ec5148a350486277c56288e303ba265c4f94a31946228fc10a82130422296c4968cb11365338e5fc872893a726844e9819d13612f664d98889035227525a0c989034625b255ec97914bf08444ac49d1957a0fe24dcca1b149a06640ce819b13a22a4c65388c0936b2d042d54997898a063a0b4c169131d24ce2438bd9084924be4978933145e06644db4933833a06844d2492f940a27c40d3899691fb24bc49989b9044223f2499c21f043a24ca497ca5f125e088c4da4ce188d204ea66fc02f01ad2b1623d8ac49973) (q (ReplayFast.packedGroup 6 0x99c4ef44978b220f4c24b85b4929f27940b789de8487338412185e091e7047c662434d86d60d32468c0cf074d21d622e854109f5210601d82f1009e3334246446188c2312a2d1c5a3033a25ca2d1c8d11082376c4a784cd032e2d0443a803112c6168c09c822f11e5168e0cb8ddb129e13345a088750062257c4b1887712d62344420815512b61914117846308de259c4b282f10a66258433086a30b4612324b0c01b1b1a0c745c2495b91a22104479c8f301de2582468cddb129e13345a0895f10ea258c6ee817b12b6074405088d09bbb065c015887712d62bc409c8965045e0e8c4794ddb834225b26ecc3a3130521ce0168c788b47168c4b048719bb221cc0cc88709bb306940cd894e958708945614877846232ba43ac87510ee06744394dd5852e17ca286c3d30b2a12aa1d3cdd5074d0d3e286834e9baf16fc32d4dd58cfa19cc6324dd3823e2b4a6e8c1190589373e08c82bc8b6716442d94dcd823a2d126e5c3d3096131ee1e98591179616d42bb856f092e31ea6e4c3d30b6916b623085ac9b8f1a4c2478c449b8b0f4c1854d3b88da34ea6c6c44d1b192e9e2028565174d31362b482731899274657684bf13a1370e1cf820a8f1b0a4c146878c8c5718ac1fc49519b8625424cac1a31329370e4af819f10e929c626389970bed26f654785a3151124de49b89bd14e1327e2738c9e8bdb11540d58cea875b19cc5b68c03075a17b26e0c29f157d36fe6af86cc973b09fc15f4b5f8b762d7a35cc6b9056909961328b9c856f09dc15b4047808e05426dec5090be503ce06f826b01e52d8e1318b629b77162413b8b649b732a2c4e681a1142d32c61368cb105652f8614b85f317c136de27484469b6b15dc22e85ae8bfb16442fe4db388f22c02295c31f05de0b2a1bbc52b06960dda6d8c197031912ce278834086070c0c2594daf836234426d6c52d1a1536ae2958d0a825311641118023025110e600d8439009d36a608d8cbe9823145c5b38c86896711842594397872e30426d3c2a503b9369607d810e885b0e142164da39b46087410b8a609b4724fc10889349b4327344a1821714c9343e42d82f1150914be29785331559031606280fe8c53148c2a744399a1e1a6a0fdc63b0c52051c21c81fa9b3f00ac231813e9b3b294c2d18a5a9b3715641034d3b846634ea6ccc03b002e013a4d4c06b032922064d488809b2f09b45aa4d95801a05426c9c225035a363c10580110ee127260d6818c938305bc6754041808205ec02c4163934e27040b1899091ff23fc10d89c4935327244d481a5117127260d581a7114522064e48881135131de23e8c76898f131c0c74d91929a29fc10e89d68bff16742ff442d813a10b408d83e307ce0d641e4810e9b1f002c00481ad032211141054d8d85e20b2a67ac39b18352c5e25f8b20899315945a644a181d60962082c2970209125e2508497171104165b68ae7020910b608d842c80e313240384b1584962c5458b819485d3037c174484799ea211a518c20f146104561b181148a73141429c4d8b8aa20cc42a54d198626132a1d5c22b0ab2160a082c105020e0f7c1d54b69819e2da259ec091167a0aca2f9cae716da17c42f983df1a3122060d488809b1316ec2e74d87853e16ec1e58d859abe1b6a352c2670d491b7606e829d0b1a1b72656c0dd020d2afe31880dd0b1232b455f4073862a01ca6c1c37f1b030c441ad4d7f8cf2173a6bec3fd07492ec620c8bb09af7197434f4d798b3a0a8c2fe4d7789522bc2644c387191135d6058855286bb0b841ae4ba1881a2e826b9c2831add2f562b486ba890f121c5ea4d718a0e1d3a6b7c5bd16d51b4e2de8d650da617da6b6c4f701160a04586438d80ae0e321a9c3530bf130ee1fe80cf0ad230ea6b5c46705a91e6613982790f3135a6063803501ad2ae65a784ad1572177a025c04b030d00de01b8ad48c4715a43114cb18cae1a642074c6f8e1207d43a14b33830e060c24f81408d7331bc32b4621852e1d222d5c40d011613dc6a942eb84ee037420a858919620a5c35c862117c616ac59982eb0c5919be327865716da1a643374bab88162eaa6b3c14905bd347e0678726871b0e3468f4d658b7a2eea6b1c4f1038935862428667861e199a5a9c02f01a51a36135858b0d191f3e1bf8b528f8710a439c47bf8f7e0dd41b487ce8f7f1efc1b687c28d831b046afc69918713576266881b034606a44f94905880a2412365c05709521b2c65b4d5b8aca1aea6acc393017930be3b182c90ed919be3378c2e98c3318419f4d5792ba07444694d5587260d026a9c31106fe0d0a315cab1063510a613b897886bf0b241af8c64820718ac08143838852145c1c183e307ca0d5c1e385f698cb0d8c6324abf8d220f6455f4d1f811602f21ecc3d9084930e6200842484df0a4c137465381ba2d52137c56704de0acc329868b1872347c1ec86c89a9f0e642a94433873610ca35dc3710d750d7e1af8d4e9aa30b246a746bb88060b2424286ba9a9f100c1d24a95952a353623382cc9a9716f415485f8981315e42b8844697930dc45e446bb874a1a04247866b0d76302259ecb3d020d199e16c86669a9312145e943b38876147a175c2eb076532862c48d1c8857185c30644298a2e0e0c6508429085531ee63d85f69a8f2ddc2fb4d458b3a17da6a1c4a90a99241606789049a83) (ReplayFast.packedGroup 6 0x229645e88a4929301945964829911226cc0cd89a2818b175413f8b0b194a031458e482784fe209c4e38a3f105206646e98a0f1257177448dc5d513a123e601480d090c32b1c6c7418b831606644f947eb843e088447d87eb10c227440cd88f8922b088c4908199122921b610e892b034a069c0cc886d12922ca448d4d919b22378e6f18de5843e08844834de3927e088c4e347018df61c0437e80cf0d69273e0d281a9139d28b65168a349bc30a7c08c86e2818b04640624dd394fa069c4e34dcb88da3212593cb27031937262cd8916945b292c10a8a2c999f05f45c94a0b8f1e1d22116c207040a111466741238246282c10e82111ae608b44974dc599a6063a4f9c855043a244c0d0892690ab21544f94dc3934e1fdc47d87f919d2363e0b183f89ae7246448981a711f122f645e81a7110535ae5ec81a7034a231a6b3c5911b912d162398dca894337845a2425584aa11ec250460188861802250c14f02a216742504d5f81ca304a4fcc59101ca17e24d7c29b1855169e2598af90f310f5e1eb85a6914f22144d789f9033e229a685c2b51abe195a079c62503f2033407949ef915e26ec0cf8a0693af084410a89d68f6303544f782368f1f0aec0ee478d8f1a1ec414c878e994b2ac45964c998a52342a64ac45300420b2a61bc529186d322664c80bd0216027a1a1c40d068531ce0be8cf298db11a40dc8644987725cc15d8a468b87170c2e28b7719b930ce5238b4791da298e0e889ea940313c404583428d83271c10989ba8cef25cc0e6898a84bb052c12e4653801230ca27cc4f918e5159e2b386c118d90396500865301ca374c3a040e594c61c5c0728c950e51039632987170b22298c2e183f3054635e433b80e50e7611ec2b58b8916d22d1c1ba836907721d0c644873e97e701345f946538e2e30ec500865305f61d02329ca630e8a1b8c13986529403280439c4c3b8e2e30ec3a2493d84e6033c2b4893c968f32945a34a638b7a1d1a474ca63145607340eb88e897672ecc2e74d6385522a0a6aec27714e528065008716998316441e88a6f194b117c2da4c7d8426250a612c0cf12852c6e56289ea940316f4158828504da29ca474c8e913522802563c3a11b852a662298a438a5a12dc19284d89397065c4cb499f835a265a4a0c44b09b124de0bd8d088917198435586a3086e122a016c02d1ad5231622e854709610efe01383bf076a0164057830691870e7c1d0822704150ede1da83b690c7065c0ce88970c8a218a451ca431146068c4fa481b9aba206c0cd8a0a9137357451c4885910a06940d4819b133d221643c88850332226a43cc19d034e21e2400c1a5035220023cdc2750f35147621d843d0a390c7e18f88c315320c8c54e431f863e2a8c19088c6863f0c7c19288c4920324dc4e58901043e2502560cac1055129c62cc8b1a93df031c06949e185da00924a8c40f080235fa44ac89512a2269c0cd899892a306940cf89f290e321c44a845ad859a31c42d649c18aca3542088c1190221059e2028cc0804b00940b344ab820212aa17ac40305e9132e2e284ca935b1674538452b88a614aa4c9c1a5138126461ff8ac687870e841e1498f844a371243ac4bb10e901060158040844b08946c7405381d6014a3d6c1bb0f5907e606f81f8929f2fe46b9487f880e30921b2c41f06c90f0e1e18ca48f33022c6b145f580ae17d20b8c2770f31014e0298d6682cf116c63e869a824f11540934163844e0324575415d938606a443f415982ba05640b1815f02ce26b20aec15d129e05ac0b889e082bb26444c78177132505660ab815d02b123be20682888227313c08948d988aa33b2089c113111b03f40c6485f90be27bc0eb88d890bf074c0e888ee90bb21740e981d110bd217644681d710b92d7e14a8b5e8cfb104416c867c9bc30eec6024ba7852a2e9a67ac11f19e9377e08f8cbe9ba70f946e94ddd8812046c56945f3853e17ca4d5c2a112c1267615082c28d1b037c34648ff823632f247eca17148e067454544b38726022c25944ab883e04821e9c3d309550a961528960884f109c47e8215043223fa44cc899135626740cd88829bb7141c35e43af87a20eba4e2c27b1619109e47e84270426085c4e24d9f8302367a4fbc11917350fa61f783e90799226644c81a5033e27da44cc8a5033222620b4c3e702d130f61398c3c9baf00d411781388d7b0b6416486bc875711b41d54dc5835a08943b84d8d8a6a07da44ac8a110fe066444a4ccd8516334249cca5d12712eb60f78bac8cab129c2a9453b8caa14ea665c3bb1a952ae62de8ab8985b046c5a84bd787a22f5a51bc0d5127d0f6e16c836b0a0e0f6c616415982b228da662c5711bad322e1648a4e9907148452c4c6387a2165463143f587ea0cf2601c009028119de151859d092e17e2303c2d906c607bc28586770c0e300a63bc3d118c52eb65d685f0970700bc5c180d2978f32fc3d14b07823633d208ac58d053604521e3c26d019e2f1a1cac3d1072a12945b885af078e2c1a33ec6870cfa35425c2c56506bd0ece25d83b318a52d0660485de960f0c1c6e2846b19152796022896b960e31da17ac2c906c60b6417a49678742332a4b2c25b12c705fc683437d881a0df22c9c593092216d22c7c5930b1e154c64185508d4b037c352496182320b0a4afc01b1b19132e28784ca92b7)))) (q (q (ReplayFast.packedGroup 6 0x225a014cbf9173600a4162827f0086224403080d100aa34440a085530a9610ec21e83870a49034603080bb016a0e1c642843b087a118c67f4061994e22146964043858a09fc5cd80290586010c1df897311a6265c02cc1d71315010e02182c3058a09fc5cd888300b217742ec85d509da2c940688b87084e2b1c12581830fde0182068c0d5033101661628883008609fc5cd805917fe265c514854b094e371202cc04305860b145cd80d50342209444180970cee087410985db0ba624bc461824b02c615640c18185015e127c24a854f088e130c56487f51b85010e162827f173600a443483071106010c05d80b507262e1c02c88250cee025c109892f15d60326008809f8016023204bcd730316208447d4059973600a402180bb07260b1413f80b5170e0e1c16182a1110621a42ee85d90baa01642138ac70fca2c2c06480ff1771010e162827f060e220c4348b9b0086209c27687ef10e22e1c2138ac700c317742ea84ed03322ac4013808c80870b1413f830710d217644134029858a0b0c15080290ff60f140cb813b189e2fe44418061013e003c02180eb01a2048c0d080a50aa6153c23980970a4a16542228b588247065c2ee85d90baa13b4614819880c3018432981a10bba176404dc5d50331025e1e282c3054200a43fd81970276313c5fc809b0342029404b409b832e13b416a4097832e154c0d0847318521494477843d088a16045ca402985860f140cb813b189e00a4273882680530e1c20c82c3078a065c09d8c4f058a220c0148097185223bc2768311104a338c06a8bdf1776218409187fe812f00a41e282c51106025c04d83870586065c09d8c4f034202f42ee85d90baa13b410181991a661afc5ed86b30b3e25942a84199834222540cb83c280530f1416288830586065c09d8c4f033202840148895034217742ec85d50787109c3ca8ac70fd6200a0ccc2c3078a065c627813b070e0b1444184d7012e0a8400580ff017a022401783c30bb21e7c4a98915141a066451e479f8f2a23c411089568f2b087c43643c3883220945d2854f08e633cc5ef83c300da176c33bcde513a5135e02a8183017a094c125814b005e21543ff8825024724bc0918213104104ee1508bf9058a09f409d8149070e135c6428c8f0281135e2318469174905263fd81411a5a118c09d854b0aa602a40c381490296027c3fe8524827733845c9813b0a962e9421d843d0a490f1667383c5189e0b1413e8c0b12da25cc33b8983038e25746798c730f3e32dc4c3884505e21e8a1e2c2c319ce313c1dfc2b10a4e1724183895912da25cc0aa81f7058a190434781c70cee257423d82530496215426b8988860f1e544ac897302d625e216acc2910e1080e2cc80130406158202cc5dd0baa13b427385430a8202e405d802705aa0234006806300ce01641df83b707f20f141834891960604e4442c02b016921ee4fe81a7144921ae4d180c5136521562ec85d510a921a63f9818d189e02e405a800d00120e6402c4803900626c242ac56117b52096412885490cb168c4bb485590aa269a413c5a310ca209c4b848658b4625a2413c19912a9091604e8244834322140d0481f831a313c40dc06f021d204e050810e806709fc384803314151e7e015817b0271191613e80d4874706a44f840338066220a0efc1df0336068c49341df90ca067443540339bc200cc15d827f04fa201c322881303be0e8c3cf8a77104e084c6e588aa8c8b201c15d8ae90c8a209c434881b103d21a64348a76904f201c53b882710d328641108916904f206c3cf46458c8a10fc699481f8336068c4928c6d1491206e40d819b146a0884525481b94ee088452588bf033a329c548481394ee280c10a82131b922862403c18f031a1ff621e8c028fbf0a7c37147dd9036226a1d1c59b18da28b40ce83a28f3f2494434819d194e25121d1ca6714ea085454841df8336068c51685d9149100ce13f827d123e1e7c0ef80330fba1ff40d283a28fbb0aec13f827d0fe626e21d1c033057609fc44c87dd114a1f7c495403383be09fc4038033018a1fcc51281a7134503160cc819d13a900ce40381df039209fc59285d90bba20444098a27018a247401983a31439201e0ef827f1ad6201c592878f8332069444e41df83be09f415d881f1371077e41381df0312207c056819e83bf21ec40f878f110e27f40ef8a58833f067c4d9488789761504591481f90f617542ee827f103d21ee52b8887117a26ca0d0c8a7034206ac4ca41a190f606844484887910e26cc4fe89038342295a443c27f0fe5209658488249007221c0cd89a08193002c0648b1e8feb200c0ce87f4904b26640ce89c2904335cc0ce8902902b031c66f412383322c240d3821f0246288a3eccacf102a1f62127c1a714ba093c49c46c19b461b044834817834e22b410888b4902b20540d388210422209240ac81704222052567cd15159e200c0d487f8959f08440d588209453035421349cf8b7e2ff4567491f84fe1c2413e80d5019e247a413c8270ded247e4968d91120e17640d3894a910709f438b482784fa1c5c138827f104e1c22403c27f105235ac402880712551ffe3ff88831242085c5144883843a084448f47ff934e33a447d47fd85761ffc3fe827f1106226449589ce833f27f40cf88a8903f207440f89d093e7295c45ec1ab1151) (ReplayFast.packedGroup 6 0x2c424181190ac6022c00a812b0caa12a40be8d9b01aa160404f855501060abc6358054810731f4532406799ce003600a806704fa00cc00680831936025c4ac89751b362dfc4c6822311ed025e0198abc811b275c4e3821914fd020e0338883001a09f40308015011a17646cd892f010620941098096811b019c13e80d50119026e0a687e9016902360338883001a09f403080150136109c0468206813706842ee809a811b08142df801100162eec04640838c8a019a006c06704fa003409c8dd70056020a006c067001a00ac01a8083806623dc42280ef12f10036033827d181632dc00680150066050469684630a96154c0418041015200cc6ab803312e5020e05a8ac516650036033827d002a00c45818c85194e118c2a5855318d202bc046800d182e2cca033c01500ce31a409180830062058c64f813d058a02c4056815e82c734b465785e082bf00c42a8808d030e003460b4007800e0034046414991da072c50a81d711bd04ee6ce8a3e81b3006c420406781060b1408c8c97002a0afc06c80670b3608a42f08bc1092a2f6c31782ae80cf036415f8083058a046464b8061002a048c68b8031092a2f7c5b5808d00ce04ec2f082390a822f6c2ae8c05055d04ee60484df09960aba091c70900c203ae0688a4681b3020c3848c9700c2333c64280430a82048c52340d18276285a05fcd13017e27f44f181d9149902fe05f89ed0392277205fc1c7039e286a04fca0f11d6076c4f3408380c21c24031ca171a82291a030c0bf023e1d04030806309be063a030c0bf00c2018c00a85e10ac6020c1b0839307320e1c058809f1102265c2a5848301a203642e085e507f6108c3498695091e1a2c07585a916d235f40af82c902921d720afc71d16b61daa0a4cb6905ea1d845ad871a81d71cbc39682f50e6103662f0846d088e1254651813c81a311142b88ca3195d020e031854f0aa630c423f80b71a22020a05fc0610589027e38589910e190186019827d00c6313c04f899f00c2153c2a583931a22276405a409f80c6220c00a827d045a28a42ec809f04e6097c13887330dea129c05f409f80c600cc13e8883002a08b451485d9013e0e4c384896f01a2270c49c81a5170e22d2068c06300661c240d38952817f152c1a38184813f153c61881930171020e440870880f717ac3db4063802a09fc1628119057e13bc2f082af0ae6018c0d7846d010606545b3800d0012301460b8513181201ec09f806d0a8a061a041c27f09de1784236850f19a6153c2a58c0502560e6423a406384fe13bc65a8abb0162143c2a740298a9e11cc2a9401d816235d4239854e802b00540148033003a1c242778cb5037e020c0588628803b00540148033032e007444087f31b7101563d487ab05ea1e9a00ec02900aa007406a8033032e02fc00a84cd09da2c944cd8075014602c403185bf0ada178c5e2890107c60d6c3d483290f55018e2768197164a266c3f8811900c6137c27380d117b612442c985af076a17442eb862a803b33145ad801d17b5015605f80550051018e0cb83e707e20fac1fb816913a2266c031809f01fd034627684df164a266c05186b306ba111a05fc0bf005100560148015017f047c3a040158052005405f8b5b00ab00cc15f828b02322fe402a40bf805200cc00a82bf0516331464f8119023e2fe426f8447003a1d0402ac7450e922afc371401d8aea036200ac0290066015427785e108da00546ba8083010e04fc253846d027e05f46698ae30d7e29c412d401580520154277807b0066178408f81c3003a18f469d8d2b0966001c004800b002a01b4055839915d602fc291854a817f00cc27781c3032e0ac429385c90a8a065422084b502a202fc07580d10292057c02e883302ca222a0afc8d502ca20e20a4c8e300ba2282068c14901a220ec0b088d6829305d40af883100ba20da075c7010f2d034602e885c817f02fc07580d103ee1904347819910b903ae06880eb107e058448540eb82ea057c41e40d181d6248205fc0bf029203ac51c80d11141052642f885d01a205d40af884e81a3060c30e860514da136a05fc797017e052451940bf83ee190430b807710b901ee0598d9f0aa5007611f80290066015427781c300e22e840aa85e1032e2fe4158852700da02ac1cc838715f603442a5817d094e03546698ae3032a016c0b181f70c7e190430b868f031621740cc801d00f6217c4748325017e084c42c81fb13d106660cc81d303a2233a0ccc90f121a2a64488418b8316060c42e418b919a242c0f1893a83070074536807a82c703ac47189df03c628ea0a4c923042628aa075c0d501d6242446581e3125103ae077885281a313142a28d3d0a4901b605b8cd70a9d01560148119023e00cc5fc8c0b048632dc4038055194e34b4004800b005603fc06880b702921c240198243100e01542738d2d01d62cec0158d37194e13b415f806d07c20f8c2eb8ce305f22f6c1ea85990ac2093412583551876048e091813b833622ea075c3f319c62f7a036c80701d601b40cd88b110ce03bc41a406d902201b42a88ccf024728540e989da81d728cc42980ef1245034626f84e709da00a401982bf070e151c18d818704a6092c0a58bdb17be0e7c2b085d707f21c2440c880d03361f6a02ac5e11b961c24021c8a3008601540cd88b880ab284c021c1a9033a)) (q (ReplayFast.packedGroup 6 0x1e6e307844d15121e666d787978c66285a34fc56d0d1f18dc30d8b130d19183e010832119020202249c1790d42183c67d804f1a0a2a3401e88ed171627aa163c2e70ae22a2c2348021058e2a1c18483210102186432f82cb08ae2a3c3198a17097e27fc0d88501092612a460489328c67071c4f581cb08f205f430fcb0111d915c601081a9064a15c457980808c2b22ec5238021139a21240b6869b087218dc0018d00875b008437a86150c32197c1d68a89089a0bb416543ad8a8236bc347416b939a1a6c0b58a728183017c3c98a8901820eb230ac6f501010d26059897c83ab05ec67e40c188e606045f440939176005c52389cd109205b422d8cb901010016543801702e6107c0d48453064a020430c86150c3a197c30f860512be290c544840f151a1a442a28ae7073a0d241a888ed007601740e58093142e07440ea89eb15062c54532800501822f8a0fdc94303f62732178c179039a285c25f82f1089a33ec34f86a30c6618442b68d99139a23b40d88b2083f733c4094820f03f636823c9c2ed0f251e560408af51b551e4e190844d19dd1e362338c4a88c30bcc1778a8908c22a123aec1cb0e0323b4051897c8deb0c8c1908a8b10e62a1235fc0ad12f90d2e1a587728d670c8c29a87688d5f02c44be468f875a285a346c0a911d919de57d8a848997132c476465b86a22b4232ac1d313d505ce0b98741023625f2328cd710eb10a4639c874905221ca2146c28d0e71191639c85eb852a1d2227ccd0f15110a36146872885431424310417382e617ac371874109f21914150839b184e0f941e885971a8a144c28787390e8e03745e58d9716f21c5a322c2a107061ce43a2873f01ba09dc1498b3c8c83073450b463f8ede1d941b187788c5f078450b46298dd20b2437342eb8e921d1439d8dbb07be0baa126c6ed0dde12143734173849a1d043148173150a1cf4315c2c90e7518a620583968c431e0c28587788c2f1dbc16487648b53071c0e581cd0b5117ee310873889f31e346b142a18e7218842fd424d8c52185c3a087470e861cf42678a8b049a18ac3a284f905421ca41358a7289f31d1427c87168c5713fc2f28a8a8c531b8c4be87390c2e048439e874301ba18a413b8747099e101c14986508c531d1c2678a8b0e8a09362c883d10499185e2f587390f2617ea2ffc4071b1117ee1568a828bd71d0408f897c8bcb1794388876909aa1e022f2c5e50e12134c3b645e589a231fa1d6c1cd15190d9e1b383ac8bc71ee42b287ba8bc3168c4bd45dd8b7624122dfc197136622a42df819e8baf084444f45c3823e339a2e0c9eb03a2071c0e988ed142e335c546459f8a0e0b64624425d8b3e09722dfcafd0356295a2d4ca8d163623b208bc0fd022d16661c984ed0a99164e0458d58832707fc0c9824b95fe03a41258189181e2dca1edc36b090a0f6a2bdcc0917b6177a1d4c5650751066627881cf0116066229ecaa10af62a921edc5070a7a1abc3398b6d07b516160d48d8c81070ac4041457d889632622bcc1a910f115ce0d989488ae30c9464a422b845615f2295c01b0a5515b622789928abb033c626455588e230da185cb19061514560e281bd09c60652082c1050d2113ee0e58a1683270a9c0c944f58aea0fb217bc3931401041617b810489cf037413686c889cb2de417c44df85221b6223bc47705c9136e5b282b307622efa0f8c27503e107ae13a81ea89af076c50b44cb83b627aa25ec4e511b908d611a8236894b13c41c98799096615342528af8875f2e4467b4395875e0e5217bc1d71ba9011e023825a85af0b5c17b4235978608d21bdc37b0b09011e1e6847d008d0c6e18d86c6893b16c458885b487532fac1d4449b8a120a542dd8bac8923142414a8bac88eb07bc35c44658952353a222c4f519f111060728b2e8833046c0b444118b9215ac693424b84b2092c0c442df91ca29144fa40e781ce0b7a1f8c52319ae206a1f6c5af0922126c5a58b890cb50fae5c48c5a878b0f9c08743c387a2317a1e0c7bf0fa21efc3e087bf06d61f321dfc4450a3d0e2e27b8bb6870f02746c1435d813a1f3a1aac39116690d4e2ba8a6e869f07bc2678bb2868f121453d43298822121416c868c86372db45af4307894e04ac49842d5959a1b1a161c4eb093a154a157cd5f054309ec692429f823e2142129c591049b119425e424b83fa336a121cb6d1a7d08b615082be8227044c2d142238b860d4a102c4c718b5080e6da84fa83f72bac54741d98b3a106c2de8d65180e07ec0ec85f882d305a42fd41fb8392253a0ecc4f10726022c2598343039e154c1f6831519120bf456b41cf872613c42598cc70aa507266b782811aca15c42bc85bd083613b420686d306a62ddc1e08b6715820c4c68c888d07f1066603681c08327127c52a8b770bfd063e2708db683170e4c2a641859092060e594806282eb0e2c6a1416987ee2cba0b2c3930ca9058e0428bd082bf0a7c6de413997ee27e2091c50903de2f8204fc2d9053e02441a7409788122ec2046c51506b9020e136806080cf336c05d406182e21e6c3d740558b1626d200ec08d14c226ec10f8a6a802b21f44d281a9136d0036006827f00c232a427781c3010e178400a8067023202c400e854f173a01546958c090a1e0aba02ac00d04fe018465484ef0386019c00e85e108da028c5ef8d75173a) (q (ReplayFast.packedGroup 6 0x10dc05589eb02c2051c2c2826314e502ae262847302fa36540ca40a5950e2a2c5238a8d1b56074c2be845113d62a24547817d1a7629cc0778942812706a425c8633151214cc4a04025863a06a40128a8d00c62a24299844b02f210dc0fb8d5d0911018e2a284730cb601164768a6308e6118c5fd817d06f212c2012cdad0afa114c2288a89150a2a3c01c82ff15a900165458019148e00140cb88fd08fe216c0318a8700060c74546804515e205540128a8908960bcc3d486a30cf60ddc62788ec80c7000c199862f008b2a14229885b00060c740228a8902f2343c4af8d7b0f51011668b802582fa1952002ca8b148e00945438535000a1c442a785530032011452340259516006442d8a4700060c741998a8508a600140128a890a6605e4687848b12bd00965238a8b004a2a34022cd1702fa27ac016c47f038e285a012c333150a114c18e8dad0d52197c0e9895f13d62a2423c817d1a2e06bc50b81cb0c3d006642d8a4700060c74415882d139a00640b6802d004a22ec4248093150a020423386190c6a15b46768cf11512116454780a500c62a3425d88750a8211cc2e880ab142e071c4f585a9110e29c45a4804505fa12b2055c82b1862211c5a34063839a018c50b40a5948e00944e681bd00c62a3423984450ab22dec532406383ae2b7c4764025948e27340b68019063a0cdc19c8a87150a116c17780250596065c03186630c2634143db402d90b6291c4e6816d0032000c18e8a8b034e049c31b861b005a020445d402d80060c745238a8b139a11540d3885b003205b409386390c0a00b4543853509b212d425c8abb142d00b6001831d148e2a2c4e68455034e216c00c816d024e18e43028dad151a001405288ed039611fc50b40058116000e0018005005a11a401580ab0182015c09e40c1805a000c0028a4703621e9c50b40ab825222ec0608a8701562a24016800315f61bd454282ed0eb50306001802d005600142348a47025a150c09e80c1151904b6001802d000a291c0d8868c824b04f4060c17b0ca902ae0168a47000600146d78d111412285c0cb81bb150a22ec0558a870f360b9c1d680c081570494016ca47000600140558a87025222ec424812d005a2a12096c9cd003e0c8404086190c6a05aa094ca47000602844768005165213ea055c9cd148e000c05788bb1092007c05583050d3e2a22055c9cd0006001405788bb003e21245238873150a01de0b586370c362c4c01dc8ed014e25f2001c85b000600ec45d8077150e02ac0948c57061104a601d8077000a291c05b8129025a2c5c068412d80ee2a1c523800502522cac546853110b6000c01d88bb01560b1c3888d77150904a642d8003007622ec03b8a870156291c0cb82c718ae2a12055cafb150a0c84177875a80ef216c523803b1176000c002807705ce04945448179073227fc07580aa824b0014523854713fe1e5a03bc85b148e00ec45d8017000a000c2348afb150a04945448d0f089a124c30c80770a860bc45464077832e06c403b805f142d0496523800502e6107c2a389ff073a285c0e68a8d15960d440be84ca8077291c3ae8003948e216c4e6816d00760b9c09288bb109218540018a850c6e33ac0968cf0824b216c01d8a47000a060c17389cd02da00643268a85025233b4092812d88b22a3c2db8943043a29ca094c6370c221eaa01dc85b148e27340b6803b150e04b445d8849016e04a454482f30ada000c31b4129909222ec52389cd02da00640b981290eb61bec001870b06e60d9431b86430ebe027409281f7196a129c373876304de1d82094c00508ba05b400c817306de0da41ba82ef0dfa020438687670ed22a1430c861b09c613bc04e8495094e2e5c31a864318221db4374876b128604a40fb876f08021b52096c03b150e216c52389cd02da118437d818900762a1c42d846102e61d6c1b9875f148e00142a08a8d030600143dc870a8077216c52389cd0032001401d88bb109204b454487af0ad904b6002803b109222ec42d8a47139a05b400c845d0f5e1a6c5428c79172e002c0fd403b90b6291c4e6816d0f1a029454288ed007604b45448d0f089e065c21c412d948e13f40da84fa800b1afc45d8a8b148e06a40028a8706461acc386854f0052070c0e2812d126e335c5a342d183a223b2096c6bf11762a2c52381a9000a2a1c191870d038a1acc2a984630a9e216c05b801718e602044f5861902c2197c37e852b025a12a41688a84800b00141a4885a800b0d8435f88bb1516291c0d485ed000a0b9c2b88a8505fe2a240bc80ab81561e7c47640058d7e22ec54580050ced17b645d80171516291c0d489cd02da17b43d7c6370c362c4c47680ab815625f235fc6bf148e1ebc3aec9d90eba285a3d7c85b148e2a2c4e6801902da069c46c86370c221abc3d782e70f551c060e389ea8a87150c629464d82da10e401d8700889f2734227885b0076291c0b68019150a343c68284390c26018c3268cfb0c5f11fc54644fd88ba151c27e8c53097e18bc54647b9836a19023dbcb1711d91ebe54384610f57341438047a98a5220223d3c1cd151a1e8e0e581c711da27ac0bd8cf28007005c001479f802e2c4c2158d048007186c30880770006013a346ca170d1a07440e689eb03aa2a323cdca4711762a1c3cd819701d634444ff8a890aa21e4c618805d11d9) (ReplayFast.packedGroup 6 0x3e62d58c0501f2147a04bc025197a047c04b8738815f32f408f8738812f0d541e883bb076a32f408f8409071209dc0bc80af180a2e7c282828b012d03e60ec8d4a812f16f406e82b30d92193c07c83dd0e7619cc5d886d30e7e0d343a14081880a159404080dd187a1c9c5d3871881031b945d386f2804b0d541e8874506aa0ee41da8cbd02360e442048389012e00943a38565197a047c1c4839101020d541e887430e7e1cec1b584850a7905e665e80c182361b8a04bc74706aa0f4465e811b023e0e24060807e804b009418883190a360c040518d53067e3184233800b171203fc04b4081850e12cc57c81988037020405587d48033006c00c40a58ea61dcc3af8783014a1ed20b9c2730a0e05ca03fc07f0ea903b616c80ed0d1105ce2c4855d0ad20f5a03fc7590b7601fc3638b6d0c8a30820a5c6e51bba052a0b5c16b0f0905be0b1834082db1b7c13086e082d71c8c2ee8786824b04943a641618e461e14067841082af0a74394412585aa04920a5c6e50e9a1d6421684cf0bfe16ec3a7865106ce1b1a081c6e302061cf20a4c58b049103861ef828f01c1051e2838730820703740f7840705260d3c1ef8102825b1d2424d874282530c6c09241278a161af2092c4cf0bfd03be303877681c707d439d83db0e7d034668d86e281830ac437180af8bf60baa055c7570b7601fc36382430dc9029616c84130b1a30fc3c84093852e09b406784e707be136a040c2770f121bc406e8ca080ff10145c7407d8eca1d845d3876280f310142b2825680ef038c6d2406f82920b7a031c197032101761fc806f0a45016e1f383f4809f0f942f44017802e27aa022c705028a1cd201ec74b0e9a0d7c3a7403b8b8e261469a855f0472321201bc5170a26143c20d8b7716ce2e241cf89e4805b156c1f4402586f60ee41284023806200e41a2400180fa0004040401f833a2a0200dc5c5171233740a582a880330ee41dd8481190d001626c8af50009005e26b88ec800b017c0d1807e8007291c00180190036001400b8469005606c4618803a802f1e8c50b4003803606144e68a47005a2a240b78017150e006c001831d003d006600d8005148e2a3400c8197030a00ac23481248033291c5468641002e2a3400c80230aa2006c5438a470a6206c43884023803600143cc8a468033005c543801b148e000c18e89cd00322a240b7801f803e22ec19c89e115090066523802311da00645314023948e2a3432a80230009005e0128005148e00dc00b403b827a23b40bd8a62806f006c0128469000a00ac52381cd142e06c409240258036000c19b884911760cc45428021000a01dc523402382fe36ca00dc005148e000c18e8a8b0036008c544803d150e009445d81a9006e2a340ea89eb03a200ea01bc44b0afa1e5435580010c3601f2012ca470036001401b8a8b007a008c2a98a47151214cc00280a1004900f6523801b000a00f400bca8d03aa005a01eca8b0006001401180af1176291c0d48a89063a15f4355861b00060c7405488ed00ba01f201bc1d513d6071c50b81af08fd008e0118005000600dc6638340806f291c002801b0302118c0018037002f005c4f54037860a11e41c984b08047291c00d80051a2206bc50b81811a0e1c0200dca8b148e000c18e89cd034e00b4544801b1176007e00f86c50ad9006e4e68a47005a006c2a98a8b150e14d40d38023006e06fc3884037898a332423f4023948e2a240b78a870a6a069c22a8003063a2a346d5855508e21aa417382ed0c6a1a845428127091229cc01189bd006e250a016ca4700321702012ca8d150e000c4768d810695006e5458a47139a069c001831d0d5e22ec0e2801f003627ac00c8a890a6605bc2b68aef0c6e12dc25c861b151a285c03f805b0a05006e00f8a47034e00140ab868f024d00664b18004802f02a41684005948e000c18e885b003200140128197008a2a1c00d88bb01a212fc0168a8902f20bcc00b8b2111d9005e00b805d1b3210ac03c402d90b6000c5238019000a00940cb8045150e006c068802d13d6074c5468c3105a1006e18e83390f5a2a140aa82ef00362a2429b895f0cc21a8c2468a73137a03bc2cd89428037006c0aa817d14e627ac01e804f0c16183431d865d059610d422b8147151e08fc120820914c901160cb8003063a0cc419b8a851176034400d8045151a30c4476805d00f2186432f895f1512018c531404580060cdc45d8331150a0bc45448655005b11e40be8d9515f90096002801910b6291c001831d004a2a1c01688bb002e020430c861b0d42190c0228a8902f20bcc29b848d1aba07da022c019148e01143cb40638a8211cc25d8c7302fa2b2c1bc851e808b00140018019148e216c012802d00c615040d88c310089018e5238a8d0c8206c458b80b6805b216c0128a8700060ce40dd87ad150a0bbc01683090e1500b60be89eb03a600b4546402580060c741988337150a22ec00d80810c32197c4af8a89004a27ac0e98a8d00c61e5a012c54706622a1418e847902fa231425782e70596115c3198a8f142e12fc5bc8932800b006442d8a4700060c7454580051176005c0d480810c32187430d86a10c0a190c0498a17004a2a1c29a8437014a02ac544844b02f2203a055c8bb0352005c001831d0102187430286190d42180c30d86430126285c0128a870a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x24c080802502061d0a06dc2551af1030600d811f008e0f445f34047808e024c1cd801b0706025c3a387390e8a036c28285510a9e120c26680c1080e351469785b90516173c367865904ee0aca06dc73b170a1cfa060c41501821d2c39582e90c4d0306203873b01821ca407085ce81831b3434189c0808f1ce400d809302020a1c1cd82c3008e0aa41114047872e0f941f083cf00360e0c0498025082e167436585f90516351c0ff804701b6030408380910e7d0306573864f02e5024e00d80c10126102c218839b070a0a042508709012e00941d98d230e8501e603c85de8127024c060802507a2006c60d83c30b222b4c1f285f70a8a094c04b874717ea1d0a049c0c1012e006c0768cbf01261bc437786ed1ab61b9a049ccbf05f605a404987550eae1d4c6ad874a812710b407780930ec21dfc0938774812710b407782770126162c39440ef8f0a1e04077876281db030404b801b004a0e0c62880ed0de21bbc37586e70c52100c2b2830f06c6270417a835f0d02120c2828671064e13341cd854881db006c0b48b8108660f941f383bb077a17dc08783f1158a25b44ae81c712e5034661787770ec60d8c4bf40af8b7a102c5e683bb180a352c289850f198a15ea04fc53b0571024e315816680f308c40d0401b8e92009400d80d101ee0474091809f183604540768093070a01e43908ddb0e3d024e049801b05922d44012827b015e13fc2f2898081db0454012801b0126034407b811d0246027c56983fb18360d845a88781070a1ddc07685070bca0e9c13d80cf0e49027e60d836116a21d6c374876d0b760e1404f87668247047c049411d803633d404941158e7603de6ef809281a30344049801b01ee04546ef842d160e1d943bc87830c421af208ac3d11b9a1e2207bc0d1004a1f2a068c123012603dc00d83d11b9a047456983e7085a377c5ba804f01a21d8c39a81150eed048e07b801b01260f446e6802501a21f2207bc42d00362c1c049811d15a60f9c2908ddf16ea0f446e6802504f602bc07b84ff0bca30743af8509155903de3e487bd0b761ecc3e3859f0f8903462ee8716814b212c6a685528127006c01280a5081630b41cb80930eb21dbc379876501ee020439340938e72006c0528597070a0f44616840b179a0e5c01280f7012601fc14a8b61052a048c06885111baa051c3da41238dd21444397409387a200942ca85ad01aa009409180930e2d048e36f8629019e251a07bc01b014a2d442cb80b1185a2f5c14082ab05221c242058417105e230452681a903362a4c48d8a1a81a31bb437386eb0db21b82052c749014a006c3ab80d10ea6052c012812481a300943a68b0707361b9406e80d10e560e543a5812301ee1be2091c39b094e0be42c78c7681ef099c02686a5191a03da08dc30f05b20d8c343866d064d03461e88c630df2034438c827116a903462ca8c9d19ee16c42da874b0ac6120c1648d51009a0bd4340874f0cd60b5c18b40a581a20294096812281a3029400d83d1004a034408d804f16c61ca208dc3d1179a0fec2ca8c63193a16c42b1811b166e1b3436786830cb204a414b8173856605ae13a86f68253354437341238f02048c378411b8ec61bc43828d5101ba09d402686090d0903463b686e90b760a5c5b1872f0b2a10142d88563166e1b1c3678ae71baa196465681d70569029600d83d1082e10b46d4811b160e10bc1f083e701a202942ca80e9021e0f3404c8476814b10b405287770ec61e0426f8734814b10b409480a481db1ddc3b18781185e141c05540d180362c1c012812d0ed902be638884b0b5d01e6203807880ff098c1368714809f16ec3a3401b804a013c00d807e81570b6435b407f80fe05aa040c403019e0b2459f83c680ff102c1cb87610e461dac06a80cf0592251c6388c57059a0b3c4a68907087e002c10c820b126901e6164856b17d60e9200dc01b004a01e401988830ad2102c56c8bab11e601fc3b787650d761e0a03fc58918321da40b9876680f301e400d804f004a15fc03f80d10f1101fe6ef8589015601fa03cc01b009e00942bf8ddf085a01e43b787890eca18fc2b28d5b154a0e6c3c14079809e006c0128589085a377c03f840500f101fe057876c8037013c012807f0036102c1cb808081c7176452b408181021f2c5e7872681031624040874d18321c62040c58904ee020407180dd1a39038e36f8ba90dcd020668d86e88037013c03f8081003503462b280d080ff013c01282851b522f7403f87cb0e4e1d945ea878280ff1ce42c4873d056e3064390404f8e8a009403f804f04fa1d1c6ef8749015715942028b370d8e1b345b68683074a34fc314404f81c6172403f804f01561d62071c07f00361ce43a4840b072e1b8c14b82ea80ff038c202807f004a377c216807980f21d242b28b370d9a1a0c4e0873a80f315943b7875b0ece104c2c483a900f203b459b407f81c6013c03f40e381c609f43a340e3812e1d1c1408709081600946d4811b085a2f74218836101c61e0c3b287790806185c2698d6081c736a4216873901c61d0a0bcc8f71bb2263207cc27d0f09034606a8d1f129902be60c8724812f009439e404f974e1d22012c02506aa0f443a24025812e00941aa83d1077a0eec65e811b023e0e4414184f701160d04027834307160c4c2358581088603e405780d10e91) (ReplayFast.packedGroup 6 0x16405240ab81021ce408c8961133a0a2c13d85bb08022d346688dbf0ac61e840558d88817f35ac4f98bd8815f067c3c788288157065c17c85af168602ac15d80bf189e045c0c64059832e046405585a3015e04344cb8c3b00b2234a057c197022502ae0cb80aa8103025c04087468157207c2d140818e86024c2dd808109221ce2040c40104f6020438440a58cf2362204fc5e31699024e00c8748810313446df8d88808f09e45da4019812e011c0408093013e0ac4003812112f205ac2538018813f011c049874708021d0c371829308e9024e02382b1050e02042c880470e8e1004212869d0cb207ac37b812b013e0a9c07481391a620974621824b0e8607f411385b30906128c0f789fb01561cec29f8b89001213340498c40813f0ac41468b7d0e5102060408744808f027c39c8047014a02bc1f682a3044e036a057c739008e029413d809f0e121bdc5fb82bb0e52099c69440a58e72011c13d809f0e12025c3a3827b0dee03442828997015e029428c874309a207cc1018a56814b164413d800701820f042fc8d6709060292068c591000e17f462d8205057616e41f985a312a20d8406082db06ae0ee4170849c8183125c1e040af8e861d1c37b81f3015d02c61338bf2815f103c42687e680330be462f856f0aee2ddc00c40ab8d4e025400940198032316a052c87504f60aec05288650b4608bc42140a58576209a04fc097014a011c04f856301561d1c1fe8591084a1a4c5ae85cd0dc616e462a863081570294023809f0ac6164466187470b722d3204fc0a5008e16441e9809f05f216bc241849909461c243a383fd084a1a5c358873b0e860fac1ba84d103d214e2052c287013f09ec39c4097800e1d02040c00701021d02049c523038102063a38081012e168402380930dc5020661c869d0cb2025c2d080810e120994394827703d60a9c2ce82b90dee07bc09587430326310a04bc5a1008e1ce2049c4ab085102060cb8047050d01e613d8708808f011c15286e2808f1d1c00387410e8a30e4348869315ce191c5ae80470e5209ac14c8149147e07446564047800e1d0420082a30b3a17e42dc8b8e807b35fc61c40258b46262200dc197050d001e003801b004a039401e811f008e102c13f800d09422d4447983b30bbe334c28f843b1965011e01e811f000e006c0728025008e0f442c88cf518b6306c1c28cc114de16d42c18b4f077d011e2bf8ddf01ca304c17d80d5008e24f40b0825f0e65011e391871d0e2a1c9438d878b0aca162c6ad867d0e420e0c38f403d800e006c072802500f2102c1cb803d18b6165c2828385008e1d3438c80cf0e960e9c3a74047804a01e42058397007a30b4003801b01ca316c2828597070a0d8404080470dd21b9c46886ea81031c7438d871f08060b2463280a50cea13342478c470bbd011e39e80810e7500f639c801b007a01e420583971572001c01280ab00fe025c023871701260a3c04f404788160e5c55c807f012e10b405780b1008e1d12058c769179e1dfa057c7230e421c6c194871e8157102c1cb8ab908322ebc1458717013e1ba437786ed0dce09341b8860715420e1437540978f6a1cb41a3873281271bbc0b6824d14f500f603c840b072e001c00d80e5004a0e0c5c0839b179a165c1dd8c05173e1414145828309de177c2b1803d0126025c04fc6230e89025e38e871b06be1c7a049c6e90dce0d7c3754079800e0a12023c3470e75001e04b801b01260404003804708162d4413e828109422b642188709015e14141b0838500f2134c04f80a50e9e10a43ba40a58592100c055409f8e9610a43b040798f861dfa023c097000e32fc023801b00f20f0c2418c1b070a2b4c1f28c5b0a0a027c2c883d1004a16b4129874318ea1cea04fc7810ec61ddc16c8c650cca2f2203cc047000e32fc04b80790e8a1d0c6ad873a80f3025c003809f08060094023827b0bca13fc65f801b01f21e043b18c2f06e2121403c86670eed01e61b888f3070a0f9403c8a97169e2b9204fc0070f861d12023c007197e025c00d802507060e6c04f843308620eec1f285f70a0a143c289804704f6304c4cb80a501a202c42a980c10e262f1c5c2870e818313540608b8311ea344441340c1817a34440d040b18a0a21d428084691262053c0ac87030df62e1437f4047800e011c04fc01b15a60f0c60d83e50a8a316a003c0930202025c00d80250182102c13e82810e120e5c1a980af1572001c3a987550e96134c2018371090a0b2403c83850cce1d3a03cc48506e22a5454f400780360304205839706a6024c080827d015e2ae41408709012e001c03c8361070a1d0c26981f5013e1414602858701ba295c2ec80b081bb10543ba876108060374164811a816307d409d409f8e8a038c6ce809e80f304046658ab2800f009400d80930202030413e80af05021c242de840b135a351400380b1070a0ecc03c4007818209f414080250036024c08080af0b7a35145d7840b072e0d4c55c80070a32146c5a085d918a6038423480ad1706062411d815b0ded03860608ab30772001c18c827d05021c24012801b0126040405785bd1a8a314c23481e70b7d001e0608ab3077a006c2de8d4505021674205839706a60094049810104fa02bc55c80970766177c113823118e2096c23d831f015a001c0c481508183047c06087390e8e)) (q (ReplayFast.packedGroup 6 0x1d142b28401156a1a44349869516da2d7434587490b76162461a887f0b961694282873d099a120c0c5404d80f6049c20080e1193a0a2c3a48dbf16de2ad42dd83b10d222b9c5b685f10a0a047437b81e50dc61cec0948107009a023c0f18857011a34244f1407b8b9204ea035c06b0619015660583931aaa154c24f8c84807b068c4fe402f80aa1d04017803d00f500be0498401005e01ec00c809101c20a2c04d82af193a03bc04385a70e922ad416985bb1b7e2dbc34886930d2a0ec45b6848f0cd218942f88505023a1bdc05886290dd21b9c5278a791afa0dbc026817701e102c655a869115ce041c39d873d03ae322a04dc07b00321ca404d80dd0e91026e017807b00320244162859116e21cec05886f702560c1c25381890a26340a048c091012700bc0068746812302443a280930fbe30aa049c2af0e91024603d8019057e0a2c39487451872024c34a407b80f200bc006813880f31d0402ac11f01c500be03c85c30e8201e413f802f045a011e5fc807a805f011c03c802f13ee1b8a017c02f0dba1ca2023c079008e04646734047805e036c080402f81b601e40178055008e27dc3794047808e01e413f8da70dde15d45ad8b9918ba04945e540558e4e369c36f402f821a1d24023807904fe07741458ab50d222b9c6568745012215d45ad8b9918ba1cfc01784f318f62c12023c07904fe011c11686e301362afc02a409b80aa01e413f8047045a1f7a03dc3fd01f1015603c8123008f1d0c02a807904fe0434089807b1b9e0a2c5c68c150dae1b6c345869917ca011c1b6840e808f011c39e8d6d0b561bfa02ac07904fe0434089807b1b9e0a2c39b878304d6026c3b78be506e61a4434a86470d1603941ff8055090e35240a184830e0e34e43b2409b80f235b4045809a80f701ec3a44113821a01e40ee828b156a1a540498728821b036c38b41018e2a1b7436f40db841e01e406a827f184901ee3718157157d01e603c80db135601ea06dc10d027501ee03c87470802043403d81190e921ca42dd8101022a044c37b838d01b5045620087490e861ca439d85bb0b1a044c59c407b80f601e604b807880f701ec086c0790032357c03c8019021a046c38b872904be25e2086c079000e045403c809f80321c5a03ccdd100f1026e08c809b013d036e2c686d10e860dcc39e409f8e6e1e0c09a870680f30b1408f874100f204ea03dc07b025901e604f82bf0546164403c81170e522ad4349848f0e86043409583d30e76036c39e4079858a047c3a0813b022e027c1fe82bf05462ad4349848f0e8601e4086872880f30afc045812b005e04dc03c856f00220832086c10d0ded045e162811f0e82035455a8693091e045c6128724827703e4200874681f31b8c212869101f21d2209cc1270e8d04de25e81c4825b04b43a34135828a07b44ad412d8e92334439441298dc6361c39f412787fa1c5c6e3842481f3057c3a1409f8e8a027c08f8851024d027e3a0809f057e0a2c09480f8813f049c14f87450e820afc1518127013e1cd409686f0813f027c394412d8532024c316869507b2300204fcc390802027c37b82690e85049e38b8745024e0afc14582c5023e04b43c486f1157e1dea096c2bf05160b1408f8741025330ac3a44127858a047c6af8114824b00bc2798b4482472fe43a4411d894e0be4361854a81d309cc5f740dd999a0afa06dcd5101d21ad2058c0df016100be09580dd01b622cc3d88b53005e2b744e240db81ba031c06d409f8d2a1a2c39487450b16027c55b411b80320aec4fc4117988a1c5a08ac7410e8a1ca42b38746821b05140f6810c810f00640048135010e1452080c74902021ca2086c10d13c5044e14d8748821b1ab4686814d13fa29640f088e6820b0d641ad82e11661040e3c486f10dba1cd2080c6a50536192c60f40f98f0a1e246e086f081ef297c4ba40f381a20af2036c01909e2022c25983930aa600a40e180f3060601b2079c019161903be00c843d026e13ac66440ed937a29ca04fc563013d03a62b180cd01b9027e34a868b04d62f4c241809e80b306a402c40e584d60522071c0070589038600c82be81bb006411e40db803208da068c0190511030600c82828157006414240a580322c0a04fc019048d024e00c80f2810300640fc4079803208d202cc8630af100be00c8135047a00bc0de403d82320b1400cc0070e82016400c82810e1200f403c827d01020a340e481e70e7a0ffc35c408180b200641408709007a01e427a874503ce027a03cc01900b20a0438481e700b201e4040874480f300f400c8c6700b20a041fe84250d3a196438481f10ded00f600c827d00b200f4146828118de01e201ec007003209f401e812100320a0402c8c6f12e500f601e8092813f09dc5de409380320a0402c8c6f0bd601e603c82b4810317ac15a866f0e9101e632b86991569016600c827d0e7100f65f680198e8e025c0498019007a1b8c14b8d0b08020414212403d807a01e439c403d8032020420086e3084a1a443498b5d1b12133426a873d0726153c28285f28033024c02c8081003216ec20087450b1230e401e86910d2a13345b6868b186a202c6554019880216ec02c808100322ad434886930d3a2db45ae86591b1213342f585f1079607ac282873f0dee129c5704059815616ec04f827b0b76100426487a5156a) (q (ReplayFast.packedGroup 6 0x2b6c197833909f213941c0807d0e71010602189cb0081007e1718a1114822b6c00f40178026006c02189cb002d011e04280fd00e500fe01f816280730e4c05c80850071010e0098043010a03046d8806e80870e4c00980b7021a1542018c031005602da01cc07700cd00a60098029010a022408880391b62006c0374039805200e40448111010a143c0318041803623f201cc089010a004c1c9841d08d20cec01d832f0072144c5bb822317120e7c01b83f9001e042403340398076308c1c98039008229542a8404180260e4c01b800f00a2012462c806680730e4c0be85508053004c1c980b700520454016cd5501ea015c57c40298726004c05c8119003602dc0158043007605ec00d80168027025400980db024a00a4206802d0232006c19d80ea805b025400980db024a00a419d84690726021c05e40138052004c20680c1005a028c6aa804301ea2be40838174805b0e4c014840d002603042a781070bc1004e0918af908ca025404c81230072004c0148af908de01e4206863d0032011c021806d17e204dc2628b90805300a4016800b0076010409e812300f20c4c31e80191352010a020c029005a002c01d839301ba118c2a9403b88d2037406d402d872600a404c8163012a004c01c81230682040400c8095018500a604a8099072600b40148013007205ba014c02d072600a42a68463007605d400580e915f2048a01dc099012a00b406f8131002603ec20e83a100d6037c00c804301461782014c0cb005a027404a8099072600ec014801901be04cc09881070026010c05080550a4a111c5b38b891ade0804020856080ab125469e4029872600b4014802d072600ec02a80c9013a14942a982231b3e042c09d40cb805a059201dc0950132130c2608036805b025404c84ed005a129c01d81310026011c2d7403b812a036c09284ed072600ea016c09501b604942768393005a00ee6538117005600ea016c02d01960ce40518cb7071e0f52065c0950032036c061c12501d50106119822b019500b604a80db024a11a404c8393005a00dc1978041010f00ac074801901d5011e11983ab0195010604c802d012a036c2708063072613b40208037065e00ea020c09501b61384031839309da0cec01dc0bd0232006c0754037883a259c017c01302c600ea016c4e108d20fcc0168381196e12a42fa82dd171214946c5402d8726011c1f980db005e15040868495048a00b46118085012a02da017c0db08d20e4c02380e9003200bc6118085012a02dc0208c32805f036c2348393008e03a400c83f707e6107401b802d013a0914087811b005e03aa01bc393008e0fbc20e847d006d011e1f983e5006200ee01c833e806f0fdc1f983e5030e2be463089bf102500b60c782e5005900be00c8339006213842748541075e055419b8b3507de0cbc27680db0a4e028c0568cb7030e00dc23d818f0aae157c2ad803b01a6003c061896b02a60964145802f055a03b40438a851512036442d402f808e00bc3e94143915e21bc10d88c88283065c587406b832e01aa02ac19700a904f617b870880db01b4384403b832e00ea09dc5930e1104e62228708826f12943844135832e2e1a097c1cf0e1104b60cb89ce8257065c6e541298b561c22093c1970fe504960cb8afc824712cc384411f832e21da08ec1971815046e0cb84c6822f065c6964115832e2c92089c1970ee104360cb8d10820f065c6184103832e28c2080c19719c103e60cb859a81eb065c57840f3832e2bb2078c19715d103be0dc870881d3065c0a040e5836e1c22071c1b30e1103860d6870881bf04ac38440dd832e04f206dc4f10e1103460e08708819304bc38440c1832e0342045c197018101e604587088097006406a4045801a023a017c07901921d24022802f05161d1c0748716805f046401780f2808b032408c874900320b0402385890516013c2f786d70c92036c39a80e50096011206dc04f008e1ca414585890bde1b5c3458c0c81931d2406480db135e011c37040db9b821d22064c0470205012e06f86490c4a1a2c135804a817f00745bf8d9081570234055408382e2020c3ce4097902220740cd87e0811f023c0178019100e02fc01787090b46025a02cc0c901b6084c02c891281b70e8c44940c983be06740d18213113d02c63ee80c9042602c2064ca2f115a066c5024097817e025c4c440bf80660232058c1df1231005600a8a2f034a22b2047c08f005e220c068408f811e02c400c802f01922bac5c38d90811f025c04740b1812e00bc38480b1034200640178b870d8102c6058802f012e1c2406885db0ba6036c06e80bf0fe600bc38480cd802a033448340bf805e1c2406d8aed0ae61f6405f8b2681bb00bc57687f70ff22c9a06dc0db0ae6037407081ab0bae2282070ca2f042228e206ec1a5102d036e12787fe819b084c0ae40bf8fee20043eb40b1884e00bc00c86530319025e04b802f09fe00640588c6d181600cc2ec8178816300640178cbb008e081c27f88830bb2007204dc26d0cfd024e1f28cd8812328fc507819d14f9023e01780bf0e11023601780d08087010c0e187088103037c648404b810203945e980cd0286120c02580f4810f23b40858a82809b021418a8342808f013400689ab008d01363a3804d00f700bc384404d935601342e4802f01a23492026c07b009a) (ReplayFast.packedGroup 5 0x2ad434a862501021cac5ab850d1bc61d2c00786b50e990136067809e8097027c00c800702420354024c0cf11ed011e54e85331535010e1148d688083006440a4029809600a201dc01f01a100a604f8d910052117c00c8c92807309b41398754806b0084229832515ed005600a87fe801335ac01d81a903362a2c512809f00122abc0208035044a00e2020c1a9151600640048aaf013e066c51280e9087e364c534821514f900ee6b5803b1176006404f800911920104074843f1b2622bc10a88b68083027c01a8225028500fe2ed85d300e2017200ac0cd034a069c45a8211002900e6534821b129500de01b80608013030401c811f00120064095809f01f2176407889c9016100e601f84cd00720064095809f01f211b40788058807f047c004898f0072006409580f9013e01040d4803e8083040c04f403f915e084c437403b913a06744634039807217640604039823e00246d8801902561f7201bc20f04e2020a018cbb7026900be07b8978805b0bb4226860e80531b0404f401f815603bc04f85d90096364200bc3350655004e03f871904be1caa007c00f0e86004c28283870541004e007874311fe004c00b877d0eb207bc00f837f06220e043b2837514a1007e3a181ef1905005e014800f0e8623fc0098017005e00b43a8801f00621d3a00fc8ff0ea21d0c1bf809d1b020c441c0801f0e9601e41ba801b150d00c620085bb06da00c4211402d8052003c47f8741005a1d0a017c02f11fe1d02017c5bb0e8600b401780318d222db432285f0805f0fec1f1842117461d2c1b683810e9d00b66c28b5e8053003c3a188ff0026005c3bd87890eae142414a8ab50d222db402785f0803f148428e860106ba354c17081410271005e00f8129002e003c3a181ef0a420a8452c401f8026022c00140178e72004e00780130a4201ec3a182a103d22962009c119001e0dfc04e831106ba33540828077008e00bc1e483c4801f003c03c8013072604bc05b400f80260e4c00b84ed001e00b405b400f802e0e4c276804d002600c46118029015a00e4020846f001e00ec5ef400f802e010408e80191ade0e4c2768013006200e4196804d184600a4056840d001a00dc2f3800f15f200fc02980e702ea12a418584c5076e0424148801e80830e4c00b84ed002600c401c804d184600a4056840d06fa0cf40498313007e179c6b2801901d210ec23185250b3100fe0958c090077125402a85988073103407a80dd014a024c690401780260e4c00b811900ee02e405d803f00530e4c00980310072043c07a803b00b5005e009801700860e4c23d801b006200a449b80b70082138401d81170a82)))) (q (q (ReplayFast.packedGroup 4 0x34ac31e84490052017c01684b900420004002831e805b017c5538a9d0f262a8c002c0b30009008604f8a5b149e15ac01a40018972007c000861d0c0a13640168046800b25cc4c48987130612e42998021064a0012016c09f097214cc26e8aaa805300ac00c8015027e10ec31e80750046367c00389fd005202a447081d1126e2772014c007144228740168a1e802b001c0bd801513fa27740e888e1014e25b200ac17b002a278c0ed88e7014e25ca011c019022e002200ac1c702f6072c46d80a712b90046003886b018a240a004c0070012295c01e88a8800f004405580e1003e001c2de802318b600a42a580150e85008e00880ab008a0064003844100461074070809f0a46194c028803f084d001e008807b000e01c432280490e820044055801f01c6027c04d8cb107fe0d841a1873c8093004403d8738808b006406a8007002201ec0908049013d008e00880e10032366c02a401580a62aa4553852d14a50046045811501560064022840d0046049c6d88011002a2bac09685de802b027c00c86530029008e079811d00460d140328112808b01140554055813e006405f40538a5e295c294853314b1014604f8823100a085c3f6404f809e013400c80d5013e09b449f404f809a006406a809f009e1be4138893e809f012c003809f0ea2) (ReplayFast.packedGroup 3 0x88410a8011129629a400dc01b018e2b0c018401f813e00040728019194e04ac00e8221042a001c0ce891d0086281a000c0110002001c00c889d116e007c0158d9f1152071c447817b1a5616bc01b401f800222dc04f801911120874108886f115e031c47c40118002001c00c809f00f6004445b801f1112087c10e8211119221bc4f780c715d5007e008807b0056008a008c01100f600646538007015a009200ec007144e2abc0ce8a5a80230044002807a8023004400ac09f1b22010400e40118bb20232002c00710d6004443d4001800201d400380af000201d4003803a800301d400c802b1b3e008c00f8015027e)) (q (ReplayFast.packedGroup 2 0x2ac00880050bb20052008c0ab0066001c00c8ca700490006000801b015a0044013809f0032035c063802e80370044000809f015a3392008c001000e00640728ca7012200040728019194e04ac00e809f0442008400f80190002329c072812b0022027c496801b0205008604f800101ca0064653812b003a) (q (ReplayFast.packedGroup 1 0x27c01c8a36800b000403d804a8003022c0008007003202ac019800d011e001400480970fc602d405e80af0baa005c08b8069001603fc6d3800e800b) (ReplayFast.packedGroup 0 0x1804d000a000403d8019000e013c2208013146d001e00c800100f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17857 : (runProg 6 (evenMask 217) (s17857,get4 s17857 0) p17857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4145 u14 14) u29 29) u78 78) u93 93)
  have u81 := (R (R (R (R Z4146 u14 14) u29 29) u78 78) u93 93)
  have u33 := (R (R (R (R Z4147 u14 14) u29 29) u78 78) u93 93)
  have u97 := (R (R (R (R Z4148 u14 14) u29 29) u78 78) u93 93)
  have u42 := (R (R (R (R (R Z5142 u14 14) u29 29) u78 78) u93 93) u106 106)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u44 := (R u43 (R u42 (R u12 Z2246 12) 42) 43)
  have good : Claims4 f s17857 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6334,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1290,(R Z7579 u30 30),Z1290,Z1290⟩,(R u45 Z2332 45),Z3317⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z6937 u30 30),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1563,(R Z7772 u30 30),Z1563,Z1563⟩,Z2626,Z3712⟩,⟨⟨Z724,(R Z7193 u30 30),Z724,Z724⟩,Z1877,Z2785,(R (R Z5083 u14 14) u78 78)⟩,⟨⟨Z1031,(R Z7379 u16 16),Z1031,Z1031⟩,(R u72 Z2082 72),(R Z2996 u106 106),(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6520,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1323,(R (R Z7626 u64 64) u128 128),Z1323,Z1323⟩,(R (R Z2456 u44 44) u64 64),Z3432⟩,⟨⟨(R u72 Z380 72),(R (R Z6972 u88 88) u92 92),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1604,(R (R Z7836 u64 64) u128 128),Z1604,Z1604⟩,Z2668,Z3795⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z7228 u88 88) u92 92),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,Z1956,(R Z2837 u87 87),(R (R Z5123 u14 14) u78 78)⟩,⟨⟨Z1102,Z7421,Z1102,Z1102⟩,(R u109 (R u107 Z2141 107) 109),Z3052,(R (R Z5443 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6766 u16 16),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1362,(R (R Z7652 u30 30) u88 88),Z1362,Z1362⟩,(R u113 Z2511 113),Z3546⟩,⟨⟨(R u1 Z423 1),(R (R Z7015 u64 64) u128 128),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1674 u92 92) u128 128),(R u113 Z2718 113),Z3863⟩,⟨⟨(R Z934 u81 81),(R Z7263 u30 30),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1992,Z2867,(R (R (R (R Z5143 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨(R Z1144 u88 88),(R Z7448 u92 92),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u107 Z2233 107),(R u109 Z3139 109),(R (R Z5720 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6902,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1417,(R (R (R Z7696 u64 64) u92 92) u128 128),Z1417,Z1417⟩,(R u113 Z2551 113),Z3639⟩,⟨⟨(R u43 Z531 43),(R (R Z7106 u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u107 Z1827 107),Z2763,(R (R Z5061 u14 14) u78 78)⟩,⟨⟨Z995,(R (R Z7322 u16 16) u92 92),Z995,Z995⟩,Z2049,Z2942,(R (R Z5162 u14 14) u78 78)⟩,⟨⟨(R u23 Z1164 23),(R Z7507 u88 88),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 Z2314 109),(R Z3206 u128 128),(R (R Z6098 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6352,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1304 u81 81),(R Z7589 u92 92),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2357 109),Z3339⟩,⟨⟨(R u72 Z286 72),(R (R Z6945 u64 64) u128 128),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,Z2650,Z3718⟩,⟨⟨Z753,(R Z7203 u88 88),Z753,Z753⟩,Z1886,(R u23 Z2796 23),(R (R (R (R Z5091 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,Z2086,(R u43 Z3005 43),(R (R Z5192 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,(R (R Z7633 u88 88) u92 92),Z1341,Z1341⟩,Z2479,Z3439⟩,⟨⟨(R u72 Z386 72),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z7847 u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,Z2673,Z3813⟩,⟨⟨(R Z907 u17 17),(R Z7235 u88 88),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1967,Z2841,(R (R (R (R Z5127 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨Z1111,(R (R Z7425 u30 30) u88 88),Z1111,Z1111⟩,(R (R u42 (R Z2178 u41 41) 42) u44 44),(R Z3076 u44 44),(R (R Z5600 u29 29) u93 93)⟩⟩,⟨⟨⟨Z139,(R Z6781 u88 88),Z139,Z139⟩,⟨Z1385,(R Z7663 u88 88),Z1385,Z1385⟩,Z2522,Z3575⟩,⟨⟨(R u65 Z449 65),(R (R Z7036 u64 64) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u42 Z1742 42),(R u113 Z2726 113),Z3874⟩,⟨⟨Z970,Z7288,Z970,Z970⟩,Z1996,(R Z2887 u128 128),(R (R (R (R Z5147 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨(R u23 Z1150 23),(R Z7457 u30 30),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u107 Z2239 107),Z3158,(R (R Z5730 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6909,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1422,(R (R Z7729 u64 64) u128 128),Z1422,Z1422⟩,(R u113 Z2555 113),Z3654⟩,⟨⟨(R u107 Z557 107),(R Z7119 u30 30),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1841,Z2772,(R (R Z5065 u14 14) u78 78)⟩,⟨⟨Z999,(R Z7328 u16 16),Z999,Z999⟩,Z2054,(R u42 Z2962 42),(R (R Z5168 u14 14) u78 78)⟩,⟨⟨(R u23 Z1205 23),(R Z7532 u30 30),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u109 Z2320 109),(R Z3210 u128 128),Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6446 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1309,(R Z7597 u30 30),Z1309,Z1309⟩,(R u45 (R u43 Z2393 43) 45),Z3357⟩,⟨⟨(R u23 Z320 23),(R Z6959 u88 88),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1579,Z7813,Z1579,Z1579⟩,Z2659,Z3758⟩,⟨⟨Z773,Z7212,Z773,Z773⟩,(R u109 Z1918 109),Z2816,(R (R Z5098 u14 14) u78 78)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z7401 u92 92),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u72 Z2090 72),(R u107 Z3031 107),(R (R Z5265 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6717,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1351,(R (R (R Z7642 u64 64) u88 88) u128 128),Z1351,Z1351⟩,(R Z2485 u128 128),Z3467⟩,⟨⟨(R u72 Z394 72),(R (R Z6992 u30 30) u92 92),(R u72 Z394 72),(R u72 Z394 72)⟩,Z1625,Z2677,Z3829⟩,⟨⟨Z923,Z7244,Z923,Z923⟩,Z1981,Z2850,(R (R Z5131 u14 14) u78 78)⟩,⟨⟨Z1128,(R Z7432 u88 88),Z1128,Z1128⟩,(R u43 Z2224 43),(R (R Z3101 u92 92) u128 128),(R (R Z5653 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z6801,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1403,(R (R (R Z7677 u64 64) u88 88) u128 128),Z1403,Z1403⟩,(R u49 Z2527 49),Z3615⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z7055 u16 16),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R Z1780 u97 97),Z2749,Z3880⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z7295 u16 16) u88 88),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z2032,(R (R Z2891 u88 88) u128 128),(R (R Z5152 u14 14) u78 78)⟩,⟨⟨(R u23 Z1154 23),(R (R Z7467 u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u107 Z2274 107),Z3189,(R (R Z5743 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6917 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u12 Z1427 12),(R (R Z7739 u30 30) u92 92),(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u49 Z2576 49),Z3675⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z7173 u16 16),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1853,Z2776,(R (R Z5071 u14 14) u78 78)⟩,⟨⟨Z1004,(R (R Z7339 u16 16) u88 88),Z1004,Z1004⟩,Z2061,Z2979,(R (R Z5173 u14 14) u78 78)⟩,⟨⟨Z1212,(R Z7567 u88 88),Z1212,Z1212⟩,(R u109 Z2324 109),(R Z3235 u64 64),(R Z6244 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6460 u30 30) u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1316,Z7610,Z1316,Z1316⟩,(R u109 (R u107 Z2419 107) 109),Z3375⟩,⟨⟨(R u72 Z331 72),Z6963,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u23 Z1589 23),(R (R Z7822 u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,Z2663,Z3762⟩,⟨⟨(R u72 Z811 72),Z7223,(R u72 Z811 72),(R u72 Z811 72)⟩,(R u109 Z1931 109),Z2827,(R (R Z5117 u14 14) u78 78)⟩,⟨⟨Z1096,(R Z7413 u92 92),Z1096,Z1096⟩,(R u72 Z2094 72),(R u107 Z3041 107),Z5342⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6736 u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1356 u92 92),(R (R Z7648 u88 88) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2496 49),Z3496⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z7005 u30 30),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u49 Z2688 49),Z3858⟩,⟨⟨(R Z930 u81 81),(R Z7253 u92 92),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1988,Z2863,(R (R (R (R Z5138 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨Z1139,Z7442,Z1139,Z1139⟩,(R u107 Z2228 107),Z3105,(R (R Z5714 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z6849 u30 30),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1409 u92 92),(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2531 49),Z3619⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z7091,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,(R u43 Z1789 43),Z2757,Z3884⟩,⟨⟨Z991,(R (R (R Z7306 u16 16) u64 64) u128 128),Z991,Z991⟩,Z2044,(R u113 Z2928 113),(R (R Z5156 u14 14) u78 78)⟩,⟨⟨(R u23 Z1159 23),(R Z7491 u92 92),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u45 Z2301 45),Z3202,Z6044⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z6933,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u12 Z1433 12),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u12 Z1433 12),(R u12 Z1433 12)⟩,(R u113 Z2605 113),Z3686⟩,⟨⟨Z618,Z7189,Z618,Z618⟩,(R Z1862 u44 44),Z2781,(R (R Z5078 u14 14) u78 78)⟩,⟨⟨Z1008,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1008,Z1008⟩,Z2076,Z2990,(R (R Z5177 u14 14) u78 78)⟩,⟨⟨Z1254,(R Z7574 u88 88),Z1254,Z1254⟩,(R u109 Z2328 109),(R Z3260 u128 128),(R Z6304 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6336,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1296,Z7580,Z1296,Z1296⟩,(R u45 (R u42 Z2334 42) 45),Z3322⟩,⟨⟨(R u72 Z276 72),Z6938,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,Z2628,Z3713⟩,⟨⟨(R Z747 u16 16),Z7198,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1879,Z2786,(R (R Z5085 u14 14) u78 78)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,Z2083,(R Z2997 u106 106),(R (R Z5189 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6530 u64 64) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1327,Z7628,Z1327,Z1327⟩,(R (R Z2457 u16 16) u44 44),Z3433⟩,⟨⟨(R u72 Z381 72),(R (R Z6973 u30 30) u88 88),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1605,(R (R Z7839 u64 64) u128 128),Z1605,Z1605⟩,Z2669,Z3799⟩,⟨⟨Z883,(R (R Z7229 u30 30) u88 88),Z883,Z883⟩,Z1959,(R Z2838 u87 87),(R (R Z5124 u14 14) u78 78)⟩,⟨⟨Z1105,(R (R Z7422 u64 64) u128 128),Z1105,Z1105⟩,(R u42 Z2175 42),Z3067,(R (R Z5455 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6775 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1371,(R (R Z7656 u30 30) u88 88),Z1371,Z1371⟩,(R u113 Z2512 113),Z3550⟩,⟨⟨(R u65 Z434 65),(R (R Z7021 u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1676 u88 88) u92 92) u128 128),(R u113 Z2719 113),Z3866⟩,⟨⟨Z936,(R (R (R Z7264 u30 30) u64 64) u128 128),Z936,Z936⟩,Z1993,Z2869,(R (R (R (R Z5144 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨(R Z1145 u88 88),(R Z7449 u92 92),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u107 Z2234 107),(R u109 Z3143 109),(R (R Z5721 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6904,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u12 Z1419 12),(R Z7702 u30 30),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2552 113),Z3641⟩,⟨⟨(R u107 Z551 107),(R (R Z7108 u88 88) u92 92),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z1828 107),Z2764,(R (R (R (R Z5062 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨Z996,(R (R Z7323 u16 16) u30 30),Z996,Z996⟩,Z2050,Z2946,(R (R Z5163 u14 14) u78 78)⟩,⟨⟨(R u23 Z1167 23),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u109 Z2315 109),(R Z3207 u128 128),(R (R Z6100 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6404 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z7593 u92 92),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R u109 Z2358 109),Z3351⟩,⟨⟨(R u72 Z289 72),(R Z6947 u88 88),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1572,(R (R (R Z7793 u30 30) u64 64) u128 128),Z1572,Z1572⟩,Z2651,Z3719⟩,⟨⟨Z758,(R Z7205 u92 92),Z758,Z758⟩,Z1888,(R u23 Z2797 23),(R (R Z5093 u14 14) u78 78)⟩,⟨⟨Z1042,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1042,Z1042⟩,Z2087,(R u43 Z3009 43),Z5235⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1342,(R (R Z7634 u30 30) u88 88),Z1342,Z1342⟩,(R Z2482 u128 128),Z3460⟩,⟨⟨(R u72 Z388 72),Z6984,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1621 u93 93),(R (R Z7848 u64 64) u128 128),(R Z1621 u93 93),(R Z1621 u93 93)⟩,Z2674,Z3816⟩,⟨⟨Z920,(R Z7236 u88 88),Z920,Z920⟩,Z1972,Z2843,(R (R Z5128 u14 14) u78 78)⟩,⟨⟨Z1114,(R Z7426 u88 88),Z1114,Z1114⟩,(R u43 Z2221 43),(R (R Z3077 u44 44) u64 64),(R (R Z5601 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,Z6788,Z141,Z141⟩,⟨Z1397,(R Z7665 u88 88),Z1397,Z1397⟩,(R u49 Z2523 49),Z3579⟩,⟨⟨Z455,(R Z7041 u88 88),Z455,Z455⟩,(R Z1754 u33 33),Z2731,Z3875⟩,⟨⟨Z971,(R (R Z7289 u64 64) u128 128),Z971,Z971⟩,Z2006,(R (R Z2888 u88 88) u128 128),(R (R Z5148 u14 14) u78 78)⟩,⟨⟨(R u23 Z1151 23),(R Z7459 u30 30),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u107 Z2240 107),(R Z3179 u64 64),(R (R Z5731 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6913,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1423 12),(R (R Z7732 u64 64) u128 128),(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u113 Z2556 113),Z3656⟩,⟨⟨(R u107 Z558 107),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1847,Z2773,(R (R Z5066 u14 14) u78 78)⟩,⟨⟨Z1000,(R Z7330 u16 16),Z1000,Z1000⟩,Z2055,(R u42 Z2965 42),(R (R Z5169 u14 14) u78 78)⟩,⟨⟨(R u23 Z1206 23),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u109 Z2321 109),Z3211,Z6176⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z6448 u64 64) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1310,(R Z7601 u30 30),Z1310,Z1310⟩,(R u45 (R u43 Z2394 43) 45),Z3359⟩,⟨⟨(R Z322 u8 8),Z6960,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u23 Z1580 23),(R (R Z7814 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,Z2660,Z3759⟩,⟨⟨Z774,(R Z7215 u88 88),Z774,Z774⟩,(R u109 Z1924 109),Z2818,(R (R Z5099 u14 14) u78 78)⟩,⟨⟨(R (R Z1093 u81 81) u93 93),Z7406,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,(R u72 Z2091 72),(R u107 Z3033 107),(R (R Z5267 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6719 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1353,(R (R (R Z7643 u30 30) u88 88) u92 92),Z1353,Z1353⟩,(R Z2486 u128 128),Z3489⟩,⟨⟨(R u72 Z397 72),(R Z6993 u92 92),(R u72 Z397 72),(R u72 Z397 72)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2678,Z3830⟩,⟨⟨Z924,Z7246,Z924,Z924⟩,Z1982,Z2853,(R (R Z5135 u14 14) u78 78)⟩,⟨⟨Z1129,(R (R (R Z7433 u64 64) u88 88) u128 128),Z1129,Z1129⟩,(R (R u43 (R Z2225 u41 41) 43) u44 44),(R Z3102 u92 92),(R (R Z5655 u29 29) u93 93)⟩⟩,⟨⟨⟨Z177,(R (R Z6820 u30 30) u88 88),Z177,Z177⟩,⟨Z1404,(R (R (R Z7681 u64 64) u88 88) u128 128),Z1404,Z1404⟩,(R u49 Z2528 49),Z3616⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R (R Z1781 u97 97) u106 106),Z2750,Z3881⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z7297 u16 16) u92 92),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z2038,(R (R Z2892 u88 88) u128 128),(R (R Z5153 u14 14) u78 78)⟩,⟨⟨(R u23 Z1155 23),Z7484,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u107 Z2276 107),Z3191,(R (R Z5744 u29 29) u93 93)⟩⟩,⟨⟨⟨Z244,(R Z6919 u16 16),Z244,Z244⟩,⟨(R u12 Z1429 12),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u113 Z2602 113),Z3680⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z7175 u16 16),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z1856,Z2778,(R (R Z5072 u14 14) u78 78)⟩,⟨⟨Z1005,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z1005,Z1005⟩,Z2063,Z2983,(R (R Z5174 u14 14) u78 78)⟩,⟨⟨Z1214,(R (R Z7568 u88 88) u92 92),Z1214,Z1214⟩,(R u109 Z2325 109),(R Z3236 u64 64),(R (R Z6248 u16 16) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6484 u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1317,(R (R Z7611 u64 64) u128 128),Z1317,Z1317⟩,(R u109 (R u107 Z2420 107) 109),Z3378⟩,⟨⟨(R u72 Z333 72),Z6967,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u23 Z1590 23),(R (R Z7826 u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,Z2665,Z3763⟩,⟨⟨(R u72 Z812 72),Z7225,(R u72 Z812 72),(R u72 Z812 72)⟩,(R Z1939 u97 97),Z2830,(R (R Z5118 u14 14) u78 78)⟩,⟨⟨Z1098,(R Z7414 u30 30),Z1098,Z1098⟩,(R u72 Z2095 72),(R u107 Z3042 107),Z5349⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6738 u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1357 u92 92),(R (R Z7649 u88 88) u92 92),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2506 113),Z3498⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R (R Z7008 u30 30) u64 64) u128 128),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,Z1654,(R u113 Z2708 113),Z3859⟩,⟨⟨(R Z931 u81 81),(R Z7254 u92 92),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1989,(R Z2864 u64 64),(R (R (R (R Z5139 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨Z1140,(R (R Z7443 u64 64) u128 128),Z1140,Z1140⟩,(R u107 Z2229 107),(R u45 Z3108 45),(R (R Z5715 u29 29) u93 93)⟩⟩,⟨⟨⟨Z194,(R (R (R Z6855 u30 30) u64 64) u128 128),Z194,Z194⟩,⟨(R Z1410 u92 92),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2532 49),Z3620⟩,⟨⟨Z512,(R (R Z7094 u64 64) u128 128),Z512,Z512⟩,(R u107 Z1815 107),Z2758,Z3885⟩,⟨⟨Z992,(R Z7307 u16 16),Z992,Z992⟩,Z2046,(R u113 Z2930 113),(R (R Z5157 u14 14) u78 78)⟩,⟨⟨(R u23 Z1160 23),(R Z7492 u30 30),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u45 Z2309 45),Z3203,(R Z6068 u30 30)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z6934 u88 88),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1556,(R (R (R Z7762 u64 64) u92 92) u128 128),Z1556,Z1556⟩,(R u113 Z2614 113),Z3694⟩,⟨⟨(R u109 Z657 109),(R Z7190 u88 88),(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1863 u44 44),Z2782,(R (R Z5079 u14 14) u78 78)⟩,⟨⟨Z1018,(R (R Z7366 u16 16) u30 30),Z1018,Z1018⟩,Z2077,(R Z2993 u106 106),(R (R Z5185 u14 14) u78 78)⟩,⟨⟨(R Z1278 u17 17),(R Z7576 u88 88),(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2329,(R Z3261 u128 128),(R Z6316 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6346 u64 64) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1301 u81 81) u93 93),Z7584,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u45 (R u42 Z2335 42) 45),Z3328⟩,⟨⟨(R u72 Z277 72),Z6942,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,Z2645,Z3715⟩,⟨⟨(R Z748 u16 16),Z7200,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1882,Z2787,(R (R Z5086 u14 14) u78 78)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z7388 u16 16),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u72 Z2084 72),(R Z2998 u106 106),(R (R Z5190 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6556 u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1338,(R (R Z7629 u64 64) u128 128),Z1338,Z1338⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3434⟩,⟨⟨(R u72 Z383 72),(R Z6974 u88 88),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1608,(R (R Z7842 u64 64) u128 128),Z1608,Z1608⟩,Z2671,Z3800⟩,⟨⟨(R Z904 u17 17),(R Z7230 u88 88),(R Z904 u17 17),(R Z904 u17 17)⟩,Z1962,(R Z2839 u87 87),(R (R Z5125 u14 14) u78 78)⟩,⟨⟨Z1107,(R Z7423 u88 88),Z1107,Z1107⟩,(R (R u42 (R Z2176 u41 41) 42) u44 44),(R (R Z3073 u44 44) u64 64),(R (R Z5461 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1383,(R (R Z7657 u30 30) u88 88),Z1383,Z1383⟩,(R u113 Z2515 113),Z3553⟩,⟨⟨(R u65 Z437 65),(R (R Z7026 u64 64) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1677 u88 88) u92 92) u128 128),(R u113 Z2720 113),Z3868⟩,⟨⟨(R u23 Z941 23),Z7268,(R u23 Z941 23),(R u23 Z941 23)⟩,Z1994,Z2872,(R (R (R (R Z5145 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨(R Z1147 u88 88),(R Z7451 u92 92),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u107 Z2235 107),(R u109 Z3145 109),(R (R Z5725 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6905 u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1420,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1420,Z1420⟩,(R u113 Z2553 113),Z3652⟩,⟨⟨(R u107 Z554 107),(R (R Z7109 u30 30) u88 88),(R u107 Z554 107),(R u107 Z554 107)⟩,(R Z1833 u97 97),Z2770,(R (R Z5063 u14 14) u78 78)⟩,⟨⟨Z997,(R Z7325 u16 16),Z997,Z997⟩,Z2051,(R u42 Z2958 42),(R (R Z5164 u14 14) u78 78)⟩,⟨⟨(R u23 Z1202 23),(R Z7526 u92 92),(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u109 Z2316 109),(R Z3208 u128 128),Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6416 u30 30),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z7595 u92 92),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u109 Z2363 109),Z3352⟩,⟨⟨(R Z298 u78 78),Z6956,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1577 23),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u23 Z1577 23),(R u23 Z1577 23)⟩,Z2653,Z3722⟩,⟨⟨Z767,Z7208,Z767,Z767⟩,Z1889,(R u23 Z2807 23),(R (R Z5094 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,(R u72 Z2088 72),(R u43 Z3018 43),(R (R Z5247 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1343,(R Z7635 u88 88),Z1343,Z1343⟩,Z2483,Z3463⟩,⟨⟨(R u72 Z390 72),Z6988,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z7850 u64 64) u128 128),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,Z2675,Z3817⟩,⟨⟨Z921,(R (R (R Z7237 u64 64) u88 88) u128 128),Z921,Z921⟩,Z1976,Z2844,(R (R Z5129 u14 14) u78 78)⟩,⟨⟨Z1126,(R Z7429 u88 88),Z1126,Z1126⟩,(R u43 Z2222 43),(R Z3099 u128 128),(R (R Z5605 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z6794 u88 88),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1398,(R (R (R Z7666 u64 64) u88 88) u128 128),Z1398,Z1398⟩,(R u49 Z2525 49),Z3613⟩,⟨⟨Z459,(R Z7043 u92 92),Z459,Z459⟩,(R (R Z1778 u97 97) u106 106),Z2734,Z3878⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z7292 u64 64) u128 128),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,Z2017,(R Z2889 u88 88),(R (R Z5149 u14 14) u78 78)⟩,⟨⟨(R u23 Z1152 23),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u107 Z2241 107),(R (R Z3181 u30 30) u64 64),(R (R Z5733 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6915,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1425 12),(R (R Z7734 u30 30) u92 92),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2557 113),Z3671⟩,⟨⟨(R u12 Z568 12),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1849,Z2774,(R (R Z5069 u14 14) u78 78)⟩,⟨⟨Z1001,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1001,Z1001⟩,Z2057,Z2973,(R (R Z5170 u14 14) u78 78)⟩,⟨⟨(R u23 Z1208 23),(R (R Z7545 u64 64) u128 128),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u109 Z2322 109),(R Z3232 u64 64),(R (R Z6230 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6452 u88 88),Z35,Z35⟩,⟨Z1311,(R Z7602 u30 30),Z1311,Z1311⟩,(R u45 (R u43 Z2395 43) 45),Z3372⟩,⟨⟨(R u72 Z328 72),(R Z6961 u92 92),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u23 Z1581 23),Z7818,(R u23 Z1581 23),(R u23 Z1581 23)⟩,Z2661,Z3760⟩,⟨⟨Z775,(R Z7217 u92 92),Z775,Z775⟩,(R u109 Z1925 109),Z2819,(R (R Z5115 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R Z7411 u88 88),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,Z2092,(R u107 Z3035 107),(R (R Z5316 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6722 u30 30),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1354 u92 92),(R (R Z7644 u88 88) u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2490 49),Z3491⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z6997 u92 92),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2681,Z3831⟩,⟨⟨Z926,(R (R Z7247 u64 64) u128 128),Z926,Z926⟩,Z1983,Z2856,(R (R Z5136 u14 14) u78 78)⟩,⟨⟨Z1131,(R Z7434 u92 92),Z1131,Z1131⟩,(R u107 Z2226 107),(R (R Z3103 u92 92) u128 128),(R (R Z5659 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z6824 u88 88),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1407 u92 92),(R Z7683 u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2529 49),Z3617⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z7083 u88 88),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,(R (R Z1782 u97 97) u106 106),Z2754,Z3882⟩,⟨⟨Z989,(R Z7303 u16 16),Z989,Z989⟩,Z2041,(R u113 Z2921 113),(R (R Z5154 u14 14) u78 78)⟩,⟨⟨(R u23 Z1156 23),(R (R Z7485 u64 64) u128 128),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R (R Z2294 u76 76) u106 106),Z3193,Z5788⟩⟩,⟨⟨⟨Z247,(R (R Z6920 u16 16) u88 88),Z247,Z247⟩,⟨(R u12 Z1430 12),(R Z7744 u92 92),(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u113 Z2603 113),Z3682⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z7184 u16 16),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,(R Z1858 u44 44),Z2779,(R (R Z5076 u14 14) u78 78)⟩,⟨⟨Z1006,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1006,Z1006⟩,Z2066,Z2985,(R (R Z5175 u14 14) u78 78)⟩,⟨⟨Z1216,(R (R Z7569 u30 30) u88 88),Z1216,Z1216⟩,(R u109 Z2326 109),Z3237,Z6300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1321,(R (R Z7617 u64 64) u128 128),Z1321,Z1321⟩,(R u109 (R u107 Z2421 107) 109),Z3380⟩,⟨⟨(R u72 Z335 72),(R (R Z6970 u64 64) u128 128),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1591,(R (R Z7829 u64 64) u128 128),Z1591,Z1591⟩,Z2666,Z3764⟩,⟨⟨Z813,(R (R Z7226 u64 64) u128 128),Z813,Z813⟩,Z1943,(R Z2835 u87 87),(R (R Z5119 u14 14) u78 78)⟩,⟨⟨Z1099,Z7415,Z1099,Z1099⟩,Z2096,(R u107 Z3044 107),Z5379⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6750,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1359 u92 92),(R (R Z7650 u88 88) u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2507 113),Z3501⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z7012,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,(R (R Z1672 u88 88) u92 92),(R u113 Z2712 113),Z3860⟩,⟨⟨(R Z932 u81 81),(R Z7255 u92 92),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1990,(R Z2865 u64 64),(R (R (R (R Z5140 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨(R Z1142 u88 88),(R (R Z7444 u30 30) u92 92),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u107 Z2230 107),(R u109 Z3134 109),(R (R Z5717 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6887,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1411 u92 92),(R Z7693 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2549 113),Z3633⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z7097 u92 92),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,(R u107 Z1818 107),Z2759,Z3886⟩,⟨⟨Z993,(R (R (R Z7319 u16 16) u64 64) u128 128),Z993,Z993⟩,Z2047,(R u113 Z2934 113),(R (R Z5158 u14 14) u78 78)⟩,⟨⟨(R u23 Z1162 23),(R (R Z7500 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u45 Z2310 45),Z3204,Z6070⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z6935,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1558,(R (R (R Z7765 u64 64) u92 92) u128 128),Z1558,Z1558⟩,(R u113 Z2616 113),Z3707⟩,⟨⟨(R u109 Z659 109),Z7191,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1866,Z2783,(R (R Z5080 u14 14) u78 78)⟩,⟨⟨Z1019,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1019,Z1019⟩,Z2078,Z2994,(R (R Z5186 u14 14) u78 78)⟩,⟨⟨Z1283,(R (R (R Z7577 u64 64) u88 88) u128 128),Z1283,Z1283⟩,(R u45 (R u42 Z2330 42) 45),(R Z3262 u128 128),Z6318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6348 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z7587 u64 64) u128 128),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u45 Z2337 45),Z3337⟩,⟨⟨(R u72 Z285 72),Z6944,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,Z2646,Z3716⟩,⟨⟨(R Z749 u16 16),(R (R Z7201 u64 64) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1884,Z2795,(R (R Z5087 u14 14) u78 78)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u72 Z2085 72),Z2999,(R (R Z5191 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1340,(R (R Z7632 u64 64) u128 128),Z1340,Z1340⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3437⟩,⟨⟨(R u72 Z384 72),(R Z6978 u88 88),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1617,(R (R Z7845 u64 64) u128 128),Z1617,Z1617⟩,Z2672,Z3811⟩,⟨⟨(R Z906 u17 17),(R Z7234 u88 88),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1964,Z2840,(R (R Z5126 u14 14) u78 78)⟩,⟨⟨Z1108,(R (R Z7424 u88 88) u92 92),Z1108,Z1108⟩,(R (R u42 (R Z2177 u41 41) 42) u44 44),(R (R Z3075 u44 44) u64 64),(R (R Z5599 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6779,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1384,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z1384,Z1384⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3572⟩,⟨⟨(R u65 Z440 65),(R (R Z7033 u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1731,(R u113 Z2725 113),Z3873⟩,⟨⟨(R Z960 u17 17),(R (R Z7277 u64 64) u128 128),(R Z960 u17 17),(R Z960 u17 17)⟩,Z1995,Z2878,(R (R (R (R Z5146 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨(R u23 Z1149 23),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u107 Z2238 107),(R Z3153 u93 93),(R (R Z5728 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6908 u30 30),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u12 Z1421 12),Z7708,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u113 Z2554 113),Z3653⟩,⟨⟨(R u107 Z556 107),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1837,Z2771,(R (R Z5064 u14 14) u78 78)⟩,⟨⟨Z998,(R Z7327 u16 16),Z998,Z998⟩,Z2052,Z2959,(R (R Z5165 u14 14) u78 78)⟩,⟨⟨(R u23 Z1203 23),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u109 Z2317 109),Z3209,(R Z6124 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6440,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R (R (R Z7596 u64 64) u92 92) u128 128),Z1307,Z1307⟩,(R u45 (R u43 Z2383 43) 45),Z3353⟩,⟨⟨Z300,(R (R Z6958 u64 64) u128 128),Z300,Z300⟩,⟨Z1578,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1578,Z1578⟩,Z2654,Z3756⟩,⟨⟨Z772,Z7211,Z772,Z772⟩,(R u45 Z1892 45),Z2815,(R (R Z5095 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R Z7399 u88 88),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,Z2089,(R u107 Z3028 107),(R (R Z5258 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6626 u64 64) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1350,(R Z7639 u88 88),Z1350,Z1350⟩,(R Z2484 u128 128),Z3465⟩,⟨⟨(R u72 Z392 72),(R (R Z6991 u64 64) u128 128),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z7851 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2676,Z3826⟩,⟨⟨Z922,(R Z7238 u92 92),Z922,Z922⟩,Z1979,Z2847,(R (R Z5130 u14 14) u78 78)⟩,⟨⟨Z1127,(R Z7430 u88 88),Z1127,Z1127⟩,(R u43 Z2223 43),(R (R Z3100 u92 92) u128 128),Z5614⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6797 u30 30),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1399,(R (R (R Z7672 u64 64) u88 88) u128 128),Z1399,Z1399⟩,(R u49 Z2526 49),Z3614⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z7050,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,(R (R Z1779 u97 97) u106 106),Z2748,Z3879⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R Z7294 u16 16),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,Z2021,(R (R Z2890 u88 88) u128 128),(R (R Z5150 u14 14) u78 78)⟩,⟨⟨(R u23 Z1153 23),Z7464,(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u107 Z2273 107),(R (R Z3182 u30 30) u64 64),(R (R Z5734 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6916 u64 64) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1426,(R (R Z7737 u30 30) u92 92),Z1426,Z1426⟩,(R u113 Z2558 113),Z3672⟩,⟨⟨(R u12 Z579 12),Z7167,(R u12 Z579 12),(R u12 Z579 12)⟩,Z1850,Z2775,(R (R Z5070 u14 14) u78 78)⟩,⟨⟨Z1002,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1002,Z1002⟩,Z2060,Z2976,(R (R Z5171 u14 14) u78 78)⟩,⟨⟨(R u23 Z1210 23),Z7561,(R u23 Z1210 23),(R u23 Z1210 23)⟩,(R u109 Z2323 109),(R Z3234 u64 64),(R Z6236 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6456 u88 88) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1315,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1315,Z1315⟩,(R u109 (R u107 Z2409 107) 109),Z3373⟩,⟨⟨(R u72 Z330 72),(R Z6962 u30 30),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1582,Z7819,Z1582,Z1582⟩,Z2662,Z3761⟩,⟨⟨Z776,Z7219,Z776,Z776⟩,(R u109 Z1930 109),Z2821,(R (R (R (R Z5116 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨Z1095,Z7412,Z1095,Z1095⟩,(R u72 Z2093 72),(R u107 Z3037 107),(R (R Z5341 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6734,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1355 u92 92),(R (R Z7647 u88 88) u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2495 49),Z3495⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R Z7000 u64 64) u92 92) u128 128),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,(R (R Z1650 u16 16) u64 64),(R u49 Z2682 49),Z3854⟩,⟨⟨Z927,(R (R Z7248 u30 30) u92 92),Z927,Z927⟩,Z1985,Z2859,(R (R Z5137 u14 14) u78 78)⟩,⟨⟨Z1138,Z7440,Z1138,Z1138⟩,(R u107 Z2227 107),(R (R Z3104 u92 92) u128 128),(R (R Z5662 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1408 u92 92),(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2530 49),Z3618⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z7085 u92 92),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z1784,Z2756,Z3883⟩,⟨⟨Z990,(R Z7305 u16 16),Z990,Z990⟩,Z2043,(R u113 Z2924 113),(R (R Z5155 u14 14) u78 78)⟩,⟨⟨(R u23 Z1158 23),(R (R Z7488 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u45 Z2300 45),Z3201,Z6042⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z6928 u16 16),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u12 Z1432 12),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u113 Z2604 113),Z3684⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,(R Z1861 u44 44),Z2780,(R (R (R (R Z5077 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨Z1007,(R (R Z7358 u16 16) u92 92),Z1007,Z1007⟩,(R Z2072 u8 8),Z2987,(R (R Z5176 u14 14) u78 78)⟩,⟨⟨(R Z1227 u8 8),(R Z7570 u88 88),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u109 Z2327 109),(R Z3258 u128 128),(R Z6302 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1322,(R (R Z7622 u64 64) u128 128),Z1322,Z1322⟩,Z2435,Z3382⟩,⟨⟨(R Z352 u87 87),(R Z6971 u88 88),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1592 23),Z7833,(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2667,Z3794⟩,⟨⟨(R u72 Z823 72),(R Z7227 u88 88),(R u72 Z823 72),(R u72 Z823 72)⟩,Z1955,(R Z2836 u87 87),(R (R Z5120 u14 14) u78 78)⟩,⟨⟨Z1101,Z7419,Z1101,Z1101⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3045 107),(R (R Z5432 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6754 u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),Z1360,Z1360⟩,(R u113 Z2508 113),Z3545⟩,⟨⟨(R u1 Z414 1),Z7014,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1673 u88 88) u92 92) u128 128),(R u113 Z2714 113),Z3861⟩,⟨⟨(R Z933 u81 81),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1991,(R Z2866 u64 64),(R (R (R (R Z5141 u14 14) u29 29) u78 78) u93 93)⟩,⟨⟨(R Z1143 u88 88),(R Z7445 u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u107 Z2232 107),(R u109 Z3137 109),(R (R Z5718 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6898,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u12 Z1416 12),(R Z7695 u92 92),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2550 113),Z3635⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z7098 u30 30),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,(R u107 Z1819 107),Z2762,(R (R Z5060 u14 14) u78 78)⟩,⟨⟨Z994,(R (R Z7320 u16 16) u88 88),Z994,Z994⟩,Z2048,(R u113 Z2937 113),(R (R Z5161 u14 14) u78 78)⟩,⟨⟨(R u23 Z1163 23),(R (R Z7502 u88 88) u92 92),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u45 Z2311 45),(R Z3205 u128 128),Z6072⟩⟩,⟨⟨⟨(R Z272 u14 14),(R Z6936 u92 92),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1560,(R (R (R Z7768 u64 64) u92 92) u128 128),Z1560,Z1560⟩,(R u113 Z2617 113),Z3708⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z7192 u92 92),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z1875,Z2784,(R (R Z5081 u14 14) u78 78)⟩,⟨⟨Z1025,(R Z7377 u16 16),Z1025,Z1025⟩,(R u72 Z2079 72),(R Z2995 u106 106),(R (R Z5187 u14 14) u78 78)⟩,⟨⟨Z1284,(R Z7578 u92 92),Z1284,Z1284⟩,(R u45 Z2331 45),Z3263,Z6320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17857 ok17857)
