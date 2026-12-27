import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s33956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 57349) (lf 57349)) (node (lf 819747502366670982) (lf 9372026932528314974224) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485861384) (lf 927851479636213832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 9002812830075578630164) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325703) (lf 3539325) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125901) (lf 774711505487986718) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 1044957720237375526) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 127556503011396) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9346855575561) (lf 123158389325870) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852204083) (lf 927833887449923624) (lf 7852204083) (lf 7852204083)) (node (lf 974871) (lf 6567833598545164107784) (lf 974871) (lf 974871)) (node (lf 2023667) (lf 8707664934791293583398) (lf 2023667) (lf 2023667))) (node (node (lf 10330428896601853558792) (lf 711647909048991760) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12752142506) (lf 1144046258291196016) (lf 12752142506) (lf 12752142506)) (node (lf 778271) (lf 81373390077966) (lf 778271) (lf 778271)) (node (lf 17248952513) (lf 9003074058645175894072) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 8264898033328603856920) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769540) (lf 8855446074954330406990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 114360215797796) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379454317793297612932) (lf 954852740864573456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637904994319) (lf 1008900885134966814) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418129) (lf 1071984268823871592) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722499121) (lf 17181818990) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79724190736521) (lf 113262583898190) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 954855485617045544) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1153035862943596552) (lf 1777753) (lf 1777753)) (node (lf 17248985273) (lf 1153029268155433002) (lf 17248985273) (lf 17248985273))) (node (node (lf 972878684850667656) (lf 8855193839290336739344) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 123151745384494) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 17181032462) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 9003074071839315427408) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 954846689523777560) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 14966439950) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 129753781469226) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797105876965343236) (lf 107213927727134) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 8855256897381701435422) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 1152999579059339272) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419347177) (lf 9002812838871671652388) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 1008916280780783688) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 105565331488822) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777817) (lf 104463000387596) (lf 1777817) (lf 1777817)) (node (lf 17114816755) (lf 8707746005082144538672) (lf 17114816755) (lf 17114816755))) (node (node (lf 86441664369572064459407374) (lf 1143993478645399568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 8855337975369133785142) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8781532962685419290638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 1008911879848591384) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644899552838074382) (lf 15570985064) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307833233580) (lf 129754318340146) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 43433863667727) (lf 1008913530189774888) (lf 43433863667727) (lf 43433863667727)) (node (lf 106114751733905) (lf 8855392005370522796062) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726246480931749908) (lf 134149546344456) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395719213236274) (lf 8781587017975575740452) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691241495) (lf 1080987068958376032) (lf 3691241495) (lf 3691241495)) (node (lf 3825541145) (lf 927851485944463432) (lf 3825541145) (lf 3825541145)) (node (lf 2056403) (lf 8707655913298387664908) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 8707691962986127622194) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125905692598437) (lf 900799095412162576) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181639) (lf 1144024269400817736) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 114359142055956) (lf 16443547813) (lf 16443547813)) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 6715326495137909162008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035271) (lf 8265069196502723313736) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 9002893894868871446548) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739076749) (lf 7600815249972386922526) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523155985) (lf 1004403883784994864) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144046262788374734) (lf 129756331606096) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 44531361898505) (lf 107215270101046) (lf 44531361898505) (lf 44531361898505)) (node (lf 3422855189) (lf 1144006672784932904) (lf 3422855189) (lf 3422855189)) (node (lf 2023641) (lf 8560081958509419560968) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 9002839861568947552294) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988168) (lf 7822131135164449013776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564735) (lf 1008906378532012078) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 90169483231246) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 9002947964452679057476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3539279) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 105564660236312) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769480) (lf 9372026976508780085344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 134151425392676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1006739467) (lf 1144021517400522768) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 105563719843870) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 1099008065611399276) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 7674593222366639472676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114908697059465) (lf 116561320345684) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 9371900844932887904296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 1153052355618258952) (lf 6510288969) (lf 6510288969)) (node (lf 17248887001) (lf 1153055656434892842) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832279693) (lf 105564660170768) (lf 14832279693) (lf 14832279693)) (node (lf 1144019871287656606) (lf 1144030862041055278) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990885) (lf 8707601871202370748430) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 1153055658985029712) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 97318121808009) (lf 864791194214252568) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 140752454795278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 101166881374256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940491) (lf 900827138461597726) (lf 9731940491) (lf 9731940491)) (node (lf 62125695639569) (lf 927847086958428190) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898621072) (lf 90169080578056) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057660081) (lf 8560118002699601379364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704458261) (lf 116559171977292) (lf 5704458261) (lf 5704458261)) (node (lf 135801968418983) (lf 954863188104085558) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 130851279847436) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 8707800048277673082928) (lf 2056427) (lf 2056427))) (node (node (lf 122058542669966) (lf 7600878292670588829712) (lf 122058542669966) (lf 122058542669966)) (node (lf 97926681079912863791333380) (lf 1144014369366573110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 8781587005880947834894) (lf 7315693637) (lf 7315693637)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966160039970) (lf 9371846792941266337816) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 131405666967751) (lf 16376389748) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 107764488110136) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87420906365063) (lf 13087801516) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564863656) (lf 9372026940224896368670) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134704470204565) (lf 6789140484234552836104) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 8781713118765142343716) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 6198790635077291409424) (lf 12282175639) (lf 12282175639)) (node (lf 101717107875993) (lf 113261241024588) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 1153025967607234572) (lf 6510321749) (lf 6510321749)) (node (lf 140204578824383) (lf 1153035865762168882) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1026915284114751620) (lf 927820693310636048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 131954281152588) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 17181081620) (lf 7449944167) (lf 7449944167)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 8264852997332330070040) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 954876376337989708) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 1153055654958497812) (lf 16175145191) (lf 16175145191))) (node (node (lf 110512261111941) (lf 878285499884830736) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062944631225090188) (lf 9371702681051725103134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 1071972721602969648) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 129757942218856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44533509398541) (lf 1080963977066709046) (lf 44533509398541) (lf 44533509398541)) (node (lf 466965) (lf 900825489865244712) (lf 466965) (lf 466965)) (node (lf 1728663) (lf 8707664918298619166728) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 8560226090190170095654) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 756683905322778640) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216607263) (lf 12885524526) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585320401457348696) (lf 97866064740366) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178761) (lf 9003074065242245660740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 954857689203769368) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181279307) (lf 950356287525617672) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 101166210285606) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 878301993096364056) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1008893184392413214) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353743) (lf 7231754255613330292744) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363565) (lf 6789194542823244169252) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114910844559501) (lf 131954281570416) (lf 114910844559501) (lf 114910844559501)) (node (lf 101717107957927) (lf 100067101294638) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 6124958620587021942796) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913527000) (lf 7231952435987167510576) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1802380) (lf 1008900884195442704) (lf 1802380) (lf 1802380)) (node (lf 141300197695665) (lf 900825490804768822) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 6567833601843698991118) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 1153055660595642472) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 7822239225953552613400) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 14966620196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 127555160834096) (lf 7584194637) (lf 7584194637))) (node (node (lf 95117487743109) (lf 1080971123556745246) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369155862660497424) (lf 1144019869072605214) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1728707) (lf 97865662087176) (lf 1728707) (lf 1728707)) (node (lf 141303419117745) (lf 1153022670682914852) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268876933) (lf 131954482479180) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 109964049088584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007643) (lf 7231862344203410636812) (lf 1007643) (lf 1007643)) (node (lf 2089087) (lf 8707908134668730171440) (lf 2089087) (lf 2089087))) (node (node (lf 352291) (lf 9371765723749927010320) (lf 352291) (lf 352291)) (node (lf 125907571875973) (lf 8855446061760190873654) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 9003074035555431710734) (lf 15906709733) (lf 15906709733)) (lf 3162407))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234443) (lf 1080947480969445400) (lf 11611234443) (lf 11611234443)) (node (lf 113813078204559) (lf 950356289404665892) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 130854232637496) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113810124955783) (lf 131954482970736) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 94569274900520) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 8781388844198808289288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958549) (lf 9002776811174164250662) (lf 958549) (lf 958549))) (node (node (lf 12282224791) (lf 864774701002719248) (lf 12282224791) (lf 12282224791)) (node (lf 12953526441) (lf 139649520484428) (lf 12953526441) (lf 12953526441)) (node (lf 761941) (lf 9002947933666353479692) (lf 761941) (lf 761941)) (node (lf 9445881521099197104318) (lf 8707718987882426777656) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88858040197222780681601030) (lf 1143993478645645328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 1080977173152399438) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1153011674492731412) (lf 16577798375) (lf 16577798375)) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 756688303369289752) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 1080980466318344268) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 97867541135396) (lf 15638257833) (lf 15638257833))) (node (node (lf 110512261243017) (lf 107215269789712) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060971) (lf 900814494077878302) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843418185) (lf 950367285863284792) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 130857722298476) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 82209907429028706310520840) (lf 109964250579016) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 303125) (lf 1008911880922333224) (lf 303125) (lf 303125)) (node (lf 2023623) (lf 1153022668803866632) (lf 2023623) (lf 2023623)) (node (lf 17249001705) (lf 1153051258119880742) (lf 17249001705) (lf 17249001705))) (node (node (lf 828746454143238280) (lf 756683907336044560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114341567) (lf 131954281152558) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 127552879132686) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178765) (lf 8781695128555888640080) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335525) (lf 819738698689396760) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772246155) (lf 140751649439752) (lf 15772246155) (lf 15772246155)) (node (lf 16846266603) (lf 17181229094) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 927848735823216664) (lf 13624500363) (lf 13624500363)) (node (lf 91276186993368266130636814) (lf 7379517371482252951582) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085524113) (lf 6051171642093026263048) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 9002803831672416895012) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 936845489248256140) (lf 139651064529022) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015777091735) (lf 113261241024558) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843417) (lf 91268860657676) (lf 1843417) (lf 1843417)) (node (lf 1153056760108089528) (lf 9002839867066505691184) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10551960965571011592206) (lf 79169937850384) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922736) (lf 1008911881861857334) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925315) (lf 9002812826777043746830) (lf 1925315) (lf 1925315)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 900825488791502872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100949364644900102929465414) (lf 14161477688) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957302051044) (lf 17181311024) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1171471) (lf 107213658374184) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 1080950779504328734) (lf 132503030833321) (lf 132503030833321)) (node (lf 64327135043605) (lf 114358336749576) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 8707745998485074772004) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 954846693886673028) (lf 1144027568137027662) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1515577) (lf 123158188621920) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1153011673955860492) (lf 2056413) (lf 2056413)) (node (lf 14093884494345342271550) (lf 1153051258790969392) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1466531) (lf 954868683783176208) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 927851487286640712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 91269397528596) (lf 16443613413) (lf 16443613413)) (lf 3424553))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 9371900836136794882072) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191291231262545068174) (lf 140751649669156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 130854635290686) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927828394321764490) (lf 13087801390) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16308920467) (lf 1144008874627416104) (lf 16308920467) (lf 16308920467)) (node (lf 729111) (lf 8560036922513145774088) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 8560081975002093977638) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 8264825971336519286800) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819259563) (lf 1080980470345105492) (lf 12819259563) (lf 12819259563)) (node (lf 1810645) (lf 1153051256375050252) (lf 1810645) (lf 1810645)) (node (lf 17249067233) (lf 1153029269094957112) (lf 17249067233) (lf 17249067233))) (node (node (lf 88859811120685952352403462) (lf 8855391997673941401616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877828) (lf 1144030866470584404) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 8707655917696434176020) (lf 16040911047) (lf 16040911047)) (lf 3473719))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 1035927981128999074) (lf 6198817661073102192664) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455614661) (lf 954873077803089992) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1153019371074240532) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 756691601904173086) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 1062965521677123622) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 129755526299716) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 26939175854093) (lf 131954482479150) (lf 26939175854093) (lf 26939175854093)) (node (lf 417829) (lf 954855485616799784) (lf 417829) (lf 417829)) (node (lf 103367511432038938879508502) (lf 6789194527430081380360) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089207) (lf 7010591501604692099110) (lf 2089207) (lf 2089207))) (node (node (lf 10330573011789929414664) (lf 6715326490739862650896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16778772658) (lf 105565330522158) (lf 16778772658) (lf 16778772658)) (node (lf 1843423) (lf 6124985643284297842702) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 1153051259327840312) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3408207) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 9371702677753190219800) (lf 26940786647049) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 9371954909019137376334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241449) (lf 127554355527716) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454317793767399558) (lf 954870333050617872) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060943) (lf 1080958479173025822) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192777) (lf 140753059340392) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 17181868148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 97316511015053) (lf 113262583201859) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772796967) (lf 1008898681950797864) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 1153049057083326472) (lf 6510288981) (lf 6510288981)) (node (lf 16443580633) (lf 1153049059365027882) (lf 16443580633) (lf 16443580633))) (node (node (lf 972878684850651272) (lf 9371702673355143708688) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325175) (lf 139646433067054) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 6125057700878335901710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293455) (lf 1153051260938453072) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 1008889885857529880) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162573) (lf 950356287928270862) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 130853293113386) (lf 16040943787) (lf 16040943787))) (node (node (lf 1207006482650996746) (lf 107212987285534) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 26941189333009) (lf 9371765731446508404766) (lf 26941189333009) (lf 26941189333009)) (node (lf 1080978823360086160) (lf 81372987424776) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856721) (lf 1153019372147982372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 1080973874818842696) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 900819992575541302) (lf 105015642841239) (lf 105015642841239)) (node (lf 761931) (lf 114358605185036) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 9002893910262034235440) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014031999119) (lf 864791193677381648) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 954863182198439990) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9002893891570336563214) (lf 7315726437) (lf 7315726437)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 1080969473886650392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300615) (lf 15571083368) (lf 114912858300615) (lf 114912858300615)) (node (lf 131957302001836) (lf 134152364916786) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 81605370723237347941498886) (lf 100067102187574) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132504104607913) (lf 9371900839435329765406) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311307415701) (lf 17180983304) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846332147) (lf 9002947946860493013028) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 1144037463741677664) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 1008916279237279816) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056395) (lf 8781442889593360089100) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 8781478939281100046386) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 774711505958748292) (lf 7822320286348798918672) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503794375) (lf 113262583201868) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 127553281785876) (lf 15369543845) (lf 15369543845)) (lf 3260715)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 864778000074522648) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 8855365006862502707272) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 1153035863748902932) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110510650499205) (lf 3473791) (lf 110510650499205) (lf 110510650499205)) (node (lf 792728653582860428) (lf 7822176178857304195102) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 1044951123838697520) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788341966) (lf 130855843250256) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44533509398543) (lf 107214598144054) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852154917) (lf 864791195287994408) (lf 7852154917) (lf 7852154917)) (node (lf 1777815) (lf 9002803816279254106120) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 1153022670817132582) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560971784) (lf 8264852992934283558928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638307647519) (lf 1080963973643681838) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843297) (lf 91268994875406) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 900814493675225112) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 1004380791356112904) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638012073) (lf 17181212708) (lf 15638012073) (lf 15638012073))) (node (node (lf 2885787659) (lf 94568939978776) (lf 2885787659) (lf 2885787659)) (node (lf 34637770743823) (lf 900806791724908574) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573321) (lf 140753462091886) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 8560036937906308562980) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114910844559503) (lf 123158188548192) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407855638) (lf 8855446054063609479208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 1153055654153191432) (lf 6510288921) (lf 6510288921)) (node (lf 17248886969) (lf 6789203556619568693296) (lf 17248886969) (lf 17248886969))) (node (node (lf 1212556) (lf 900814493138354192) (lf 1212556) (lf 1212556)) (node (lf 106115691389105) (lf 1080987063388209198) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 8781388847497343172622) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 8781713156148537688168) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289445) (lf 7379517368183718068248) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344237589254090412032012) (lf 14161182740) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 104465416306736) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 107212987531294) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369121227842846736) (lf 954868684722700318) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 696403) (lf 91268592222216) (lf 696403) (lf 696403)) (node (lf 141303419314385) (lf 8707691955289546227748) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268876947) (lf 116561319460940) (lf 10268876947) (lf 10268876947)) (node (lf 135802505322663) (lf 1008906383632629814) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007699) (lf 134149814779916) (lf 1007699) (lf 1007699)) (node (lf 8255348845) (lf 8781587024572645507120) (lf 8255348845) (lf 8255348845))) (node (node (lf 999903581552427150) (lf 7822239221555506102288) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681115941660810297348) (lf 8265096208204882935862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1153035863346249742) (lf 7315693605) (lf 7315693605)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 927825091357147160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858267791) (lf 2097363) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 114361557975096) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113809185431687) (lf 13087637580) (lf 113809185431687) (lf 113809185431687)) (node (lf 1080969475564863632) (lf 94569274654760) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9003002018649834406084) (lf 7231862342004387381256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 9003074047650059616292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 774702708455309328) (lf 10671546515) (lf 10671546515)) (node (lf 12416639145) (lf 116559775957068) (lf 12416639145) (lf 12416639145)) (node (lf 6510321741) (lf 8707745985290935238668) (lf 6510321741) (lf 6510321741)) (node (lf 140204310388927) (lf 9003074055346641010738) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368103) (lf 954842291477512208) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 139650862661708) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 6567779561946705330196) (lf 7047274535) (lf 7047274535)) (lf 3457327)))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 8855148807692109463576) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 1008919572671742028) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 91270471270436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 92919001391241) (lf 878288798419763216) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062946280693858444) (lf 94568603566110) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412305) (lf 1098994319367241776) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946257) (lf 130857453863016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44533509398537) (lf 1080971125167358006) (lf 44533509398537) (lf 44533509398537)) (node (lf 958521) (lf 105564391178280) (lf 958521) (lf 958521)) (node (lf 1827015) (lf 1153019370268934152) (lf 1827015) (lf 1827015)) (node (lf 17249001717) (lf 9003056034351061729318) (lf 17249001717) (lf 17249001717))) (node (node (lf 101715094446217) (lf 6715371526736136437776) (lf 101715094446217) (lf 101715094446217)) (node (lf 1432213954964668462) (lf 113262583201838) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1585320401457348688) (lf 101164599672846) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211529) (lf 1153051260133146692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 1008900884732313624) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996939) (lf 1004399483054063624) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 114360350015526) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 105564056256536) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585063) (lf 1080950779504082974) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085573265) (lf 8707493781512778776584) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107217) (lf 7231916400593078714404) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844559497) (lf 131954281152579) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957911) (lf 12886310958) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777877) (lf 8781289767206029213708) (lf 1777877) (lf 1777877)) (node (lf 1153056760913526968) (lf 7674674293757002055728) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14765162636) (lf 1144008873016803344) (lf 14765162636) (lf 14765162636)) (node (lf 106115624272048) (lf 105565330702390) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892547) (lf 8707655914397899292686) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 9003083094431732973676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222793) (lf 8264961083723387158552) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695823) (lf 14161412144) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 129754184122416) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11611021453) (lf 1144003926154002462) (lf 11611021453) (lf 11611021453)) (node (lf 1369155862660448272) (lf 9371846796239801221150) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1990867) (lf 101164197019656) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014928) (lf 9002866882067200196644) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295441557) (lf 139651063988300) (lf 14295441557) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 12886310988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 8560027917512914272268) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 8781695110963702595632) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 900825488254631952) (lf 1351843) (lf 1351843)) (node (lf 1026937276696404162) (lf 9371954895824997842998) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443580645) (lf 1153051256509267982) (lf 16443580645) (lf 16443580645)) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 1143997876692156440) (lf 15772000427) (lf 15772000427)) (node (lf 131405532717199) (lf 1004399484933111844) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361574202983892762670) (lf 134152767569976) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 711647915559436422) (lf 139649520787582) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7717969971) (lf 954857690277511208) (lf 7717969971) (lf 7717969971)) (node (lf 9003002017000365523092) (lf 1153011673687425032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 6789194543922755797030) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159239) (lf 7379382255796850196496) (lf 12282159239) (lf 12282159239)) (node (lf 12953526425) (lf 1008919577772163150) (lf 12953526425) (lf 12953526425)) (node (lf 761933) (lf 1153035863212032012) (lf 761933) (lf 761933)) (node (lf 9445881518900173848766) (lf 8781505964177399201848) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88859811120685952419553314) (lf 8265069165716397735952) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 1144027567935701070) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1153014973027663892) (lf 15638257863) (lf 15638257863)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 864783497632743448) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 1144030862041055308) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145189) (lf 101166076067876) (lf 16175145189) (lf 16175145189))) (node (node (lf 6198790635083801870468) (lf 900827137522073616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637904994343) (lf 94568603811870) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388905489) (lf 140751649931332) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856716849) (lf 134156257230956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10035389090457605750796) (lf 12886237260) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 958501) (lf 1080969474960392232) (lf 958501) (lf 958501)) (node (lf 1630359) (lf 8707745983091911983112) (lf 1630359) (lf 1630359)) (node (lf 17249001657) (lf 9003083055948826001446) (lf 17249001657) (lf 17249001657))) (node (node (lf 972861642219094152) (lf 7600815242275805528080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372703) (lf 139650862661678) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564942040) (lf 129751902421006) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195149) (lf 9003056057440805912656) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 105563317190680) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053955576127045770) (lf 140752454746120) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726091) (lf 96768432144426) (lf 15906726091) (lf 15906726091))) (node (node (lf 909820592747806859) (lf 1008913529116033048) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 91277957880799342247591950) (lf 819741998700740638) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132505178546321) (lf 6493893499862860808200) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 1153018272636338212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 936845489248256136) (lf 109964249628744) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135802505339063) (lf 116559775957038) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272217) (lf 96766418878476) (lf 15101272217) (lf 15101272217)) (node (lf 1153055660596461752) (lf 1153022671488221232) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10551960982613777399830) (lf 954842291477266448) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441873584) (lf 1080969475899916342) (lf 140750441873584) (lf 140750441873584)) (node (lf 1925283) (lf 1153022669206519822) (lf 1925283) (lf 1925283)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 105563317436440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100948774286038799349235726) (lf 14966784056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152620) (lf 101167015591986) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 25840603766799) (lf 105564391890984) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751766673) (lf 1144001175227039774) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 127552476479496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464106941382832) (lf 8781532974780047196196) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1237015) (lf 1080980471888609364) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 131954281644144) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 7010510422517748121612) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 1153052358302613552) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 1008911879311720464) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 954873085050912840) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 97866467393556) (lf 15906676933) (lf 15906676933)) (lf 3506473))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577771) (lf 8855446045267516456984) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297806) (lf 140752454975524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 134153170223166) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927828394321764486) (lf 109964249595950) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1089971177395601554) (lf 819747494782418984) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778263) (lf 8707610875103090622472) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 9002803832771928522790) (lf 8523800691) (lf 8523800691))) (node (node (lf 31337759301653) (lf 8855121781696298680336) (lf 31337759301653) (lf 31337759301653)) (node (lf 16845889715) (lf 1144030865128407124) (lf 16845889715) (lf 16845889715)) (node (lf 794719) (lf 9003083041655174840332) (lf 794719) (lf 794719)) (node (lf 17249067201) (lf 8707800052675719594040) (lf 17249067201) (lf 17249067201))) (node (node (lf 100616656707719) (lf 9371900831738748370960) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 1080987068757049440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 9002803822876323872788) (lf 16040911015) (lf 16040911015)) (lf 3506487))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 1035920284480454790) (lf 774706007527112728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147973) (lf 1008916274136842312) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 9002839851673342902292) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 6715371534432717832222) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412365) (lf 950357389721616432) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 17181474884) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44531361898509) (lf 139651063988270) (lf 44531361898509) (lf 44531361898509)) (node (lf 417813) (lf 1008898681950552104) (lf 417813) (lf 417813)) (node (lf 1777875) (lf 7231916385199915925512) (lf 1777875) (lf 1777875)) (node (lf 2023655) (lf 8560118003799113007142) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028832560988180) (lf 864777999537651728) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16778772650) (lf 100060658843694) (lf 16778772650) (lf 16778772650)) (node (lf 1827023) (lf 8707529813608332689422) (lf 1827023) (lf 1827023)) (node (lf 1157564758318907584) (lf 7674728344649111994430) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 94568200912920) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560226109437932765320) (lf 8855446078252865290324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145161) (lf 129753378816036) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454317793767399556) (lf 1008913528579162128) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770743847) (lf 1144008873956327454) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750363153) (lf 140753059438696) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510992464) (lf 6494001601647080685604) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114908697059469) (lf 113262785462350) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930791) (lf 8265069178910537269288) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385289) (lf 9003074032256896827400) (lf 5973385289) (lf 5973385289)) (node (lf 16443580601) (lf 9003083058147849257002) (lf 16443580601) (lf 16443580601))) (node (node (lf 2080595987) (lf 94567664042000) (lf 2080595987) (lf 2080595987)) (node (lf 17114325151) (lf 1008919572671741998) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 7010501416418004992014) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 9003083079038570184784) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160359) (lf 1080947480969199640) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132458639373) (lf 1004417075643023374) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 17181261866) (lf 16846250155) (lf 16846250155))) (node (node (lf 1207006482449645572) (lf 105564056305694) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 62125695688745) (lf 900825489194156062) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898670224) (lf 6493920521460625080328) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856689) (lf 7010591500505180471332) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 945853788350218387) (lf 1144024269602144328) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802505322675) (lf 100067101474870) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007709) (lf 127552744914956) (lf 1007709) (lf 1007709)) (node (lf 2089211) (lf 1153029268558086192) (lf 2089211) (lf 2089211))) (node (node (lf 122056462221454) (lf 7379517363785671557136) (lf 122056462221454) (lf 122056462221454)) (node (lf 1613893) (lf 1008906378532192310) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1153029266276384782) (lf 7047258181) (lf 7047258181)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 1144019868669952024) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 15839420524) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 17181327410) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 107214598930486) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030800529) (lf 8855446048566051340318) (lf 132503030800529) (lf 132503030800529)) (node (lf 134704738771093) (lf 6125057697579801018376) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 1153035864822644772) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 1144046259834699888) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 1080973873275338824) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967398977738) (lf 1153018271025725452) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304358887615) (lf 9002839868166017318962) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412490009117514285188) (lf 8855337954478412857360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 116561118134348) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 129752305074196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309867)))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 711652309108768792) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 8855446071655795523656) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960348811304) (lf 8781713109969049321492) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693907620) (lf 8264898036627138740254) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434569) (lf 1044957720908464176) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696983758) (lf 134154378182736) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175837705) (lf 927848737836482614) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852154901) (lf 8264961092519480180776) (lf 7852154901) (lf 7852154901)) (node (lf 1728711) (lf 1153018270757289992) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 8781505954281794551846) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122774184073) (lf 8855148803294062952464) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216672815) (lf 1144014369366392878) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600517712) (lf 93468018163726) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 1153049061109858372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 94568201158680) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 950349690455752712) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 96768163708966) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885804043) (lf 107213927677976) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585067) (lf 86866519244830) (lf 61027123585067) (lf 61027123585067)) (node (lf 132505178595529) (lf 76974940848136) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 1153012775078117412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 97316510998665) (lf 123158390112352) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 9371954888128416448552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 78074720927756) (lf 5973286937) (lf 5973286937)) (node (lf 17248755897) (lf 9002812845468741419056) (lf 17248755897) (lf 17248755897))) (node (node (lf 14765162636) (lf 94567664287760) (lf 14765162636) (lf 14765162636)) (node (lf 141300197744825) (lf 1144037459110920238) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 1153011674090078222) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 1153051262549065832) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 819738700165857304) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827885064449117683724) (lf 14966489108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194667) (lf 107763951239216) (lf 7584194667) (lf 7584194667))) (node (node (lf 11610988683) (lf 927848736225869854) (lf 11610988683) (lf 11610988683)) (node (lf 1369155862660497448) (lf 1008911880251244574) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 942163) (lf 93467615510536) (lf 942163) (lf 942163)) (node (lf 141303419314353) (lf 8781478931584518651940) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117108257235091) (lf 123151745384515) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 1080963977670688822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 17181016076) (lf 1007691) (lf 1007691)) (node (lf 958573) (lf 9002947953457562779696) (lf 958573) (lf 958573))) (node (node (lf 303139) (lf 8264961079325340647440) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 8855392018564662329398) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 8781695092272004923406) (lf 7852564549) (lf 7852564549)) (lf 3309861))) (node (node (node (lf 13745036271623) (lf 3391859) (lf 13745036271623) (lf 13745036271623)) (node (lf 1342130965958639626) (lf 954846689524023320) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405666967695) (lf 2097375) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 127555697705016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113810124972175) (lf 123156846370912) (lf 113810124972175) (lf 113810124972175)) (node (lf 1080969475564830864) (lf 819749701456150568) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8117540287063797563540) (lf 8560027915313891016712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 1153051257985663012) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 684626311284719632) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 123156845822028) (lf 12416639129) (lf 12416639129)) (node (lf 794717) (lf 9002893890470824935436) (lf 794717) (lf 794717)) (node (lf 9445881521099734106334) (lf 1153055656971763762) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30239724216359) (lf 1008885487811264528) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 954876383585796174) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 6789140490831622602772) (lf 7449927719) (lf 7449927719)) (lf 3522863)))) (node (node (node (node (lf 1138823) (lf 3539273) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 9371657641756916432920) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668906181) (lf 1080977167783411788) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 93469494558756) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110511187435657) (lf 107212047761424) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189349415) (lf 819749700785061918) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434513) (lf 140752455073840) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946225) (lf 134155988795496) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035244958226898321416) (lf 1144021519950659638) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3825508373) (lf 927847087629516840) (lf 3825508373) (lf 3825508373)) (node (lf 2023647) (lf 8560117987306438590472) (lf 2023647) (lf 2023647)) (node (lf 16577896681) (lf 1153049059096592422) (lf 16577896681) (lf 16577896681))) (node (node (lf 119307280490633) (lf 864783497095872528) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575607) (lf 116561118134318) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 107761669537806) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227913) (lf 1153052359644790852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 89462576903014139050622984) (lf 1080958478770372632) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15772278987) (lf 1044951121154342920) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 127554489745446) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 107215269855256) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 1144001175226794014) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178595473) (lf 1152998479547695112) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107185) (lf 7674638258362913259556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 792713258540826760) (lf 131954483134576) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802102669491) (lf 109962706092078) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368537) (lf 1152999579327774732) (lf 14564368537) (lf 14564368537)) (node (lf 1153056760913395896) (lf 8560118009296671146032) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1302559) (lf 819734300642885648) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 927847088569040950) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 9002803819577788989454) (lf 1892515) (lf 1892515)) (node (lf 3473689) (lf 1153052362329145452) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289417) (lf 8855256894083166552088) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028331806735) (lf 14966718512) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873069) (lf 130853695766576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988677) (lf 1144021518340046878) (lf 11610988677) (lf 11610988677)) (node (lf 106114751766697) (lf 954849988058906654) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728659) (lf 104462731952136) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014896) (lf 1153025969217847332) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117108257235077) (lf 954876383787122766) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 113262583971918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 1153049059767681072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368227) (lf 105562780565520) (lf 1368227) (lf 1368227)) (node (lf 954873085387358340) (lf 9372026953419035902006) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241477) (lf 1153052356020912142) (lf 15638241477) (lf 15638241477)) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 9371873814539030609944) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532684431) (lf 1044951123033391140) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 17181376568) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600770206283894702214) (lf 107214597963822) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282388627) (lf 1008900885806055464) (lf 12282388627) (lf 12282388627)) (node (lf 729159) (lf 6494001586253917896712) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 7010555472807673069606) (lf 16443547861) (lf 16443547861))) (node (node (lf 6715326495144419672198) (lf 684626313297985552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416524441) (lf 1144027566593523790) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 1153049057351761932) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 9002866893062316474424) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811084653856798556166) (lf 8855364976076177129488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 1008922877649223764) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 6567833605142233874452) (lf 15638257831) (lf 15638257831)) (lf 3408183)))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 756688305382555672) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013001) (lf 1080987063388209228) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 104464611000356) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379382255801213173892) (lf 107212048007184) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189316623) (lf 927836091842150430) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 140752455336016) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 17181802604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389090457605750792) (lf 13087801420) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 958485) (lf 1144019869743693864) (lf 958485) (lf 958485)) (node (lf 2023575) (lf 1153029265873731592) (lf 2023575) (lf 2023575)) (node (lf 17248985321) (lf 1153052357631524902) (lf 17248985321) (lf 17248985321))) (node (node (lf 972878684850667668) (lf 7822176171160722800656) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140200686117047) (lf 1144024264971190318) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564909264) (lf 130851414065166) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244301) (lf 1153049061915164752) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 83567984361496) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 140751649472524) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 101166478721066) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 1144021517937393688) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 7822239229252087496734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353681) (lf 8781289765007005958152) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 6789203550022498926628) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 936845489248239752) (lf 927851487487967304) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107859607) (lf 123156845821998) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777865) (lf 97865930522636) (lf 1777865) (lf 1777865)) (node (lf 2056315) (lf 7674728336952530599984) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399822) (lf 1008885487811018768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 1144019870683217974) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 8781505941087655018510) (lf 1990851) (lf 1990851)) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 927847086555775000) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929465358) (lf 14161674320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 114361155321906) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 43432789811215) (lf 107215269986344) (lf 43432789811215) (lf 43432789811215)) (node (lf 132504104607917) (lf 9371873817837565493278) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762089264516544363790356) (lf 129751499767816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818463007429755056) (lf 8560226089090658467876) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080579607) (lf 1144030864524427348) (lf 2080579607) (lf 2080579607)) (node (lf 3825655833) (lf 139650863038590) (lf 3825655833) (lf 3825655833)) (node (lf 2056415) (lf 8707610877302113878028) (lf 2056415) (lf 2056415)) (node (lf 141304358985975) (lf 1153055656837546032) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10773348921001831055364) (lf 1080969473349779472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 1008916280579457096) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 101165002326036) (lf 15906676901) (lf 15906676901)) (lf 3162411))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119232770189) (lf 9371954879332323426328) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125265038) (lf 1004399485067329574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 17181425726) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394254614662) (lf 13086851118) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 466995) (lf 105564390932520) (lf 466995) (lf 466995)) (node (lf 974919) (lf 1153012773199069192) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 1153018272770555942) (lf 8523800679) (lf 8523800679))) (node (node (lf 31337759301641) (lf 9371630615761105649680) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845889707) (lf 1080987067414872160) (lf 16845889707) (lf 16845889707)) (node (lf 778319) (lf 1153052355886694412) (lf 778319) (lf 778319)) (node (lf 141304358772929) (lf 1153035866164822072) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 127005875314855) (lf 8855446040869469945872) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527523827993837576) (lf 1144037463540351072) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 1153018271562596372) (lf 16577781927) (lf 16577781927)) (lf 3522871))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 8486322021408760414342) (lf 711652307095502872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 1080973869248512072) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040680) (lf 1153025968144105492) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577741) (lf 864783498035396638) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434573) (lf 950360688256548912) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796814) (lf 127557308317776) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 26939175854089) (lf 105565331415094) (lf 26939175854089) (lf 26939175854089)) (node (lf 958515) (lf 1080956277062221864) (lf 958515) (lf 958515)) (node (lf 1777863) (lf 7674638242969750470664) (lf 1777863) (lf 1777863)) (node (lf 2023607) (lf 8707691956389057855526) (lf 2023607) (lf 2023607))) (node (node (lf 84628054252196339615170568) (lf 711647911062257680) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16778674346) (lf 954863182198259758) (lf 16778674346) (lf 16778674346)) (node (lf 2089183) (lf 9002677718788222386190) (lf 2089183) (lf 2089183)) (node (lf 3252619) (lf 1153052359242137662) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 819749700382408728) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262138234951729288) (lf 9371954912317672259668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145129) (lf 130852890460196) (lf 16175145129) (lf 16175145129))) (node (node (lf 1138699) (lf 1144003925214478352) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 819741997224280094) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 1071986467847127148) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992432) (lf 6789149506826970382372) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 97316511015049) (lf 116561118781524) (lf 97316511015049) (lf 97316511015049)) (node (lf 93694038668630720082395158) (lf 8265096200508301541416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385241) (lf 1153051256106614792) (lf 5973385241) (lf 5973385241)) (node (lf 16443449529) (lf 1153052357899960362) (lf 16443449529) (lf 16443449529))) (node (node (lf 2080595979) (lf 819749699845537808) (lf 2080595979) (lf 2080595979)) (node (lf 140200551833759) (lf 1008922871206674478) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925349) (lf 7231862345302922264590) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 1153052360450097232) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 101716705222821) (lf 1143997876691910680) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928551661581) (lf 140751649488910) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 97868346441776) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006482650996740) (lf 107215269904414) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 62125695688721) (lf 105563720089630) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609906933904) (lf 1153002877594271752) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 7674674287159932289060) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 113262784528460) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 927841590339813430) (lf 100617327796375) (lf 100617327796375)) (node (lf 761883) (lf 129751768203276) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 8560226095687728234544) (lf 2056435) (lf 2056435))) (node (node (lf 122058542669974) (lf 819734302119346192) (lf 122058542669974) (lf 122058542669974)) (node (lf 46734412161093) (lf 1080963973643862070) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 8707800029585975410702) (lf 7047258149) (lf 7047258149)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 1342097980609806346) (lf 8265042148516679974936) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912858300559) (lf 15973638254) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574823) (lf 104465953177656) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 113809185431691) (lf 12886311075) (lf 113809185431691) (lf 113809185431691)) (node (lf 132504104607889) (lf 9371954882630858309662) (lf 132504104607889) (lf 132504104607889)) (node (lf 134705007206549) (lf 6493992579054663139336) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 1153049058962374692) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 5829855753602429288464) (lf 10268893319) (lf 10268893319)) (node (lf 12953526455) (lf 1144024268058640456) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1153019370537369612) (lf 1810525) (lf 1810525)) (node (lf 140204578889919) (lf 1153022671622438962) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1026913085091496068) (lf 9371846788543219826704) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 123158187999308) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 134150351650836) (lf 1892455) (lf 1892455)) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 7822131139562495524888) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013061) (lf 9371954905720602493000) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960214593576) (lf 1153051256911921172) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062946280693907596) (lf 8855193846986918133790) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523123217) (lf 1062965522348212272) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974385) (lf 17181573200) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 1008913531129298998) (lf 44531361882121) (lf 44531361882121)) (node (lf 466981) (lf 9371765736944066543656) (lf 466981) (lf 466981)) (node (lf 2023635) (lf 6789203534629336137736) (lf 2023635) (lf 2023635)) (node (lf 17114783927) (lf 8707745999584586399782) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462613) (lf 9371657637358869921808) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216672799) (lf 109964048269358) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 96766553096206) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 8781713136357328388164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 927836091439497240) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302231115) (lf 1004392885984198664) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 97867675353126) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 107212584632344) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 954849988058660894) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858284177) (lf 6051162634893771505672) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107241) (lf 6567833613938326896676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697043081) (lf 131954281152547) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015777091763) (lf 9372026945722454507560) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 6051171644292049518604) (lf 15101272277) (lf 15101272277)) (node (lf 15638143161) (lf 1153019372953288752) (lf 15638143161) (lf 15638143161))) (node (node (lf 1802388) (lf 954857688666898448) (lf 1802388) (lf 1802388)) (node (lf 141300197744817) (lf 1144046255204073518) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 6567788565847425204238) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 1153052362060709992) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 7600878297068635340824) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 14161313828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 114361021104176) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940485) (lf 1008913529518686238) (lf 9731940485) (lf 9731940485)) (node (lf 11216124826914795094032) (lf 1080969474289303582) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1745107) (lf 96766150443016) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 9002839860469435924516) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295408787) (lf 123158389325900) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 1144014372453990454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 6125057699778824273932) (lf 614427) (lf 614427)) (node (lf 1711434936395595868) (lf 1153035865627951152) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 319523) (lf 8855256889685120040976) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 9371900852629469298742) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1153049057485979662) (lf 6778560549) (lf 6778560549)) (lf 3326245))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736874783047434250) (lf 1008889885857775640) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 1004393987374891044) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438324271) (lf 129754720993336) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 113810124955787) (lf 123158389948512) (lf 113810124955787) (lf 113810124955787)) (node (lf 8855301943827363070096) (lf 105564660367400) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9003002018649834406036) (lf 8707601867903835865096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958579) (lf 1153055656032239652) (lf 958579) (lf 958579))) (node (node (lf 10671546503) (lf 6715299469142098378768) (lf 10671546503) (lf 10671546503)) (node (lf 106115288604825) (lf 131952938975308) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820749) (lf 1153029266142167052) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 8560145035292481929272) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 56628540203047) (lf 1080943082922934288) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1008919579114340430) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 9002749779680795328532) (lf 16040927463) (lf 16040927463)) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 774711505085333528) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 1008922871206674508) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 96768029491236) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261177481) (lf 105564056190992) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189349391) (lf 105564660285470) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395977) (lf 1004407182856798264) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 17181769832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10035389073414974177288) (lf 109964049014856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852204069) (lf 954868685393788968) (lf 7852204069) (lf 7852204069)) (node (lf 1826967) (lf 8707691939896383438856) (lf 1826967) (lf 1826967)) (node (lf 16577896633) (lf 9003074048749571244070) (lf 16577896633) (lf 16577896633))) (node (node (lf 119309428007061) (lf 7379454313390888255504) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 123158187999278) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441489) (lf 114358739402766) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293449) (lf 8707908152260916215888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 1144008873553674264) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893197963) (lf 1044957718224109576) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 134151559610406) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 900827138058944536) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585039) (lf 864791194616905758) (lf 61027123585039) (lf 61027123585039)) (node (lf 132506252353737) (lf 78074452492296) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 8560081973902582349860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936828446616682632) (lf 139650862964862) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015777091751) (lf 11543347246) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 90169349013516) (lf 15101272265) (lf 15101272265)) (node (lf 1108019664322756792) (lf 8707691961886615994416) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 34636696870935) (lf 105562780319760) (lf 34636696870935) (lf 34636696870935)) (node (lf 140750441922744) (lf 954868686333313078) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1153018271159943182) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 1153055660864077932) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 9371765728147973521432) (lf 128105521160329) (lf 128105521160329)) (node (lf 43435743043599) (lf 14161428530) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823917) (lf 134152230699056) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774698310208405636) (lf 94569275613224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390276241) (lf 1008893184392658974) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 107761266884616) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 7674728330355460833316) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408773) (lf 1008919579315667022) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 116561118855252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 8781388846397831544844) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 8781713125362212110384) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400995) (lf 927847086018904080) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 109964048302152) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445)) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292645) (lf 8855392002071987912728) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 1044957720103157796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 114361960628286) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927820697673220230) (lf 12886237230) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16308953267) (lf 1080958479844114472) (lf 16308953267) (lf 16308953267)) (node (lf 974937) (lf 6789149491433807593480) (lf 974937) (lf 974937)) (node (lf 134706416615636) (lf 7674638259462424887334) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1253401) (lf 7822104113566684741648) (lf 1253401) (lf 1253401)) (node (lf 864792845495894168) (lf 1008922876307046484) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1843421) (lf 8781713105571002810380) (lf 1843421) (lf 1843421)) (node (lf 17249067249) (lf 1153025970560024632) (lf 17249067249) (lf 17249067249))) (node (node (lf 88859811120682653817520134) (lf 8265096187314162008080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 1080980471687282772) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 6789194534027151147028) (lf 16577847527) (lf 16577847527)) (lf 3424567)))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 7822176175558769311768) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 1144037459110920268) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388457) (lf 107763145932836) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454313395251101828) (lf 927848735286345744) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026184060967) (lf 954857689606422558) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395921) (lf 1062977069569114216) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695729) (lf 134156391448686) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389090457605734408) (lf 113262583201827) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852040213) (lf 927833887450169384) (lf 7852040213) (lf 7852040213)) (node (lf 9076798002143725928598) (lf 8560226073697495678984) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985305) (lf 1153018273038991402) (lf 17248985305) (lf 17248985305))) (node (node (lf 7969822186296669536392) (lf 8264898028930557345808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117023) (lf 116553870311470) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 134149948997646) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 8781713142954398154832) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 927825091356901400) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 140752454778892) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 114360618450986) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206973497100812292) (lf 94568940027934) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943850287122137102) (lf 8264961087021922041886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898670280) (lf 9002650693891923230728) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 8781451909986754379812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 954873085252239432) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 131952938975278) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564270233) (lf 101164465455116) (lf 14564270233) (lf 14564270233)) (node (lf 1040507) (lf 8560172052492199690288) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777367054) (lf 1080943082922688528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 8265042165009354391606) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 8707745986390446866446) (lf 1990819) (lf 1990819)) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 954868684320047128) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929432590) (lf 14966980688) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957302050988) (lf 127555295051826) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 43433863553039) (lf 927848736896958504) (lf 43433863553039) (lf 43433863553039)) (node (lf 132503030833297) (lf 8265096195010743402526) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400632852) (lf 130851011411976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 8707800041680603316260) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 1144030866671910996) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 109962706124872) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 1153012773467504652) (lf 1728715) (lf 1728715)) (node (lf 141304358985967) (lf 7010591508201761865778) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 95119098552453) (lf 1144019868133081104) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 1080973874617516104) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 107762072190996) (lf 16443547845) (lf 16443547845)) (lf 3195179))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 9372026936926361485336) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092016033906830) (lf 950367284655325222) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 114362363281476) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 113262784528430) (lf 1187857) (lf 1187857)) (node (lf 3825623077) (lf 92364077383720) (lf 3825623077) (lf 3825623077)) (node (lf 581655) (lf 1153014972222357512) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 6789203551122010554406) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759285257) (lf 774706006990241808) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845791403) (lf 1144037462198173792) (lf 16845791403) (lf 16845791403)) (node (lf 1040479) (lf 1153055654421626892) (lf 1040479) (lf 1040479)) (node (lf 17248952545) (lf 1153049060304551992) (lf 17248952545) (lf 17248952545))) (node (node (lf 127005875298439) (lf 9371954874934276915216) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 1144046259633373296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 6789203541226405904404) (lf 15503777959) (lf 15503777959)) (lf 3244351))))))
set_option maxRecDepth 524288 in
private def p33956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ae19587f790e21fda874c18521cf2104872c8710f65438638287010b811f0e8618af90afe235c87090ab110622344428847107a1f0c86585471f85438e2bb90d4a1c3430c57c857f11ae15442a28fc30f76432a85ec587073e071a3ddd0bd0f75437e2368686a1bb1d0c3a085c0a1b7134c3a086eaa1b3161c3a283a50ee9435e3789088a1ab133c27750cb8af63f142c88af30a4214ac26785792195434e3a68e52a1a3161c3a28774a19f174432d44eb899e13aa866c8471089432e50b815309dd3f4e7e98184a193161c3a2876e814b05bc1f2851e8147028c00580a4a0f7186c83d50c7899643160a484de91af235c57c90c3a0fe2bba860c541033942fe3358756a17b221441e439b8b120e6c84f50798a8241e27fcc16f1ff1425607281c4a10715dc0d748d791ae2bba83bc5270996420a3fec8050ff92bc629e86250e71235e46b8af30ae2424c57a852320ee2a0426586ed15e20d641b98a1702ba4252849c5830a72424a578c8d715e615c437690bd0f023f1457b883f0e7e21ec43c8af10e9d42f683b8a8111ae2bcc1db839515da42ee39f8fc5215642e641e90b7910a220a85ac6250db942c62c481c7070605ac0b882faa0ef41dc2c481c702e22bb457786ff0e7e235c57990b121670e3457550b18afe1d5473e88830f06221457a883d1f8941de1cb8aee91af15e437988d715de41dc5408589072e07240e3816b02e20bec1c183810e92414a857c3b90e420eca83bd077214f054c0d7507795de429c57a856d0e7e15fc3768a170a56164441e883f110a21ec441887921561d3c576839506ce0edc3c09076a15b06241888182a15715fc37f838f0ea942a61d0909ea14f160c299909315dd429631286daa14714ac2c850a182a2052c013509f82e2071a84ec583213715dc2cd509987c210a284bc87b10f142560a49082a113149c265856902924222849c5770f06166a848c401211f20b443d880ea11b15041b9907c905f21c4417508b8996148c844c4df210f183c7e2508590f221ec443508389be0614840c82d10f61ec283fc7450e06161c3bd83990edd41f60b2819c9fc73f8c43c507b8e06161c30885c10e8619d43b6507982d2067283bcaf715e319445785075899e1bd431f85c0a0e7211c3e1507182ca071a21cc4390ac9198e2c18662a0df14cc39a41dd80720772836c5310af213b2439c0b120091f4603c87d110e61e42835c6430d0940f63a2870f0edd17fe0ea85ff207941660ea906b067e147c2ff9058a0d707541018feb8e0a3faa3dbc8470f6d217642e87c8a07717d481d50699002217c3f150678a7a147a135c635055e02b413550658bea0904816506381e6418602f851ea0bf02b4153826aa0bb07641a08202a0b71c1c29e862b0e6d41660338204a0af056482ac5790361414e05a8274a0a31f743e3504f83b21b9417d504d83b21ba417d480990762022305d02b0f8d09a62f5860a83f30a9413482670b4200140fc504b87560bb2824c3e5004d031605580c4a08f0ef426c83caa08b076400b82fa855b18d415650438152040c05f50418d1e196281fc5310a3d40f603382069fd717fc28f473b80963faa399c7330a121cea81dc06104111e6e43a879aa0731f843c39002a06f16dc342503580c209d42d7820890b321bc42c47b983121e3e3c787b883cf074c2eb81e6a0671774818c1d303cd0f6e1df83daa05f17bc316485790ba215a816c0610409217643a87f08f171e2c42e502b90e61f423eac1d3009a178c0f347878f0e1f5223ac3c100c611d42fc83eca05318cc13450278cb2409631c863b0ac9408e16687ef8fa221cc3f741ff8b82009c0ff85c1004e1c44810c17306a9407e0558266a03b1f4c3efc8750fbd406e31e827483d3074c0f450198fba1e6280bc3bf009a178c1eb5015877e01342f183d88fbb21cc3ee50138a160d5242dc85b0f3f20ec3cf50118a62403e2bc84eea01b1e74805c86f100d078e0e981e2a013074c02685e303c9401e42c87cb90de1f2a426c787109a168a802c64304e9198e2ba852f0b31197e32f85a70cc5400e0e88055054e07d207dc8850f7503e607c801501f5400602985eb03e93ffe05c85649ffb02dc2b2481390d2204a7fdc5830a6e12e42cc4ff981d207127fbc6d105d93fd61638b5a9fe7160c267852f0a3d3fc610c820d19d93f762c185390efe166a20ac5851fb9101620a84050a3d3fbe32186868c8b191413a4fed870e10ae3a487470b811096215850708493fae1df84e90bbe0f6a320c1d30bc607a231fc6410c7e15927f4c4350aca18fc23f4fe78a7e067a7f2c53f0341183e41f860d90f620b22cfc60f0b3e18327f1c87b107d3f863288bd09fbf10bc2254827886e11fa3aec5870a3e1d742b247678b0e147c3b385648f1b1e3441344fb8a0213ec3aa4fdd87c211f27edc7450ee13f661cc8ab49faf16142c38adc8647334c665832319a11a2e67a8d03043a3422344c68b0b5e1a227eac1891fa71eec44287ae9fa30db47e7c54103413f363aa8fcb8f86211c44641a384ea191432385648333068c28581989f9305ac0e54fc782be05240c34fc58af6148c2b485909f8705840dd4fc18af612a429585949f7f15ac2bd849f1f7b14ac2c64fbb81661592156c1d1055a09a27dcc14105f535460e681dc99633544019802d196135466a8802b19d5) (ReplayFast.packedGroup 6 0x18142ca884110e220443d983ff09fe0d840c444ef8f86239c29e84ef0c4a12ec3f987390a321c1c382842908422d0403f900906be081c7688f7f04263c2a3f9c62516b214ac2bd87c30eee2d742b68591108221c43d987f316ae15e41b091a1035d1fce5ac87c306c2132c295857b0ada164441f887b107a221429e87f316821c1c8bb90c489df1f0c277836116b62d4c32f86511f0545968b2818489df2d6c5ac87c3230a2d5c1b08785234a14ac2bd856d0b2220fc420887b10e220643d9856d0af2133c29e852b0312468403584ef20da1c748cb51858f86461454b8b5b0f0a427c5a0835f16a6463632f86511cdd46165ad8b59226e05743e1918506c246328c2cfc5108221c43d98b5b0a56469c3e18fc5108a211c4359185046608b4356865116a5469e3e1815d16820d7c0a48184a34b05740af8a97213e2d028cfc3e30a3d462e1e383fa814b2d648c5856d06b228a4295857b0f861644420887110221ecc1bb8707230a2d5c2678579014a2d4403b81810312051c27f84ed078a0fec8bec49716a502962bc84cf16b228a4295856d0af6164442088710f6620fc43d881923160d643e1919f22fa26a403881810312051c0ad815d09de41b454b872116a60f3c2c480a5093e147c04d84031a4145f62bc84cf06b214ac8d084ef20da1c845a983c5234a01ac203818902b605748be851ea34b1bcc25d86250af2239c474919b08522d5428983e3085e121483a84490c961b4a8cfc579099e2d64295856d0af6164442088710f660d643e18b5b233e26a41778071059212a40c08189028e056c27791790e4213147a7519f96b615e4267852b0ada15ec2c8884110e21ecc41f887b10320d648d084ef20da467c3908b530cbe104c8d1c49d0ca23e8a8d0c8e711d2051c0ab814f030a056c0ae8a970b123fe48c3519f8af2133c2b684ef20da1c948cbcb53078a466c24e9196a33b06e42a7845aa2c7466c5aa8427078a458c5a9519b87c212bc21451998ca23a728cbcb5522c7194441bc42f089120b641f887b105a20f444288370996136c28186ed0dfe458c3985195807a02848c9c01702b146465a0918f82be3ef6295857b0312439c7de518d8a5646247e2518b8a662d5c5148359230a0dda8c4c7b91091461e84a8026a30b14ac7e28149108221c43d98185230705748b6d0a9152d1fce3f9815f0dfe45b284fc587074e427a8aac481095a45545a950c5905a43128c0c579019e055c0d6517f8af206bc0d88157029e45ea8bec589152d45ee064802695eb062457a87b2a2f316141f0851ea2ef1bb439b5175833a066428e806b22e71cdc8b8c603080145be1ef842f0cd20ffc89f8458a12b162484a440d881a147a8b6d121166545ae1d0817106a145a62c186650cd22d541f084ab08ee155c2cc51678b0614f43bf84b70b3945960af8b4090b3194c403c859100d458e3bb8b5ca2c31de45ae481d908e2072419c83310fd457e2eb862ca2bb0b0c599508f82d2067a1fcd08f07f103a607280e9004d456e5a9865f0ca2394a8acc16511ad455e2bd8590a2ab3f7c5aa5153897602540cd851b085145462c0815d0375453e4388810a29b439c0c0514b80ee26aa8a4c165012a066a8a3c48316d94516442857f11061d528a1c70706da1ce28a0c0bd089d44fe410880c89bb132c26e513d885e113a89dc3df07fd44e63818734a26f12745a950a38b02428a802c1d7200944d60ae8184a2670834724513180e206227e1c581071e3f0a81ec587207944be1198cf2a25b036c599512b81c22cca419c847106544a640287ac8f5343943d44821910a2082893c5ef0d0544963358b36a2471f0c0518d03203701c403a8a2a8317075c80d4181831613e40c05121871a446288fd0b710c5436e39890db20f5447627c84f70659219e4348866a237142c28e87348d173be4119868a8fdb20143f6511983da0cb288bc4ad0829445644587eb90d21faa7e6c57f1f99444e2c48a8182e2072a1a7c57b0ada1cfc540434d869a14741a7511182ba41da7e6cfcd0375443e0a981690a6a0672886c559070542a62c490a8a07b0e8c81e510b88da03e2884c553213d441e04a8fe4a20b021c03d8026a20316240e28ff901ca04a4850819aa023133c80850cb89960f1c26d50c3910a1fca853c579214d403e44288370a051c26384870d0b812be6267900e95ef15448554af590e221042c84aef8606386a576c88b104b21a44124aeb80e60622540c7552172164246bc589074a071a3e1c7c315ea424c57747c3a1862be43e18aef0f022bdc39f88d70ada432c41e888511062bb45408aeb217f15fc1c890bea1670e541d94aed91ae2bbc2b690cb107a221444190c315f21cfc859839b15d9163629484a30b1943be0398cd895e715a4378908a942f01ec85080c903611f0e87788d71d461f0c57687070e6a14cc3788af28f87285c5408aef21262bd486187c315f1285e57790ef07362bb48808a1706ba39d2881c1230361440657790ff82ca43c284dc5830a72426a87ec7070e6943ee39f90aaa1f301cc0c150b38afe1bfc85950f7878e39fa878c58921e143d629484a50b1d43ce28a851d21e30e5c0e350a3a146057442481bb0f8b20143e250efa1862be42bf88d715de0d9c57686ff21262bd439f856d219620f44428883216742cc3aa47c3871e1f0a876c31b1d85)) (q (ReplayFast.packedGroup 6 0x18ac8ae842682f728a4052919d06d62d5c5a0815f21e905e65ac8147014a41ec5ab853302f2022404b91b682f305e40a38a2902f643d2408cb5316b6197c3288cdc82f328a42b681791f7a46944088b5c82f328a40a3907b16ae01ac0bc90f58a6615e42769035035a04c487a519782b605740e28a96a31b0fd473450f796a646345ad5035a1ee14e42ce8b530efe40d45ad50f7a372378487b8b572376465a8dec1411cb946ee51481570af20d745a0870723761bd40f4830f1c4146ee29983591d1a13ac39b83170baa07a471051438a66189c17291430e6d46e60528a29232e05fc0a38cd9012e022487b8b570a6646de2bc912d89da43542ef83d6a1ef2d6489690f70ad228a4295858f108243940c1916d82be05748b68b40a25b2d642b48a290a56163c052806b21ee20fc30684dd225a2d4a87bc4d7232e0294514817f19b2022404b90f716a1465e8da9196a1ef2d4c1ea90f6a36b14e442ec5770b310b4e6a8885d05a546ce217845aa363153c22d51af8b8e35428d6c58f0c1e137a8cbd19716b146ae0b58144a35317ec10451a78e4243528ceca290a5615a40a4858f21ce454a8cbca29014a39ac1b58b4102be14ac2b6858f108243940c2814702922d5c2bc853321aa1c84747518f8e1e1dba8c2c5d507ad45de8408182a04307ec8104641809a19028b7c83d0b2945962178458a2c3180c131515d8a321cda8adc82108b1454e0528a2906b20dac8b2514980960f5a8a1c6f503d2098a89bc66b071a1d62896c3c5078e2d44895c62b0849448e39f90bea1eb28a45a9856b20762104872883f103220f441085330af214ac05283c521ea2d4480b912116b6189c25a826316aa0d641ef842f2342116422490d50cca192c39086d4a24315ac81d884121ca20fc84b88190a561944224854d0e9e0c741898184a1eb14cc05284bb0c56100c8b18b5aa18b1c1c39b508ba2563f1a83dc149145141e61f08420a0eb0d7c8c750718dda1d3a836c03d008213b2832c17320bf017428f505b8e36147a81ac65f20531944744501f8a321082800c16d004d3fc622484591fd3208440b4fd98de641d27e3c57d233907e60e781f88347075c0d148858a7e454a43dc6ff224121d63bb907a90e315a4845486f8b0a3fa2436c5271f8d21a62bd90f483bb173c0ee486183ae40d242fc1cf20bd215610b8ff09097087c800484783a2407a41dc1d1205120e61cb8fd8837b16040de41f1839e07c22cac57b0b2907d60e781f483e7073c0f9426783a2099a136c1d104d909be0e8826e87930ef41e443cb877a0f2a22dc57d08b5137e26584de89b7132c26d44e1899613822c9c57b0b251d562bf8754838316040e041b98b0206e20dfc581037d1d5e2bf87568ea715fc3a9475b8afe1d6a230c57d08c1117e2be845e88b315f422c445d8afa1172281c8470a051e5643787948b4721d42d147c990ea1f2240dc86910351eae43487aa8fb321c43ec46e190f61b8240cc87b10311fa644287e89007200c430480b90062152400c80310151e8e41d87a28f2f20ec3cb478990be2002370c86d0dc1168e42585a28a0720e428140098f1200220fbc1cf03ed16362bd858ca0a705840ddc581037540ee295858f8af6163a816c6e502860ccc17d47598afe1d627fcc54122853f6e29f91489faf0db483c4fd18b1241c27e4c4cf20d93ee60ea903a84d707441354f8383ae414a799c36b20b532260ea902c90e7075c4394af58b123fe2540c5fb1fdd19160eb86449107161c7ed48278b0a209a1e9c3bf07a50f661df83d88dd7134c375414589aa05120f2c1d303c9081e0ea820684130754104459b8b06166a2ccc5830b3108160ea820484070754101420183aa0802279c4cf09e513b626784ec89e3133c278443b878610ea1eac3bf07a90f5e1df83d688f3161423c459d8b0616721f6c3c107d909d60eb827488f7161423d44778b0a11da23ec58508f911fe2c2847e8eeb161c3ba476d8b0e1db23b8c5870ee10bee0ec82fa90f307647dc484582d23f420e2c589038907262c481c88edf161c3b747738b0e1dca402c3a122251fce0ea90648fb716247eb47b38b123f222c8c0cf019213be01390a102c6066a177d13716b5029605285771fba1f0c5ad8a2909de26a416482ef22b513be29c85770b06166c8b0857f0b0616642408ffb09662d4c5a88b550a5a01dc302916e814b029451484ef14521f0c1b08590839716240e547ad81b2161c8968a97074e2a022c8ca290f8626a40388b590a5615ec3f985911a32028c29e86250e721c1c5a0815f1f0606222c8cb590fe628a43e189a900e214ac2bd877716ba15b439f8591107a20fc42288411092221443d884710e2201444188790fb61ecc3d681890302056c280815d02be0d3c3a98a9716820e2433285890396036457a8b51094a457408e4af58e0e0e241aa81eb028e1ddc5ae873f16b215b43e189a900e214f431287370dda1d3c325814906322d5c11a84cf0af213b4160851f08061b5a3f9ca290f8626a4038852b16b60bbc7e082c90952210464491231e66340c64388710a7a102c3d9818902b6057c28f8707168113be5ac87c309de2d4403b87f316b60d8457a8e749f071ecc43888410ada164257ac52b0af61ddc5ae856d15ea2046295815b0a0205741a78a970712071e2c481c68fe701dc295857b0946) (ReplayFast.packedGroup 6 0x29605287ad16b605e45ac88118aee3f720bcc1791352127c5a947ad890205e44d484a9094e2d648e38b50814b28a4052852109ea13dc293852d0a562d5c5a88b590af2198c8b3859b16a612ac5ad877916aa2d7421786690e7e0bae22c8aed0ea5029683d8b570af20bac05287ad1fba2d623d6c56d0b1e21048728a29239e2d048c190ac814b41ec5ab8a2902f226a40398b5105d6459c5ac856d0b1e20fc42090e5103220f44108531014a18a4035857924021eb40a3815722a607a41318b5322561b448f884e90e651eb65148179135201cc5a8916716b215b429880a50c5215e47e481ad16a60f1405e915522550bae175857316a50bae83d8b5705d61eb42978ff32242055c0a385790b3645a45ad817914522d4c32f88110ca2027402e88811d3544862bc817923a606b27f9d07b16ae15e43d6852f0b36198c8b482eb16b628a45a9865f1022194420584131d363f240a388818ef21c4c5ae8ff30e7e056c3a781830f1e22023d6c2eb16b641ec5ab857902f226a45148b590b1e210442490e52252473c5a085330f5a2d4489083c509da051c0c191c5232d44862c78841229e0fec27f912116a51eb62988b5916b605e44d480a50c56464438387390f5a1e128b4c2eb20f62d5c2bc86ed22da2d4429990d509d6051c0ab83c522d2198c2cd877916ba1cfc8b88a9702f22044261809d02de45ce07881c4a2e30294514815d23b6060c5a087b506d61c1c4099172a2d32d642c791911082484c8a7917085d741ec5ab916916b215b4175520d815e035a8b4cb5b145205e44d4807316a22d4c328865f0cc612ac2bc85310b361de45ae916924190bae83d8b590b1e21048728a2902f226a40398b5100d62d5c052862b0af248040bc920b028e055c8a981e905d6098a905c579035d45b683d8b570a622d6c2bc86ed21aa13ac0ab83cd16a6197c0f486510636389283dca290ae241ec90581490de245b48bb52198aee06c290ac51d038d474625691d0a41715c40bc89a9145201cc5a891672415471e2bb85370b3145de8bb84dea0f741ec51492150aee14e42cd877916ba1cfc90c8a97029248244158835216e1e3c0c191c70a02071c1c48754a437453c1ff5219a0f628a40ae9217829245dc90452158ae228a4905d20b16b1474e8e98810a4271ccc39b87030f094846227920f8a9a1d3a83dd07b16b215dc5148179135201cc5a8865f0a6e16642558b550b362d6c5a986510ef22d74334920d8d123a6283dc57120f5482e2c7883f0c1a48228bec53d0a361474213917d0e6d48262b8814923fd481e27f8188a40b07f43888600a4071c1c39c52018a621bd41e684eaa0f7165441f860d20f647fe37884dea3fb1c3c1d38774a3f718ac31183d6a3f30e9486451f789ae0f1c8e48f92a3eb20943e051c1829241da3d6c7ad238147ce39f8752a3e30294315915323df109c8f6c5190e7147ae8408180a3d315343a951e78f5e479607d90b715ef2bdc7e151e38b8210d433b8476a3c30e0c1c087491f05477e1bf8564a3bb036c1c881bf1f961d528edd0ab239e1e3c44751d9816a40128ebc38f237642aa8eac4ff07f5474e01d80d7002a0272239c63f08e610ea8e8c3e108f1473e0af835d0311473637c8703239944ae0bc89a9014a01ac8958429078a0f741f08b55085e3f7c080845aa3970f741f091caa39b0d3c5ae517d8dda45f28c8c0a514520d641b591908c0f0f7c22d45a38c0e168c42851cba3662d528e4c04107a9471e0ad817103120d745a051c581b2470608e82c7166545f61e284da82f305e424091c122fa470e29c877f0b3947068be817916a62d6c24c8b51237f15dc7fd500182e640028ddc88d237341cc0df51a78c1e136a8cdc83d01f606e28becb59014a05e48cd8b5b0c4e469c5aa91b922fa2d428cdc4a309222d445aa80970a7a18ac8cd51b9812e14f48cd51a782f212145a951a58c1a20fc8ab51a195da11628ccc3c709ba11248c3c81b1061450e57a81250192033c8a1515b88be2bb43ab50f789ba40d6306883f0b1d0fe62b783c707f213723c6c4590d4a05fe3c6886a82f340d40bc84b316aa12f45a984b9014a28a432f817f22b6056c0af815d16822a5c1b590f702fa204409481c4a2b72d6c328857316a20f7c296842f23321de48c38b5d030619a48ad87aea33346645ad518787be10bc3bc8b5d0cd2116441188211032218c22483f50d4905fe0bc9035097a28a40a3918721ee05fc408812f0aee06b28c3c1470a7228a40a48b570aee469c2cd5143838a43d60b5802682f71cfc3aa417996b205e40bd508b8ca21aa20bdca29206a467442090e50a5605ec0358129232e060a0bdc17b145214ac47388e921ea2d5c0ab814f233a2104872915323420d745a09187152e422c0ae8182a11723a44738157029e28a429590350af2467442090e523420d745a09187152e02943839143107a208407d817d21162d445a98b5b0a66197c89086511d3a0f141fa84eb0e3a3a42845c533095e18ac7998b5509d2109c1ee908aa30f2bd40b89186a33b14ac2ca50f5945214ac0528569233a46926efc50b038905ee81a80a502f6022404b812f16a206b42bc8b5316ae0f541e38dde82f728a4661817b1bba05f48dc90f516ad46e60bd8a290a5602942b491a58b1e20fc30684df09ba1bb41e2915d16a20f1c5a9515d8a7a))) (q (q (ReplayFast.packedGroup 6 0x3ef2938c7592172163a20dc56f09bd102620d84090a3d17ce2f985f10a3d49be2b484dea4bf148c293852514cd497640c844ea1db497418390eca4bb497477742818502497a936c49d228b45142c74281860e0a02935c5dd24d51ff63fe8834a4d70a240f45269a1d23efa92fd25f1cc5499e1e384dca4cb1b9c43c52638dca21e2930c3830c8a0e0291bc571246d497e1818e2885030c6c70c418b8502062a92ec3031ed9496e1c690eb0ea9496613985c0a4af010c0ac52558ffa223a929c3f51d0943ae8758888a4a31f7c3f8524f9a5a32dc0868d8e9f930f3c0ab8fc8a49b0d9c3838af0a28b451441e524b80e206028a5c7c300e2452a924d0e510823f12923c53d0c4a108291bc15f0de248da922c2f70ded490e1c889a4a1fb0d9c87e51998a4a4662004c801001149063358758a47f02d40134861816a218291ec395076948ee328844ea4730e44512523786ba41da91ac35d030948ce0588274a463479441e522f80820f6a916c3c30ac948ae03a811ca4532124894811c95e31e045784fc387223f0a912c5690b1d440633e8476a1233f2c3ac507b858e036c08e4ffb8bde43727fac73f0dfe1d541c68a929fd30e2c7e1c0db037d2d7686e876c96b70d843e14b5782ba05241ae818520ee1ebc2a380fb1f852d563fd87f720e62bde4448af696a701140f44b518bb218dc2e04b418ef644e2599c74507052a5e80683c893530374880845c91d3037408b48e780e241d243ec8010f9d1dfe31387328cff1a0433f85c085df176c1eb40a5814a1dfc0a982ee906703bc0e242ef814a0bbc3bf85750a7613b486a85df0b36198c41984130e420662417c3ed0a3d1dfe05282ef0a7642740528b41152e05945ab8b530ade0bbc29d88e711d215dc0e2859901b2120483d8fe9028e1bc43bf84e1078e2d448b384ab0ef22d6c5aa8b5d0ca242423bfcb57014a0bbc29d8b41152e15dc47388e90b3241ec37889a909022d4c2b78831105e206c433887d16663fd45a883c7241e1dfc5ad4ff5814a0bbc29d85770b3212048b384ab16b63fd45aa86510cda1aa27f4c19b035a00ec9064b4196a62d5c5a081470ade0294177853b0aee166437884811fd22d5425584b116a22d6c292865109be4664417854d10fa1d3a7f4c0a505de14ec2bb859909021bc42b7922509c2137c1e384f516a23fa47fd84b7088e1de44d48b5b16ba0374848c73f212221dc3a75225885e0294177853b0aee1664240882b104248943288b5b097a12dc4d48b51244f037430352259062206c05282ef0a7615dc2cc8481089e02f40d84b4196ae2d4c2b780a505de14ec2bb81ad0b3202f45a084f50a4a2d442558fe916a92d0605282ef0a7615dc2cc8481035a02f45ab86f116a615bc5a08b55095612c45a88b5b078e19448c3c4db230e11425a0c2ef0aee06b405e8b5716a615bc2178b409fd310bc24082ef1ff612dc4d48b5b01ba194422d8fe9089d2d0605282ef0a7616642408fdd1fae1de45ad8b4116ba194487d844f103b20744465155a2aa06e2911c53502a6488a8dbc1530a6a46da911c57921aa13b42ef883285df0bbc85380a4a44305a40d0521f87c211da90ec54d089d483e328920f0891484e04a8198a3ff1c0437551f18a1214740cd51db808e0f528e9c51d033947161ef9164a34b150431383750e7143de2b48523092e0f1c87b40eb81d6009a5acd1a509bd0bbe1778b5116b22d5c2b4852316a6125c1e3858f107e18348e251cd8eee1c0c39c51cb8f76163a84ac165212a2bd485051c78e061db28e2c6f109b5465e17b86eaa323141c28d819ea2e31bfc0bd46238c46170281ac481206940262f183da8af705940e242ef814a2d64177857b012a26a45ab85690a4640247f9860d107e2d642b4852316a6127c2c7500996b20bbc052857b012a26a45ab8b53093e023c041809900d614fc3129009095a102c5aa842f014a3f5c5a085690a46163c424912922e22a5c2c481651fa207141c480d9239a045c28f80bd230715540d651718a4615a42c7883d104203ec8b890bb02c203745ae81bf08ba1ddc1c486650ee540260528fd713522d4c24f87c30a7e460c210900907b61694103917ca30702947eb89a9093e1f0c2ff81e322fb3a1c71982131c4145c63838703239a2d041c78b5ca2db14740d05169904a210a8b1c1650341455627f845a905b12148b2457b96ae15a42918b530af63fcc306883f105a12042c7482d96a6029429f8b570ad2148c312842907c22d54242858e8af7029429f85690a4615ec0cd8165152e455424084bb135220b42c75155814a14fc0cd851b0c4a10a27f3c42b0ac920b641f860d107a2084052853f0c4a20b42568b5501ba1bc48e584db078a109a416c83f0c1a029429f86251fce10a4212836d0a320f741e28b4102c220b2177cb5716b22d6c17789a9095215a4291858f107e206430690971fe62d4c32886f122a71d3c2a6844f225702f40d5512182ce13ba880c54f037142b61f084c4a12342dc410873f0cd21d4c27e845e9fcf45f47f3507b82ca4402177c2ef16b6029404a853f0ad2148c2c7883f103218347f9819b03322d4c32f851b0ca2458c392872b0de23eda7f9c14723fd28a61e3856f21221372440c15f06ba061a419c1ad09da1eb602383d68aff1ba443c450390661d3a0bcc57f02be1bfc281888d0ea5) (ReplayFast.packedGroup 6 0x2d029cdc5b90b5619629ccc6f10a053e6604c938e9f2f3e5c7a386951f314e5e3428476a72b1a1423f41e5849207929c9c0d900d604d29c8d38312ca19c448153838cda19a4482537d89764e0a42accf526fa2154755822319f14e3e1df83c10a7e109a9c6d2971fc906ee28081baa7170b8c3138260a71301c47de538785c60eea8c3c49b230d4e169c28485092e24f29c2c947091624ea973c53525cd49762b58485085e49749125383877e0f0404a853f08454e0625a9100910b14fc442510187860f04880537f8976026a9beccf51a123adc1088ef8a48f0efc1e09246a6f714cc9bcc57909d94dde29984ec9d9b150426883c10e0e05a428f4ebf9d7e0bf41818ecc9d7f3afc1878f62a6eb24741e38928a6e7254c4a283c712bd4dc63bb91c68a0715c428184dea11712848455079895a41e29b7c57509d94db627483d88c47186431153198aee4c62851c5450aa2428a9b5d35d185d4da602393678bb60f6a9b2c49b17b94d8e85d89289867002c00680fc909707640eb8386831702c40c541cf839e212a617cc2f18654d7e2ae85870b124d7c1c152d9808a4b629b0c5a703c94d7e19b83a8a6bb17d4101535b8bea0cdc10153598c4e1e129abc5d704a200fc0f24c8d80f231de3cb87cc986f161c2c186d10f0930be6178c37044631da617c225185d31ce217873f25e530ce6398c33045632329aac05b040d30be1188c2ea6a717ec101535180c208029a7cb9301ba26da9a6c6310ca54c8e01e809e9903016c1024c7d80b60802637c05b188b17d41024c2b9856311463782251901311610c820d18ed30ae6398c8d042631f2544ca892645131e2c2858301fe04340888c2b188a1b0c263534b820202fa9a4d34915220e2c587534987220e345424a898b0a162406f80db15114d1e1f784bea68b14a45ed53438f9a1e7c05f532d80a64cb29a0c23f00b64cfe2fd820483ef014c0fb533d81fe03e299dc0b501f94ce602b80fc898f107c26353378c6a09ba99ac699266717a4304533180aa0ad4996532f80b6009a996c5ed03e94cae34792fea65317ac0fa53078c864c1a993c6bb0d114c9641e922491d301ac47452258a464892991c5850b122a0c06e8b00a60f17ec3464297815a0a5c98382caa64316142c3931f8d1e1a2298ec5fb19114146828826ea63702d403080fca63314ec2cd43298a821ce2193c3290a020c9a98bc2250456340a98ac53d0a820282989c18d24f9030601a83c9201a0302988c02d1aa14c3e2ee827f0cc14c3631e827b1f05401e2e5930b200e194a94fc5e90b8e4a7c98550df8c6e17ec35990dea61700cc6a853098826405a167c63505320b3c983d25104dd37fe9838dff06323af2983c305060637b2982c0d303554c0e3388756a6030f7c245845a981719b4248845c8687302c603848b1829050e0a1834305f5300624e8c00980b121c2468c04980312442518c009817121424b8c0aa5ff18dc32c52fd80b2063496f52fb8832175402083d891d312244744885812a22140cd861d0a360f6c21151878a4a461a97cc5d10bb21cc297bc5290916163a97ac5290b294bce248866925e21d4c27b84fd0b1e45a422c52f19116223441290cd08b213d42c7518182a615e429a84ed21aa177c8c081ad01920f5c04a912103354bbe29484a322894bb602085d508320f5a32ec63d0bba09fc32e52eb9d32395434f8e92a5d30b7434252e782a613b2972c86710854b5617383b899eb33d411282190462339267ad2d50456084c67a52d5a5aa339a971c67d09821b72970ccdb1c6a084471152df807a028296ece191c5e084c72f52db824604c423c52d98bba07928d6c52323594b5e8948848a5ab087c75252d38492078a968c5750a5e166a538d2d1093e12a453852d192f612744ba477388ba1dc62a1858e8e1b1dc43b9870d21b94b3e2b5858ea59b15ac24e858ea59703c40778026a593041c6d0400980120f2a963c1d503a60972962c049009a13b2961c5b30b721a1a960c5a70d0d4afe2bc84eaa46348c48ab525da4ba20fa95ec14724154aee2a68458903b10bc334844f103a1d4a8f0d1e103914ae639f91dca56f15641c252b5886e009a959c63b08754ac62988428a55f333c1fa8e4ca3430e348d052ad8086011c27651a18ce20f7c21791a10eb503a694480e88aff0e142bf8380a557174412e40e981d20722954c579038e4a24285816f039206b427680af008e009a953c08900fa009a935c04524d54a9605780f6a477128491d5273894a49ca951c52b22ad4a867a7810d1ae54a7e304929d90161f3a94dc20904b94a661cb83b8a52f142c28d84268c17171c6a8860b03e94a56182832aa4ff4a54182927ea52b376c18c8e18a5271eec81d52918dfe0d3a5acc56916b145ee067917aa51f0c1c195528d897604f2945c16b21e14a260b581c6a50f182403c88538f2e214a90ac74524294a1624290f5885e1172829c14920a542f60b790f48efb1df4942859b0a1642f2942c559073e485690a839f0edd4a0e29b84b90b3948de0a49236a50310ec2b247fba0e61fea8c3c56f078e461a93fc3031bad41de0698292a0a715c483b4d9f820e367a7e9c1611fa6414a3a1c7430ee949f609f8174a327002c8c9527b8bc207a293cc00d003a0562888c569222149269248184a4ef05747e99150a4eb012c1ed527380e6)) (q (ReplayFast.packedGroup 6 0x4f1a907c573241d4d8602280b104fa4d8413a54b98b56009aa5bc4a5023d258640c909712c152d63288b80a9671994a4d54b19f7610eaa57c097027952b603080f2a8e71124a39874ea38b120c8e254ab8ada455aa54d053174d529e0ae905288d311a428f54a582ba06e2a51c4bb0db946ce24291b2a94319f4a4d548b885e522aa47d48f0ac936de6b28d0d020236daa4fc711233d5276836819ea9371c3c1d190d0a9334b9c1df9180a92f0f8425793a8a92b018412e54938f0e1e72a48c0cf03554506146828b0c964502a47c7451ffe0e14323c64708753f7e2448fdea91b1994868548b8912116a913c49b085e489aa44c31d1ce5521e2bb93c0a90b0ccc28f50e38a5e438aa41c4fd22c941261e09048a903126c08f52119032425c908417f89420b1c0bf547f878a1132a3ec271051d51ee3708b8ea8f31e6c3c95477819a4002a3ac6510e9d37563368dd4a8e70f1437685748fa31d7c2b241cf839e014c3e85471a3ea43d27b6c0c9019e4002439c0d310e53bbe24380e1277938467778e1106123db2a37c13d08da04d2a36c04527dd51ae2af847ea8d33fac10354278b4a509aa33c2591f72098a9cac5b3078216e41e19394a8cb11fc35d8478a8c702bca2f445188a24fae9f58bd2a8c305a41aa545f80ae03ca946c095251951761b882d50775516e209841104c640260269008a8b30f548ed804b0355515e1ea83d3202e01042ea8262a8ab01cc671545385863962a28c0492061513e1f48026a89b2d541c7832aa8970fa4261544987d2147aa23c15d23b95116100820300ca3faaa21c20500ca0d42a20c41320da0f5aa1fc3ab1cf950f61818ed0a8770f9481f543980fa07ec12c543783a6075c1454ecf86063b3a228c391071e2e220ffc1d905ea07fa226c44d0a861142a1ac3051e5546162089184a86705041a854318e8a0e12a17c0db058e046aa16c4670ac950ae2ed863b0cb150a631e8658a84f16bc32c542580920562a11cce325934b2472c54218e9a3eb2a0fc5090a160d42a0ec0dd08b5506e02b809aa8330c64767541784b64f3c131541584f24feaa09c5df2823011c1ed540f858e2e22a06c979058e290a32fc2870cbd502e2d485b70cb150261638e48a80f10bc2428671280b4bc43ac54038ce2037c87a5401871a281a9ffc485259d4ff62ee81e89fa70e3c7e953fb8162035a9fcc481027903ae07380eaa7ef09c41c253f585c642ca9f9c7d508494fc62d29030a7df178481853cd8d8e04e2808d01127994fb607d86e0a7d70e2c5d64af78f7e2bda9f4c5790ac94f9e17383b2a7cb16141f0903e89e715e427953e3892e127c4b94ee586323b929f0c3191c554f7e32a85c0a5c74b8c36a53dd80d63ef27edd0951fb549a60af9268a7b34f640e353db81da07129ecc1c9015e4c5a9ebc9111226009a856c427215a10929eac73f22894f4e2ed9274a34f125c1e391a70b1d4f462ec8743a5fe1d0c32c4fff8b0e1d147ff8384a79f016c10453cda02e13ca4f2c49713c94e2e29a938aa7970f949d453c98ad64a8a1b1c36305c242ca9e3d135278b439c95153c38aa206f29e0c0d3036105fe33693bd02fe1aa29dfc4a10cda4ef40bf908aa77b19b487a53bb8016003407950998a6e12ac84c4fd382be06147e987af0aa242dc855525790c6219485b88190eaa48762a2921c994f053c0ab8026993f06bc92b81b0991f323c64f8699194d4ee606681b0a76f0f04268851ea76b133c93c40d18ad61632065c0cb01a2009a890c50b22414ece0b18144a3a714248e953b182ce01a29d7c55903594eb60ec81d506a54eae1f28068a75310a421193a78baa0f6a9d2c0570076027a4f9c4a1093a121c4f953a38eb22bb487a53a182d2024c9cfc36903414e760b3808303354e2e0a98af8a6df14dc2558598a6db19445514ddf9bbe1662933c56f24cd4c5e0b7813f004d131e08184c6a0a71bc482952178a4e485a8ebc16123ad28a62928a2887f314941fc531386e24e2a1a1cc01068530162488c04a61f08a498b51378dfe44da8d6c5692359485631e930e9fd30e9490a46e182c23fa2266c4cd0dc121b61ae886c9ec3161c7b053018bbe4db2969c0592625482601f92d283bb149c90441cd839a0772373c6e70b6e16c434386e90ee94aee297936ea56b19a495d8756a2bb11f423d83e92569454e2c684a31086219c356503f899e40fa83bc48b07be11627f8c4cf0af211ce2b280b708e53dae2178ff09ec710bc9804f6189a20f042a08eff8e06147a1b7c36f1dd70b9c478c78107750dbe1b783bf25ce004c2d590310b7a1bdc2dc86591dfe23c4765ceeb06260c6c7654eff85b641da1b7c5bd004a16cc00d809305c221141dd82fb0f0208249cd85b3077e4b9c2de85ab0dee2d042dc868521263dac1b783131dfe3d847b18f2b053e1a544814f6b860e0bf48a9436f86de3daa8a9d093077e4b9c2de85ab0dee0dbc7c04eeb9f020c3c77549618ae6454a4a1c533257d0dbe47880d30356051c16d8293077e004c2d592e7273a40c41b7809307660e24422915d0362159c4a1894f12a2254c485893b0e7e1bfc97749438ca225844ad90f7128523c6475865111e14e7600985ab05b6034c149903106de0e641d9481d8dfe1944243881ca5cf15e497345758a5e15d42755397878616e41e085b309664e5a5a0c3730a82) (q (ReplayFast.packedGroup 6 0x17fc10380650a3d4d960f68d8a9d834d944ed4e019d820c6418d83031c013b06ad58305063a3b02ad5cdeb060e37ba9a6c1051a7531de349934c8f4700bc63b807881c702b413580e30f461f92ad4c7d70fce569e0fa800504dd56960708161037d2bae2968aeaa89b015c95251eb829247ac0ee4ec38dfe5132701c21104463bf26f8ce031be20c147614e0386320c0c70155a387c6109aad0c5df0f59567e21a847eab3b26dc1648b98ab37005c00e80f6ab331a6434f8fb4ab2f003405a953e98ef31dc0e65595907e164a9b5d36b2889564e3358f0cab231f5481885d7084d55d62a192d7a5ae046aab9d5732ae9099e133958fa03a07caac6c021003e00548bf41e3a0660a3c0f154b983a652e4818558bab163d5434b8f4eab171a6c34c8f9cab13124caac5587801a03daa47c7450b0e523a7b2c4f909fe0ffa0bec52d09fe05f41ff4ecf9d9e3b041878f649d9f0bf476755858342144428b8564ab071624916549182a2524222fc821216e117a887c365221d56060f682bea90742dc410867129061d4a2cec5390b3921867e894f703920e6c95b806104020b54430557f8a821cd2abed3770ded55ee01f81e6806300c405f557980aa0a740fa55779d623b2410c8ea6aaeb385c70d822f1c4555ceab98225044239b2ab9ce5104523922196c6ff0659150e2b5849f0b251166431886b104243342c985950a8613d422c5549899e5522aa8d17927ca552626986f6a9e71294a7951cb893e472c37054f7872e4a2c0d78c9f0362055c9ec445f88be117427e91e885eb0bd4198802703be0972a5fc49329ee20f4aa894be95db06fc0de84ff0a02153c2a8846115da1d6aa76c4932a921dcc41e94ec9e1b0e340f68f0caae31d143b6556d866e55b2ab7c0ad04cd4ff613f93fcaadb08e4100556b80be018c28f81970a66464a9c3c371270d37b6702831b1bd955a625e91c2aacf14e43bc859aa34b1c0c3bb91a4aacb0e6c54955638c7a3e0aab0c1a10766016c11f8204aabf03b459c5443869a16c43859442aab7241c0b487072ab5557637891acaab70db49d654ed837e06f427c94eca9ef208407d94f68ee71f043b9882509ea117aa5fc5930b2a150ca5f55598ada164a8fac493236346c441e91f4a77b121c9de526f8a4649baa7dc52329f5465e3859196a4cf149493353a582424e929cec53f273947de1f791f6a3431bfc8d04b578a4e2d5a8bbc52722ed42c6a6590b0a027404c39c555786c24e22aaac06b0c56109aaa9c6e50ded13ee1c884faaa8715b4295884121ca20fc84b874f2a5e0c7489a513186c244c28f6c50723d9545e2fd906aa7870584a8b53258926552499244fb81f64f0c27d51f581ba124caa185950a8e150c27a81bd23ea5072a5fc4f9297d4f0e06d93c2aaa3151c2c954bf81ba52fc22e49a981ba124caa18593071220f43ba80fb104219944d4554f8a460c441898b58aa9b4794a9d554ba5f601041ec85df0e6d552624991b0aa8f129497a5545828e2bcaaa1c4930b2646c441e50e981c253ba7e3c14923591dc624980dd0a5221a41ef883d0ee220847e34759a1d216520ddc0fb216e1d5c3ac8551037555062f086f6a2a718148a9553f851e40cc14544fba16e03ec1c884fb1f8554f63828738aa7720f42c955398dc21eec2c95537804a004c0ac542582825092a9ac62304c554ce30b8738a1cf439c0c155318bb21bdaa97c3130e9d07fe17b81fea3730e448dc552d89aa134c17d552ba172448aa94c62706ed549e3bb903caa4b1bb443851b98e7e4c0c8dc888d09f24334a5551b9a606223407091b8aa471cfc3ab552181c2475a8a8c7af21ca03ec4209150a9e353c4912551f86be21eaa87c0712a1d54761c8866b21461d5c446951ba19a41cc8a8d2a30a8e4542a8cc52b02ba0e3c37f92312146151c7e655178dfe3f32a8ac6250849544e29593c6aa231c74131507580ee41d2a87c35f031154361c89302aa17006c01083c101e611e28d8c82101f603740df81bd09fe46c2a84c15d037d541e29594aaa9071214a414f6985fa3da2a82cf7907ea3dfa30ec49d2439184e30e8612aa07034c0d9550185860472309c6130b8153d637694f4a45b134491654ff89521652a7ed4fd13a612a45ef54fd894a128c4ee54fb8ad2136a15ec2c701b60e4433582bca9f31d347d154f5878a483a4d4d4f5092626a2a7bc0dd135253d627f845ea9e701cc08e47718f8203ec412883d0ee2116aa78d3ed107953be3b6876f0cca0e243b981bd0a8e153c2c7916908b94556249856b0b1e20f407d882122a953b62a3858ea2ab10bc06e9154a9d7208441e903a8ee71f0407d8825107a1dca888c149222153a62b492a2a9cf0bd40a24d1f9a3e3b741088f10a9cb19c45cc540787ce147a8b6c56b280d1426284916ca9c7180c35254e1894612745eb54df892e2e3aa6ece2b041a38e2a6dc0cb02694c060259300a9b307ec034518da31a39b293bd277226a151c9e254d787be4bd441e882d904220b2a6acce31c56084471c54d3895e03f2a68c1d903aa0d5a355d2e50d55533e10b932ca99b3a3c3b28e76a99707640eb8380a99301249f754c78ab21dbaa62c4b310b9530e1ef848307f544660b0838b223153062ed85d909d552fe41487c5037152f65f08391171d52ee24280e121e94bde86692f6a0c3018c83053c78ada) (ReplayFast.packedGroup 6 0x177c917545f8e0e147a05bd21f016e517ab04c4b508ed3fee2b88ffaac0f38d41148e12ac0b1c143088738ac071c1438086dd16a21b6aa8fc15f2a3d44ae0a3912a95df2bbc72d51cb8ad6472a0bac01b004a05d49db56018a661ce2affcf05044a3bca7fdc52509bd220e306926e8edf1c0c4418ffb0edd45de0a39176a38f15848e355fd9c26089471a55fb8446384aafcc4d5099e327aafbc03d02b157d602583d4abe7064c39d8426a62f05940e293170335543e295815f2a1d1fee0af951f0ff63f0aaf8d1190ff61b82af7c197031e147aaf6d351039153ae51381611409239e24f88e6a28f53ac2459146a9d72d8c2428b5e90a753ac8e24661a5f219822cfc05107ea01e4429859ea8d3147c19f9468a08f1b447154037806e411aaf5c0590322026a3d6c3ef0f5957a626c8e8483cb00fc0f255e78a321cc2af2c7310e0e578e38082faabc316dc37b51ef87de027243ec53d23dd0f2e2e783cb10fa0732aefc5790359576603080f6a5534aa493355c180e6123c08b54b7a17a147aa2cc4fb0f4a41ea9ebc1530a6a067a9cec5412739456e338915aa7535704912539d86ea068286dc70321b520a62a087030eee572439847ed8fda20a298bd3a5035944760bd849f111245143fb911ca5af07b471c51e9991e47a4650c6950d3e32828f4c74d192541de8f49076a55320ac41091c4a4271c0c86451db85b60eca8e9c70323f140d616083b297ab1d342264bd18ce21d6a5e6c783262d2f06280817a97770fbc1e3849b1a86476c73f4b8b8e6655fc30191d2837b0e440de4b4da5ae164a560c073296d29561e38f3c939f14e42cc491197762f0452a909317a214aca55883f0c1a07745e685791222273c9e08b4c9223244483f8bd4922357644888ac11782295429594ab107a13ec5c549138b4a17bc37b87309223244c4888397206a2f345e08a552126435c5e851078be220fa81ac5792552272c0d84bc78a7a45e25e0d5d9214e2f345e3910717820f1c81a858b0992273c24f94591cfd441e5e39035139e127c8538bcd220e051caae51078a7e4e740d58b4d019a03549eb816306e6067281ad5d91222244c1b98541220a06c42bc8bcd0de22f342918bc70ad6469c5e08095220e484c28d814702a2106c81a93a8a20b150406480cf2bb601ec88290a12bbb058c86055dba2420682aecd09317a1575e29e8428abab11b434455d38bc251441c092b70dca1f54abe55a7a56e06c2a63c703298e559a1a6c1d903aa0d32801c745074a0e1268fc5ed0c6a0aa4ad3485fa0561f7480185a110bd076e0ed8ea9043e347a0edc1db0456347a6e6cdcd1b820fd465e55b99a523ebc1fa8f94996300bc65855ab8ba219629acd5c90da541be83793590e6d564e383836d0a823fe439a85d32aa51ba637485649fcb02647f25507858a19b415f517382ce45ca8e9d1d30a12051c0358a28a29b45348ab532382d20d540d0819d00b64c8aa58c0b701ed508669d8101199d3eee2c3875f1f7610ec2b2541982ce417a9f9d4b10ac94f66205805d07d910ee31f846508752cf62028b3ca62f14e42cd45f18c1a0772202d09301490f662f885f3080a14cc1ec50678c5a1c1c833530b80e2061a977c5250a054ba635c95c89f6350847d84ded9bda0c74a0c4ebd86363af292dc3071d9d43f61ca8878a1e7020c0479059a7ee009a7c1c677243d3dde25d862527e6215276ac6b72b91381e0c9803d04a6049ca0d4c45a0b251124fdc5cb261527e633484950e7e422c43189f7904242dc8b284fd0ea5278e1b3870706a127663288b789397010c9ec49af8a560d3a4c4c365216525de1cb83b691471c1c1ca837302d20d442a090fd1ff2174c92248a19eee0c3c1888ed528a2381a430c9d910c225dc1b98541114622844c4819d033206ac0b180590076009c06689ae93132764430897706e615044c483950e0e05a41a8835505ee55844ddc5a50bea267637b873693132764430897721fe262483f89fb13961bfc1c7917111121fdc4f189bb13d62674a2e89ae93d70d6c88c49e39396276483f89fb10c225dc87f8989071e31144fb856d0e7e1bfc1b988a311421e044fc92ef13c626bcadd90a1019a09c49dc857f0ab20ebc1c3828f281621e2430cc4513ee276483f88a3114205dc295950713960d7492d814724f24f1c4c48589072e53dc0e3928b21e615fc2aa910d262e0bec4f5904f009200f42d885b710c21e044fc940b0ca23b2c1b8872b076256ac42a899c90c327641cb81c913f6228c45083b9076e3e0c974886106e20b744dd899d2b2627e292dc9d9188a27dca8389cb06ba057c83f89fb0dfe1cfcadc830524b626eaadcc52b02ee276445188a1278e26241cb94f70356071c94592b7016205bc01380d5135d541e4ec95b92a0e20f485b89d906ce0e5483f89fb076e1e044fc91231375541e622950713ed311684989d88483090462255d18e061ddc8fc55cf80ce0812ae6c7030ef247e2ae5c7030eee55c2ae4c8750e824dc2ae3c5772acd57163bc9318ab8714ec42e55c188be20f2adfc3a11fa156f60b881c6ab77059c0418fe4ab730e6c4c455b78ba21cca81cd03910bd56d63b28688ab6717d46445489a91237741898de6a9130c44a4455b1887e0fcc1e455af8662080aad5c50b067a56aa186c309061a38a282cc33d20b156b6319826cab57))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf448c8481234223e20bac1b702ea152c22c889f085e15f445c8965127243fc1cb81c9117a241406c852b181645a4966457daba224e41cb82e70f020ee22a5c1b702ea116444f84850ad610bc44988cb0dfe501437f88930ee212142b5857d0cd22344295815f0b1e451441e854b201e0f7c42948d18ee2234429484850ad6163c41e88211ec603642bd88ae91a322bc481937d11f5232e3b890a911e9224e1c48771090a15ac0e48fd1115e0364295858f107a208422f8f630cd2214e89d88fa8ee312142b586710ee245b41c481c901b21dce22f953a8ee312142b584f709fa163c8b4916488b3116445c895288b3227c2dc85b30ea2247434688fd0ce20e5c8548e7911fa0e344854175836e1dc40ba845911fa227c4a884910cda4dcc961895301c21c0ca4d90d112160e243b94459836e1dc4429845902ea41fc449889e8ee71dccad24893890a15ac2c9883d10423bbc47c485388b241fc49a4459913e12140ba845912ca4dcc4814459913e12142b5817508b2164c41e88211dde241222ccc73113d05d646888cb113e116446a81750cda230a22ccc7311a105d6429889f119623442c387031b9612141df83c129ae116446486a50a7a180c0ba8095084d214e2dc85b311a2227c4658687293640ea3b8c1b7113e24349c2877110a6224cae592f111a9224e44f81b7121a4e143b88893122924ee117822919cd2456ae5893926e623e2449d07f121a2454294878105ce224c2b593ff107a20847b180e112760eec1b988ae92771e0496a9387072a236483a88f491274edc4a94853912624ec29494d7276e214a49dc90d2b9624564a2937311f5224e48688928ee324349c2889f0cca1dc4449c8cb29ae23223b8c90d0ee224ec2949385113e16e42d988530ea21a32429c9530e061d1447e877721d11dc64869385113e16e42d9877120fe1a323b8c665121a1dc41df856b25ce246442988b48ee31a3c3b88821107a4ffc9128529127d1dc6332890d238a52ec47d41b7913e224c4ad89571d7a06dc332889f09261dc4381877721920e24a7688cb21ea45a4ac447718cca227c24994bf1196235439f8dc8836f489c0db95cb11a906de2b684932b96254c482893923620e2c48a924d128a14a43b881b722a9489e75e84930e7e4e44aac91d726e620f441093c7244e23e447a924d11f54f1e24993b7a6e623f29c8c73f0926232c6e492f18ce2230a6e4c56b085e4bc44fb8753107a13dc2c74dc7909244a408b49579b92162c262801b004203d444f8893092616e42d5865912ae1c0c3a28ebd1b8e4e4446889510ad626a29c8c4931b9646c4a5f83892919372e32888ca92af16ac2dc86590b16131400d802101ea227c24989570f0a468c6e580dd11a137262c584c50036008407a889f112616e42d9907f0d06372406e88cb11a240ee63988d49b93124c9c88dc88b4717142d1495b92b6162c262889f1126124c81d88b90f0a3a3a4abc9510f0a255c4a9495ba076227c44995d10ada124c2c9883d123a24e439f895aa4a714f4213503b8042006c9294893913e22742b58485113241fc454889321fe224481d883d0e7e520c44a4893913a226444f848520fe22a4449889526e7038433883910ee62bb2639c56b18e541de37f90769d7b037475e5253872e492607b81c8a45b0e247e851e18cd21bfc3a951a786b21cca83bc66920ed44ee4868902837b03840de50af8c0a44ea846cd8b1b1a0aa46ce4ecf907e4ffa75ec0df1185382696893729c0b0e9c8894b598a56473a5a0c0df2a01256ea4188f892b3148c8d34957913e16e42d9868f0cd21a0c2628fa6927f256c486893e92ab3b3c75e83131d9d251e04c862b271d24960b28f60921b12ec92348dfa4a63a5a466c5830aee48b245cc70323f243643bb92c2913f2494466890d113e25542de85ab0dee1bc445c953718d23b3245cc8cd121a237c7eb88b8927b0944abd48df919a24342d585bd113e1bdc4aa86f106ce0efc0a48e051c120d8446f8f33127a0f1c4a348cd919a424c4ab48cd913e25544669237117123364668959113e16f42d586f71681233644f89550a4642bc45c86f121762d644668147211942be4aa85230292057c1ae924891ff0e34948489f877e4b9c01285bd113e0bec486909312ae0efc45c835d0a5615e44a19377028e4f1c466839703620e04857827923c1227e83f89590a661c1c9db88cd2c820efc97385330e0e4edc466909312ae0efc83f89590ada22e4295815d254615e441e937701f6051c93b836111be0d8c47f8fc3113d590e38393b6ac830e4447f53b78b1205c49db563f828e3f5a2aec5610aba147ab1ec5530aaa17cab1dcbf30cda2e6a9efc65727bd41a61c9906904dd58e62f09552ac6f09349f7523582be48d25c5c373171558d60818cacab0f4fbc39854c38016561a89fc3df078e10bca61913f08b558ce378926eac6352ac27b817aac5f0e24948562da4c209d42db82faac571b9c17d56298fee22248b856278cd227da9d4c4910cd24ea2b12c38d22d9588e445882523895886832906d0135587e1078f34ac3b1c1c313836b0e71586eaea8ea091471e044515317a62e0dd483e561986ca4882196c16116aa0cb2b0bc53315f1585627d8b30ac2702649ce561187222cf287cc52d21f1583eafa91c903315836962927aac1707540e9825aa45f) (ReplayFast.packedGroup 6 0x4a0e2fc83eca4ef1cdc49e88f8a4d31b44212525b8092079a924c5dd2555491e2ee85d911f14726584838f150531d620991c8986b1a5431884470ca530b66168225044630d2616cc2d046231d2913c33126a544f610c913ca3770864a49913ca36311b435d95b496a3134c2688b50a34308ec640519985324cda400c4d3099e55023d0c8010f42031a8cbc555036145b628885050341459612781e6a2ab1b1c32c513d8bd655e289dc04126cd44062e382130bd6182287ac3ef014543a62e886c30c59432e14f94cea16b064cafb5075866e31f281dc6370d0d40a63688476a02f014408380788563133c1ea405580aa0ac40f84f87a02e53242754f838cd6422a7b9c5270a053c460ae92b89d5716942d38684980f12942548c069bdf133c9f44ded8036008407949558a4a432a3b5c5190ed611da482c9051ade3e2c2218f9288e3161428684710ac924164828fa3088235e2482c43f088e35ca481c0b501e524065ef849b13b923f600b801d01e523ee92d895491f337b4188830f062637ba177c3ef05dd20ee0f8901d107523d638387030751225631a82a901564cb480e826e86fb0df42b240d181a205d444a8905118719f4ae54895920624040ba80d11d5623f425688fb0a5212d424083c30b7a0f0401085ab00364b3c41e88f90f02225446180f323ca11fc47a86b70e0e0d9c457c7390e6614cc37b489581a21e040ba8eab096a225425688fb0026006c87f88af013a5152755c8f901a23aac482873f120624047b9817507860f0423c8f1101da230c17384770cca491c3c088fb25ea20f485b90fb0eae23d41c4836707693dce06889031202491c47d849711f93c460688f11248e23ea788c8951206240406884a50f023a3a5acc175096312c48e140d181a2240e84988f881a3034447c48d98aa21d86328954281a323642d985ab0b72240c480817507860f0406884af08ee1a1447e849d1d1e1d843b28743205103462d985b91206240447d817511b20f041e18f110d0a11dc47e80d1107a42dc75e812b120a2d6446190fb11ea339e1ca8ce69e2316ac2dc890311fa1964328877b1d392d6646c857d02e923664818175078616e41e085b311b223f426484771e221a1246cc90302ea0f0c1e0802100362364079847f1d7a3c4447e48d9912a240446c8b589e2319447884b598a8623f246cc903112a3dcc16488d912020efc1e0884121ca14f431589472c86109c45788f500d62d627b9c89511f2240c010801b1ee63e0c0794f739202225448188fd0a86210c4338f729f0714f448084a9077e0f041cb839b03923f4447a80d9115e3f04420884921ca44a4a87811d2aaa23627b9c17507860f0423f8665211623f27b1c0d929e53c460ba8665112a2404254856d1e22210c433867d0d520b0415782c911b20e641b883b29e23164c48042af926a23e41638898824b02bc092846d2bb1038e15780e29e1b02bcacb4ea5858e3a92473c56b11cd0f2e01c83ca9e0b1724ad84ef98f024e1a4acc56b12b132c60358cb09def1de4a634edd8242518a761c4351f0500de2e68036848b09149ad4dcb8786372a75ed39502e93ad69cb81748c8f00fcb1b428985124b6205cc0b90c8d3aae88081749d534e040ba488589762212753c52b24d13a9606f93be9d3314ac93b4e7982c23b0a0bfc0df02fd394ea2d94569c1315bc8cc4dcbaa1605d26dec52b2269340e2d285b10e0a1864b0086f699f31e0485a4cf7893e55d2673c3670765302e390938a94cf1d1c8cb49f58af20f6a4b2cfad1dda08ac693495b8936129c3294957808e4da495882ee92a33a743488e96927f24fc4a88eb504323b724a8c213041a3d1a49fcf111dee0894754468b927e2544345822f045a33e24a8c93f19ee3bcc1188f04927f24fc4a88217043234524a8c93f1a06087c79a493f842a087410d8d08922b24fc48a9577042a087475b493f927e57fc11082291df124fe7538ea5045e3aaa48ac20d0426587a485cd1904223b42470c5a72bc1234624289f4919b29c44bc8a7b094229ba465c0b5039122e674484471cfd227e9f189790936299a449d2eb11261a5434c8e909127394c3488e50811f14fc047819a90a71fc416647ef859a1fbc0f9477d87de0fb23b8cea11d1e1a4c74e468391ae147486c457d872e03b40e4454b8a82458a22ccf9d1f461a447d341b7817a44f20bac45902ea06dc4b1907f125906de3be85b90ea216cc3b886830a9605d40db88cf113e008400d890101fa03842be477d82ea1cfc49681b7119e227c1ca89012a42243a3b8c54b02ea24b439f81b7119e227c3b88389072a240448780e102c21bfc8dd875a8ee305d449687810a961d440db88cf113e16e401085b300364b5407a88a501ba2404346857d872236f22a5c175113e19c448041b7836e11668498811113e16e42d985ab126a23343a289390d0619a448e86590ca23a620dbc175125a0e5c0db8021003649220dbc175113e16e42d9801b036e24b487f839720fe0e6c45d8963121e240434682090ce20e3478688e106e20d747b941b7836e11642a595cd1271152e2d585b92ad2196444f83bf0b661df43c1868312ca4a0c70493830ca23e3a22cc9530efa24720dbc5392c8655a444f85b90b661d4434181b7123a254448583970f0619a47c3838d11f906de29c9643212623348df885d1212)) (q (ReplayFast.packedGroup 6 0x257e1b687072afd25764af895d004d2e7e0868e4896d742e4aac47bb8dc21eeca7f4b218bae178439b4ad58c8617e43464a6d86e63baa15dc2c705751dd638187749297051c87c494997ca4f2c60d928f182e252456a90ff215229b45e1852b25ee4a424a4c94910c24f2c60d928f182e252c60c84a927c655624a5c94910c24a3c60b93cb18361e0477c8b21173e0e4406d894b14da0dcc1db88a31321252e295815d06c201c47ea950892934f2c60d894b12922b541cb90ff2152071c9e3857d14da2f0c0ad910d173e304437f835d071a0bc439f90eb260525269e58c1b251e305c4a48a6d0a562dac60c8b9f2a5652aa5b5d3cb18364a3c60b8eeb06ce15b49188bc292934a3c60b894b129215041b99105292206c45cf8567286a22348668eeb183216346018b6b012a0b6caed8135027a3c34729862b271950d69e58c1b21f6448c5e188a3183150161c8866b03754f8e41e84fb173d4f2e83f8be4a5ef0e345cf52c59e8a0fd4686528fa1262f928adc0fb107a52aa27cc4fb107a58c4a55888d09f241cc7e150afa5ee223222dc0df08b542ae149828b298250a21bec0b906f9152639f86ff02c20e3c85588871112425c3fb874f2a5e4a3a175c39101c2456a0bcc2eb0a9205e24fbc6690e7e15cc328842f13ee205c43b9472a02314b403b90ae9f0f4b147c393ef20214f1ea7b8397299511c6031850d0aca11c4a5846e98b120beca9686e8a6af08141aa468b922a1a2c01f9032a5eb01140f352a1892e4bd2943c043007a04da93dc1d303b23802914cb0b06ba286a8a6c52b2299164606780950a7e1644a4c93caa3933a8c18f8de8a31f4d4463e8134a28f014c2f592868b3f00bc2cf501d87864072885c3c1078611dc0ba50fd8c861a32826c5072bcd25562b7895496c3451c5b98b69092e2d8280ec3c1203a05d26fbc39114f937d68268df51bed4136a1a8df586220bf46fa5037a9ba396280ec4b508f13fa624c83c708993f9e01f935724f61cca77bd60d09d5398e04c862b04c538f60a490f696a717845a94e19a542348270ac42f1c11377602a83b29bb7376cb038e309bb7376c736820f1c45376e109821d1c35364e664821319952cbe25492291f812ca613c92b6960f3f2c7e14b0389521ab24c8c9a1160e2644a44800f209d015602a8b2f072a0b544d08b03160e52249f485792c712c1e4d090fd24c616a4a289380960706c40d782831603498c9c04aff8cd64d22577d2d1263205624d0caef05fa268418783131c3253247314aef9cb62bbc18283071bba532473949a19cb60c446ed4991a912209e9f793e88fc703bc4134789a99224f439946678b5a16fc37b44658b6240da156c4fb0cd6218c35442ab934219444cc41f9870241341c24055965e015494490a903f209dc1c0904f278d07e602a90a925122cbc9c093e9209e15fc886918e80ab3bdc59782d5278e4f8c7f493e9028e0154273907f0f064b645798b2916060e445454055a31e472416a8b2f278e4f8c9f4926306421cec7f482db05ba07e470a82ab1c260a944c88b0715fe128471080551b12442ca4d8e2716120ab4333958e80ab0a94ab7901d00a90aae59791c927c60b547f493c727d21cec931832103f238543c48d89055611923c4c2db277252b2232cb2f23924f8c16a8fe9278e4fa439d9263064207e416e8b0705b6264457f84a11c422a0c0688e1518a2313c0a094cb1b1255bc06e87e316021e241c9875108ca0e142b1847f2b4e4ee406a944e88cb17ec2328eab1fcd07e61878e3d1cd207343e3902b0fba0ab40fc8e711c624c746c982ab2add4fa69f48e1b063237729f4c30f0622375a9f1c2d5278e09dcae953c7a7020a0c13b95a6a7034e0418d83131c354e06739830f1c514b665828a8d07222cb28e4d10d0702463e13c81b09fd3399c1878e1c9def2cbc1db4bcd8e8a463a597c2db05ba0b541d883ab23922cbc1b38ef7179a3cd40e3816f03924a242ac85390b3a4adc88690b12702413caf285a90b6212ac3164b2f86e62cbc8e482d520fe0d9c79a4b2f87560d6416d82dd05aa0b045978a1913222c1c58292d91f82210442490e5225214ac87881c902b603640c2912b02352cbe8e483ab07620b6c16e82d51fd2072485495ed278e0e345978b2d134612a471c8e8f0566586a9e3c91113262c3458784a90cd6586c7474e65860639929dfc66b226e4d2688f908aa3930ec4a1f4f35a692472457d4087810e0662764c5630ed211fa75bcec9044e08b475b4ec99e6a088c76453b781be456a084c10926e54e5e1eb84f0a72b03b409c539182ca066a8cdc83d0a853cae6e392249d5f13643a744739f7e05748cd4317a16e4334b18430b9ffe09d2180c47303950bfe18583011e5a0bfc75c4301862e0c04757430b9e723ac41858f2aa62f150498b53878a1e18fc87052078a5a453c872920707f54e161d28b32a707172401a83c8a70302d407b537d821233646cb81071c9d0426084810b022632da084cccf0212363a9b9ce4f19b204346a142a98b8e08ac6a8426f8c6a0aa4137535b843e0aa40e7c02b039d4cdeaa48730a65b14cc28f52f18e7e475a975c3390a3d22e645c8d42a5b32c1c2548990a07317ac81c52c38ca22fea95cc1fd06a94ac61e081751d5237b433e847e9fc73f8c3a752ab8a164aac88d521ba4362102955c5d30e71) (ReplayFast.packedGroup 6 0x599e6678e510456385a66ace4b1a82043466a56658ae615225cfccd3173e34fab31c98510c2529c4b851d9a3b20722847c36d211d59863908ce0acbf1bc40ee895514d159760ee8860a5d70cec975565b8ade3f7a8f1c3cd23c5596606c9508acaf333c72683f51ca159567468e57022633829cfc169273d594e2b989489bbf15dc6ef54b18e7e0e44a58556395922b443388aa8991b00b411583f7191a0aa219fc49d13a909fe13f9562867b0cf419f565191a227f2adbd5b7092e12145ec564faade2fdaaf9c5070a324be2a6fc489093e2fbaa26cb9129be2e5a602c12128990d0e1a18c0d183a120c6104c0198023012ae9c03f20614bf60b581c487b300f4ae9801720ad0ac620c80410c5a0ac497e83d896bb189c312809e8ed711dc3b583e716b956de5ee848317dd432e008802302b118068658600986b1764adb4857807a57ca168c49f16250a8e2e482a30d2a040c61a885705a159062fd964120d53fbe35b8feeac9b0fbc2644fef8bde3fba811c69520450286050964b80b2417ab24c03f27dd578600081f48e471c54391840d2bc1591e02995e6ac8b53243995641a07a4d4ab1bd10d0361418ea5b906285d30ba406982ecac6b178c026903105b207a2b18c1930651589609f818f02b14cb6267932cac471bc443049138b6217dc489559d9636567416189dcac43340c399561f977248dc5fa561d938648dc4b854b78b1252dab0dd0bd039558362fb868c838702d40e180fcac0f1694346560184b617eca0b520386d6480a063d00106a5030e3cd80038186000c06355ff8e0e0ddaafccbf7246e298a98ad193262957ce8c9809aabcf00ac03c55e582223362af0c09f01461504a0c50cb8a0e1cc268fc7dd1a3d408e865829f204551a602d803b025e51a299ac3ef09850f5e1f783d6a53b4a7499a55d981fe03ca919c64318ed031601980c498ef09e4919480798ee00e440383c893cb107c4f255d383264b7aae7c02d26860aa24f2c6b713c956a6112829510a3171c2f59101109e214481587c903ea00046a8433f867e147aa34d5eb013e102c20e946893c32784603c49f180d27be1e38b3691a323444f7534b852a17ac304880b2b514cce3489332a5574d2ca3c901693f7084c880929d13f5457e002807883cb177414281e4952f2a5c06347a1806a111c3d092aa93cb17bc128915e93c3278424e89e4ab9b155c0d855b1832606aa4f0c9ef09462782ac4d5890f31569610595b2a69702a49a554bda97a2b12acbcbb9172e07b458c558f87de1302ac4c7dd108d3fbe2368feea8372c645fd82c5172d302601d941a980b3014604849918254d3e4b88a5900ea286a946d28d269e036c07089d6a51b261456480df1551164625d8591251956060a48527083555ee3288ac6a03340648cc52c3a5862f9aabccb7d0ca22db28eac0730a5a453c87291d4aaef085c7565085a10a45c2abac38d22e142461c881bd0ce24242ab7cbdf078e2fa2ab6c2c705862caaab4c02708564fda92ac6ff226e49544f553c3871e4f0aaaad123136d54ee3788954aa7354e44ca807713a554e6039807116215396a72866b0cd22e4aa72d4e517e153ce21594f2aa6b22243fb887aaa571e04b0e51d5a3aa43e20bcc48d0a5a1bfc0bc49f7890e27da0bcc66907be05e28b5c70b05ee45aaa92c2c52b01478e25691e327c94e8e338848901be4e8aa90c2dd076b1e041da52b985ba23c2388c71125710c062c483008c3f078430f550b83c20a4aa80c17501da407475e54f7878a42b23fcc7eb0ff153ce92c83849b9312146e4432d871e0cb29acc77726b110ee2af843aa78f43fc9e3515da21645729c1c5552bf10aa601682a8a557111c9c1451d8a3a4aaa782c02f1e0953be030956ca58f011c8c24ec3895a3b0a17ad2c705e943cea6590f29777135c5dd49bb8b6226ea1ecc5a507b13dde1058f76a9db0e8ca185435a86a54d2a16c1972be54d668859358a1b71ddc86d54218b0a50b221dc5570875076e03581daa49f493ca1081072c69478e28c870b23c533060818cc0a9bb059c28f46778cee09cc21a54078b0a1c44a0354db88d6147a8b4c67122d1181e2178606a9af0b5ca6d54cf893e5532a63c175096a442aa60c52922ad181e2418606a977133cb1047b3ab361eca238c58908e14a1633e937088e31c1c2385169890a45a49424dd58d12037c6ea506f8e0e14cc1b5906ea96319c4b119302a95b133ca609026a2d345a42c948158ca2205289fc525090644fa22dc49308b5525e382870127bd524ea278354a91b189483c54738a16147439854638c4a14f483c447188e22012643c1ed190e5114779545b82ce01ec0d05455a17a0712a27c51f1fd6573aa1fd0b723e550d60ea81d304b1014602887a28c3f169430f941687f30f7c24183f88f730b643dc53e38f660bea8fcd1f9074a14740e553cb9c5a394410f8ccea5ef0a3497a828ea563038424594eea51f0f0c9585011828e54920bed0f9094e05f240ac49d0d511a9e32886a68f73195c30f86dc88e311c428f4649a02201dc3dc8814886b10d4324524b8a7e0254a4b50eb8ca215227eace9d050e3532729c1670341306e92b908a855b0b1c1564c198d3e3a1a60bc03f051530461b0924a98071bfcb124be5893a556215bc2a1056e1aa25e6c7330e021bda1cec77b073a2f325e1c4a92a71))) (q (q (ReplayFast.packedGroup 6 0xeb437f838f06561fd430687a90ff659723d4c1dd174d0eb661386f123810eae8298bca8573294c51089791486284453e86ff03da0e2c88c82c301b61fe415c411583120dc41ac89c907320e541d683ab035e06c405e8373149e267c1ac8a4f022a2ac43d48ae6822b0d645278147022a2a144de8b8923ce3042542c359149e1ea6b149453139904565d689ff00e20b0c06d81150f523042527ca211486284453e953514a527261b389c8933f2a345828b0d133e3c445964a4b840608042d89044939327240bb818906e206bc0d880d520fe4e0c2bf827904fa0ee43c0871b0e5a1cac5258b05133e4b64ab68e4a94974dac42a8c2b2bd6417c04d49c986ce06241b881af036215fc13c827d07720dcc510897914862844529938305860e2c0f6872d26d63bd20c4c189069f0e5c1b8839b2bda072494581f9069e4a6402a82770fb2381ca6a43b19af21d346bf434fa1e2142c945839721fe0ec43c08721069e42c42ac8c9f278e0efc95f434fa1e20e6c1cb83710b5216f4b4a80d5069e06aa0c4c367031127160a3951293274b9440a48e7a78a36f21a7d4512d4d06261ac907f069e239c0c482db260a4f040a385790a56544c5618abb157a1cfc37890f70a062ae43258651149624420c4c37106b2264c4c18aa7150a062456149938a5652ac41e856d231227144c98afb09f62c3a4e2c52b295620f407d807100ee26d44e889c5072250148dc81bb2a1224444e48665222d239e1a7907f06e20d6447382db01a64c149e081470af214aca8988810e7e293c1c6962922e22a2c555c5f1110d293e5568aaf0de243dc2818aab0c9619445598a4b8f02528a440c52b0ada2b8c0ee88350c1a1e3c41f88810b1e01ac9fc48e7869e41fc1b883590a56239c79a94ab252220f458489a327da2a42473ca1f165258a44734a1f8ada5464a8992a3231220f403890c3138207b41c58305064d0d3e1b9907f069e28e45048a570e7e29345278a1f05b64c149e081470af2294429186f121ee140c525864b0ca212bc67c8910943f25bc4b4c4fb23350d3e1b9907f06e20d644b493052782051c2bc919324fa44741a78af3143d447650a9401141e280e8b888838de2220c443434f86e6051c9c1907f06e20d641a78523140643eca9a8887147a1834378841a9407148c2b68a73148e43dc3788a6909be14f4415860d218620fc4f593ff0df245e453a49698ada44745018969143a533c511511d8ada0acc5038a1512ce500450681ed0e7e1bfc88e42b38ada5ae427b82b32be2291ca678a3c85670acc4be56b9a46229cc52391cb12f9239e4c088e715592ca656d88e7131d1f660d58b29035d0d3e5078a79143e54d452042b392da54d44b34235936a0e444c141898a5652ac42090e50fb220f485b873f06b20b0c0388c1103120c6428082350ea60acc1a75629aa3e0e34b14553582c254d487d5401a80228229b5cc7d26d55ade10c8ccaad6b599c112822319b53c4637f8f10accb1944b3256b38aa2428c15b81b89ccb4f8471588791cc94f869f08de8ad6337b475e56afa0021c44a79544385ee510ab56d4cb051e0a4c138827303be1704800871093c707fc4f156918e0e5a42b55cbc314fd5aa6670874d19b94166a659058a31314ac0ae918925455a9e145829304e61962873c52b02ba439c951511781b2445ab52c4a915b1538e376874d29c61cda6eac65124392b7607f80f91baa2b72915c2c92455321e1618c86ad471d5c8b8866b154d5a86488923114015a7ea64964903315a5e9ef86772d2d5a6e164969aa21719ac8f946858b6616e4342910aa22b445489b569381be5a4ab4ec4bf027949de376814724ee067ab4dc2c715f90cfe254833ead331cac42a440d8e321032355c58d0946181435553138c1e49ba7a5c6911e95467e382919e9fcf338c72c810d1a990b8e3bf862705c6505c2f081e91fce002c1049312ad2f07842e04b2f80e20b245975695a99605ac85e962b84e207e28eac4a523a91ece3d9962aad27124c3388772ad235a241aa54a38c4a528a5e8c6ff071a2f42b1dd4450406133c4dd562dac5a07e2b13c843058a219c40a51d9aa022262527ca39149e29343388dc8a00709ec78346838d0647648015621890e589ab01c68f2c75408e10b9022a8d3090ca34485184262142a20c6192c413daea208c749cc70dd47314c0189063daa1a1cc0106854cce2e193328387017c0e154d982e6536233bc7490ced10ee2ad843a9813048460453878f860b8c052447182e211c2324c52d0c911c5638a9602a2d315ac8b45147843e451a28ac515270d26ee38289ba8d17082c34541cf843e073aa92c2c71605445688a9524a40f481c420568f892e274a9cac4b5272942161c69084ad1b21ec512487f89262f8a18bc877062e21fa9a2c52326895a2e07c8d96ad13133c299944ead0f0e9c7e85685894a127c5eb5683845e085471a50c78a4e431ab3fcd652cfe3d627b5c3c70ade3daa9f1c80527c533066608cb4ad03347465a84471a4d59fe2238f44acfb084c67e4f6b87be3daaaf4cde92bd23a8aa40c073290159ee29680730936462ab3ccfd71221594e2b89652a65f4eb499780c6acef42dc8b8567597660d7c58956738942129c5eb567186ba2ecab37ca6506ba2ef2583cb07224559b61758b98acd742f40e356699d56224ab1dd4e52c75) (ReplayFast.packedGroup 6 0xd7c11a962f2a4108d61af82b3046a1bfc4d783890a5652ac42090e52a1e2efa11ac35f05660aac83f873f0dfe14ac0bb856d022a08d41cb928b07662efc0fc87d9065658a413b827904f626e40d88651221a498c765435f8566057c2b682ab20fe04541af82dd0f02331c4c788d311aa0d7491b927315c62b4c2bc8af10c4a4804a4b851486bf41fc15582b306be14aca55884121ca543c08a8055177e0e5c41c8ae906ba50221afc115131e28044e0839721e24a2c1ae89f107662efc0b781f90ca20b540f6820120050ace155811505664ae437f811506be429c2bc920b119a06c405e841b0c3e0e5c1d982790afd187e5098a0d140e5004163865124ae3e0a20dc579214e259c44893c686bf1cfc2b6835f022a106c87f8397039223341d98bbf01b21f640a3955d14822c2453b441b8dfe1fe420d8aaf15c225241c6866b24820b1c9a4441b8e7e1bfc2b68523244a451441f838d212e2ab455986f128e90d7e43085230dfe08d487f896d119a0e348a24235846a2634936898685670aac83f835f05660ebe08a92b886bf429c2bc8a15117a4f1a159d07f05560acc08a835f12ee28545748ab50a822b74a2e8db70b0a0d6c0f685811e150d7e159811506be0ebc3ec857f04ee09e40d88b0122190d7e2b683b3072e20e456d8a1515d22b8c24f85411d4a148c378858f0fb6256441f8ad30c1a17f420d8a910622321a159c98f21fe25f2155c2b3055641fc08a835f05ba1e04a9083890a5652ac8a8883d01f654241ae91cf020e3cea1afc52b2a3252ac41e883f01f620643708ba3175e127c1ae92370ca2544c5d49543028e15e490e80bd03650ace15982ab0a5641fc08a835f05ba1e04a908389252222a445389a3246e187c3bf86272882218437985790a664f7c39c85158a2a1b521afc56d0a5606d4a8c96a1295635fc4f886512146550a159c2ab06be41fc50f42ab85660aac83f856d0ffa15b40b081152d72148427b882705ba1e04a909605071247d444f86272c161ce4a0b8701115e1cfcaa691dd093e28f2457c8bd2d2e29d244fca19144625a450e4827919a5534b558a468ffb058408a90a7257201545df8389132217f460384c90b26393c41e80fb0dc206fc081954d17462e745dd8ba88bfb18acb098e630132402494b42b3855641fc2fe81b5056517f62b681150ffa429c2fe85231292127c2a1954d107a4fb45d445fd8ada082c91894ab107a03ec3708ba906b62bcc3788e73028e209a155d07f055617f42b688af12fa25cc4ba86ff0e7e0e3c294889f228922be08a90a725722efc43089e10712489441e86f1216e45c44f8895913cd17f683f820b022a26fc545820326ba17f42d285b1115d26fe83f81b505661e04105907f022a15044df90a71376080a155ca4f055636da5dfc1151bb90aae527907f0f0215b4155897d12ea43ac4bd42ab8ada1e0408a90a700aa0aac3158e63013240249c642ab93460aac2a44a4fa0fe04541058a4f177e080c545c1b515160ace1ad82b29517082c08a8a8b06b63c2c76881ed060639e44e04a4fa0fe1e04527897d12da49541954a4f84160454add8201137f15b408a8a4f138226fc87589b8949f293c5008e5386b654d2527c1ed058a0d6c77983af149d36de08a8055077533066db8cc1020e043469a4cfd9e1633f41138eac9c970d7495e81849c0719447f192cc933b16c430c8705133937de30c953c979b2f3439c4ded8102394a510c6f11ff508d65108981071a08d26bfc9d1131e0e2c4e046ef87820f0c0ba8ded28c9193ea8596ac8c9b503c48844cda99607840ef956885e71bfc39f85490c9a193cad687e1109a0bcc37784cc99f3420487c4cc7822a0e5ca904c17822a48f25e8c53d233d2efe382853d2a652cbe1078cf296533b9c7bf82271a452c3e88f91f2961b2c341c6838f15612c369f58ae696130e3433591148fdb4ef43f6950695f73aac23f4ab99e0e3c24a05953095171504b4f87330e6a24f42844a8582b63f0a527c1ed07163c0a510c38f0469272610e8e2c8a0f141c28d81a0933f15ac2b4894890f705248a647fd81aa05440d547fb9f824b344c347f9893e5a923fad35325ad1ea606c8b2e8eb7599cb5a8cc90462388a2f8cdf714210ee66ec82191bc50eae1dc83ab1c0655da08ad09302291606101935d288a16943829336899734ac68e84d9198d0ee61d58cf3041a33f21d5cd0d1c063aea1a7d2d30a3d0cae488897b137e58a450042b9803a58aa0c4cc172a7d04561a78367022a4f042bc8557260a034c16d818906e241fc1b982b907120cac5108a8d160a2c345938b2d02ba1604265852703ba1cfc37f882b216e403c8918bd10eb60f745958b250cca5822195c32b0ff22842195d19324f20d6419583ab175a2e243d4967710550eae0ae918f028e0d641d58bcb17a6149c0ee882b106a42dc3c79123030e244403580771eee2efa1d5c3592a6a309c0ee88350f1e21b40358077027a04d4a698c0e8657294c53e953514850ae61b9910d0772050443c878120ae16a402496a6822b06241b88359022a159c2bc82b907320e541b98a4f0ffa1fe40ae83ab075a52a40ae887b0ff61fd42f88860857304542bc856703120dc41ac910d256e0bc4132907f06ce0dcc15c832b0ffb2c3491b8b2686570cac3fccab115ce2afc56f951f0ffa0772195c15d0756)) (q (ReplayFast.packedGroup 6 0x19440ee8ae3046a051c30f8c1105aa2a4216ec52b0ada0154383839b022a26344c08987131e1fec24e86510e7e19ac41f88430c1a425c433874f29c614ccb2e42bd83de01541cd82dd057a284216ec1ef0a2a0b7402a839b075a284c50a8a0d140e19ac2d1886310d642dc86691f309ee4b321d6c2bd00a90b7602a839b057a259a159c0d528ed07be02a81ef05ba1e0460b41ef80aa0e741cd96b10e0e17c40bb864f056604541d684cd0af214cc3d481470c3e0b0416a81ef17422eac582865113f201c41b08ba50b0a52b4a5d8d1683df1cfc0ae91dd09f613dc3d78863030a0d840f747a98a6615e408a8395069a1ea49bb8af90366510c2ef80d5019a53cc80085af13c5133639f84cd17422eac5d38651083513360ae8fc309f61f14415888f2246077461243ad80aa0e74383864f0be205740bb82b3022a2eb461480db183e15cc7528c230b0a133416a8b2d00e20d841d685790a6652ec66944cd8b0a01541ce8c29183e19442508bad058e04541ca834d07365ac43838c170fb2133c2bc8533295a36cc7a488fd277611ac26680cd20c51f6661387d90de205246fd8df51bf2491c92247d982ee309c8c992790de2485c82980f300d601c46da8b2d05fa1c7413196391b611efe0f5815b06a517c63df875100aa1c1c32782b3073604541ca9521057a29eca068a43224619ac06d85f1111622343f59073057e07ac54283548f7f0acc02a907f057a29f2327c2b30c9e145402a8115072a54844fe89ff0e7e26f48918391110e183484b81dd10c215e429989ed0ae61944a978c97295a3dc23bfc2710175193e159805512f20af61ca811513120b543b042b3857a0acc2b6864f00a91336299834d0e0e42ac59090312042009c2668271284e0a3a327c395022a42cc3ec8bbf028e01c487342b3857a01543838115072a5484159864f0a8205a43b083550e225582327c73f0ada29c4aac883d107e13ec40c9097147a29143288c730e9e54bc51f86ed0de2161452085790a6608d4a5689430e6e055c8c28f7a856701541ca81152a420af438385150ada193c16082d50ec2288c5388a7f0566291c53995590ca220fc424884322a6206484b912910ce29a483d95250a7a0f8403586030e6e53d4213464f8a2a01541cd8395022a5484b5882bd0e0e26245388a7f0566291c53995590b0a036c1638651107e21244218cf7103218348948867017a41eca92806b0c061dfc53c85790a6608d485594ad0e6e055c59090310de6193a3bfc6f12cbe53ec29e94f6857b145402a877f05791ea62998579069a4ddc0d98af92b420f3406a80cd0de65aba3bfc395022a42cc3ec8bbf028e19361b09512857b01541ca81152a42193416a82bd0ec31c1c2a08169221e21141aa89bb190119364c482bd92fa25ec53882bd12d9187e08a90b28a2b0e7402ad09300a90cae32884a1071a0b1c33586ff18350ace5398a7f148e3a9453a42ab871a4e8a0dccfe92256499a02ac11500aa06e495c82b3121e2f147f082aa8567015408a81b92572244483f832b0a2a0aca2d1c2c70cd6205228ac39703921ea45df42b3822a4ae448890ff11620acc526432b93a226d44e3873f0cd643fc4b7852b259a20f442190b710ce1d5c40a8389206906e602a907f03720caa20dc6f102923dca11ac579046a06ca195cb8917a61cfc4e68abf022a4ae4488864d217e19ac445886721162f1211ac0bd28fe4dda0dcc055022a06e411a832b257224421d7c07306bf0ffc2d183fa865715b42959157107a42dc39f832b06be2a9c3b08b8486bf15b429591571086219c163866b05e6422c55d432b930642fc4da4235875e1cfc4888235065628241798a38865712a439f856d214e0cac5c38b850de248943288fe2865712a4163866b05e62af455d899324490bce25482bd8e7e2dac85f4235930625bc4da90bf111a43348538861138e127491241b980aa41fc56189d1171a08d452b83af1222057406d8fc1107a03ec0dc88d9179108d64e88ac3171a036c2b681152572244425482c72ab22d3441f80bd0c1a06ac0a381532c662f3a0f7cb2b2ada3e0c5914055822a07bc95c8055046a0af41cb8bbf2c522eac06882b317410af608a81ef257208d483f89631852307c159c651055704541cb928b278e07e41d9910d04f609dc8278eca83df045495c907f046a0aac1598055161a07bc39f86ff02be511c7e68bab1742151c87542ab80aa057c11a907f15ce27fc6148c1f0ca20d742b983ad0af22eb42678c1f185212840af81150dc20b1c3df87c121ca20943d58aeb1dde41ec6078c2300e248042c28b2d204e0b5479b4055822a015495c8235055643fc53d897914de290ca0693be8557015411a907f21fe29f202ac11525720aac11a907f161a0acc02a81ef8e7e2ac45728ad72d460b1c57f405580aa2e84b328baa80ab2c348b88887111218343fb832b00aa07bc53d8b2b183a429c2fe8c252a7630320f7c0db02c245c444690730382069c2a3888b10ce1fac44382c70cd60af484582bf03a225340f782f286571bfc4f542b3931627f4b3289ec855708d483f8a7d20fe08d44ff8ae7161a2eb406d90a720fe08d46148c1f0ca227fc2508bad058e150408a8c270de20aac59680550bfa303c264945714a90aae60f8bad1852082c1ad81ed0fda308c2c2963b157108d608a82b30a56) (q (ReplayFast.packedGroup 6 0x44dc2be8b4518e62d1a11fc1f916620e5c83b955f0391028e1f7823f05c60d1c3c08ef90f86028c1ce896b2036338a1ced14b19c50d1e1a3823f05ce0b8c0fc878125322a6c71e8a04868f08fc173834705c61e041ce878125aa3bac77c839506b21f0ca9a94a7144d0e760fc8a252a3239f41ca8b30868f0e241c8838f076a2cc2171c23f14da0d1c0fc856905c621a441e84fb07de135c3c083732c1e27bc74242e3934a135c17188a3134d0b8e1a383210f0215041b9960505c6394c3e14347a1fe07e454d849712b21bb43c08b8a847f08fc196d54503f108fe0fc85230ad22dbc87b8497078e25642c786ed1082453c0a48a350a820dcc8ba41f9880a02943f6823f14660cb45a5835d03f22a840528b6d0ae61524abc8ef9167a54d43e1432d847e07e455080a5073a0d1c5bf41f983f2029211fc23f136223b4477832d1fb642542bd816523022db45b180d901da1d845b9913f073301ac2a0819a865b0cb41cc81530ec2052c0a88147047e26c447688ef0a821ea40b488450e0e4e840358095142e1f0c5b185530aaa149428f8b6d07ba0f1c933883110260ff41fd86030c0a12045b08ff916fa03ac8ae86bd02711ea61968aa1169606c42b380a5047e26c4536907f2af215245bf43b7ad320eaa196c23f136223b4477832c873323b4477823f136206ac196c7a9014908fe1968a33014a08fc5a583b707322cf45bf86ff21fe2a8485387610ae243ec2a488890fee27ac3e18ef92af10ede87f8aa1214e1d842b8907f06e62dfc1db85490f0255e211fc32d047e28ca3fcce671cf60c3c5a98e1c865b029419687eda0fe2dfa196c17703f22a840ae834716960d748f28e79065a1ebc0f58305060e2bac7e9818118222d5c5b1852100d61f0c3b083710c5615e418b825e868f0d1c1b38a330ec20e541db878116fa2cf45559122868f28cc0528367072a1fb43fc87c306c21f0c37a85330af20c5c59e8391192e3b14450969106061c747af8f6f068e084c78147f982ba0d8c0f789b116fa2c1c59e47ed814a0e542998579062e1fb418783132c223b4a3f6c5790a6602941b38395062e58443f5cec506363dd23dfc56d27a90afe06d866b2246222c44687eb20e60afc3df8fc28fb754347e58aec88bf124c295845f22dd1f660399547094a481a3c1cfc9209240fa3b0c761080a2dda3b0c0a50ec22a7c0fcc39707364a2c0fc88cb2c591d863db8b7b0ec22d24a8c8a31014a15b4aa685491292127c4ec8a6d10c11d8611f8a3102ba14ac3db8b7b295620f407d80a506ce1e0c4308fc3167508fe052836d02d215043839619072a26241aa823f0ec11ede83f80a48f070e6c54f839527ce0edc59d8b792a3a1e0c5bb47a986e644122fec2c10bfa18623bfc407082e147a033c06706791dee0eb92588d4b348c1088f148d3731ec652822b18751a4eac58f5b1f5e1a8c7d346418c823d1c7a886931ea51906320869d0d2e3d5a320cf4b1e9118667cb869b0d423eaa2fec6990d463e7a0edc1db19b115169f490112701045629a8114876b0d9c1da43b38e7e37221b7ce490462334a18bc6411ded0b6e27b943e822b0554a4e40cb828e439a02ac05505b6032c08a88f0838315b439f83170e9d06262b690e706224622065c055022a032c1cb91da819701549e085790ace032c16d8115216606241d9838907761dec849836f03821514443860d097e07745e58adf21d6309225fc1dd1291070602a93c10af20b6c08a90b301a6424c60f8c2915ce2f4c613865102ba077420d882b106a154407d878f03824e4c436436f94de284453e8a7b21d6294a0c4c56d00aa0b6c08a83b307124c140a380d307761dec9e090b30af2032c0c4836f0a5612fc2fe861915c2280c48846198e7e186496645fd955a2aec56c8949110644da25fc88115850dbe5068a151412281c5098a0f0dfe19ac24e852324e106262b68055260a051c06982db031214ac8a892a302ba060c41e806b01f6596409a4189831212fc2fe891106de29da2fec56d0ca217f42a48a508bfb1cfc2919398897f29344a4836f910643ea0c4ca7914e629fc29196330c1e4b32065c055278215e42ab811505b6034ca1b83bb0ef64c1484994910a820dbc0a5945b031242840658f0d01ce17f425f464f890e588433488630d49187e3798a66818f003c0128141018d0626a1b8685027a009c04982710311032e75e802701961dfa30cd0b92d4517c6302858d0946486a2a2c73f22e21d5c488866b1711145609a813d08d603f2266c61904c10eb66ff830f06220bf46f542dd9a1e0c0c67442d58a8a4f0a02ad09300a90af629d8ded214108d6159947d200107be299952a80ab045495c81ef00aa0e6c11a82bd13160e6c5728ad70ca20e74573873f08362b7c2508573119e2ac4163866b0d52218c432886b0f5242dc84b87b7028e187c8f9952f05aa140427b930b151908d628a82bd00aa07bc1cd96b105ba08d41cd852b0ada455c42090e5107e18340ee8ae107361ea40a3861f18220b54547423585ba0154295856d22ae2104872883f212e183440c839b0ff21c1c08a83ad0e7e1334556865103ba1d3c55786ed063a14cc11a894318221cdc0ab91fb1505133639f852b0ada455c41e90b707361fe433591f30eae14041c49557177d0eb6295856d22ae2104872883f0c1a20641cd87f915b6) (ReplayFast.packedGroup 6 0x7e405187610af206742998317023e1bb486a8147034601dc9c083592a25068e05187610af214cc08f86ed014a0c5c1b39380823f029405187610af2068c08f910f06ce06c41ca82e30ff1047e0d18077814a067408f807706b20dcc1b88a2729d61f0c5aa968c80ef01dc05187610af214cc18b819d023e4fa40a98a2729d61bfc39f91dd144901de051876100ee429c4b541a3814a028c3b08579033a01dc0fc95190346269c1b381b1072a490c3fc41a3834606740fc95190a5652acb0a883c834707e429580a5033a1cfc0c494ab2a8601c441e81a30f8506760518761023e06748538a04833b047c03b897f01461d840fc852b05c22a640399547107e210484b90e5239e2a540ce81470ada1cfc0c08c1106ca54bc3e1936d03de02921b2c11f15350b8608f8a9b023e07e403b897f0ad63efc41f8841212e43940ce814718221f0c11f8a951e660dac376873f0e9e02949fa936c847f0d7475341a389f6028c3b081ef0346194459f41a389f62cda03bc19d01461d840a98147023e07e403b815b034614ac11f88c1117e45fc0b98a9506ba0614872884122ae15ac54d423f81461d840a98077034607e4a8c823f11c6532c1ca80a4847f028c3b085790362054c03b81a303f2546411f856b168a23ac7b6423f81461d842bc81b102a601dc0d1851b028e07e4951884121ca36f41ac823f1eda0f0c0ba92db2166029211fc14703f2028c3b0815300ee068c951884121ca36f41ac90e700d615e42858317023e49f41b08065014a1f0c17082588347146c08f80a30ec207e450288ad115645fc0b98059144e28b42b592312a9a14a4240849d145628d431295d681d7439442094aa80ef03ac051876102a615e40d1807706b208fc5138e7905e214cc18b82810e421bcc732423f86ce029203bc0a30ec208fc0a981a3115a45fc075807706ca289c73a8c5b01461d840a98579099e14cc383831720ca50ec9c08cd3145613a438e918c86cb028c3b085791cf20c0c29983171c3501de051876102a6068c07581f900ee289c8f2883d014a3bac5168be5146901de03b80a30ec215e42998317014a0c3c1ca8e1c834703ac03b814703f214ac0ae8e9922a2060c035835901461d842bc8361014a1f0c17083bb034614cc18b41a3aa224e02075c077047e028c3b08153023e07e450288c10a5645fc0759157107a210485b90e50e7e07e408f80a30ec2054c502852b028e15e43aa85010dfe14cc0c28a95062e0d641b080a50f860b84a1c40eb8ada07e203bc0a503f2047c051876102a6068c502852b11820e2411f80eb028e45fc54d856b22ae21048728077246a2a5203bc1f9023e2a6c2b580a30ec2563426783630f860d848a6806b00ee2a6429893ab24c20d24a27833118b5068e1c4838f07220294051876102a615e4267958d06ca289459881a306c60d9c5ad8c5a86cb051c2bf83630f86289432681f8847f07640eb823f05cf0e241c040eb81d60e24a6580d901461d840a7815702a6047c0fc82e305ce028c3b0857903f254641c880a516620d9c88190b285c7047c91c8a0481d703640518761029e055c0a981f9047e0b8c4568a2501d628bc8b48a2c85c70b8c051876102ae053c06c811f03f20b9e4608a9301d62a748b48a9a85c707e429580d922b6542211fc0a30ec2054c0a3811f03f222ac45f951922a236f447183590e0e4eb20cec0a324161d8208fc0a30ec215e4052839b24160e5c9e3857f00421914ac140a3814a067417180a303f2148c2b4811f1356455c41e84fb1669047e0ce80a3023e08fc515411f8146067408f8b6503f21bc439f834716bd047e08f82e71311067608f839d06ca05a429f832d03390e7608f870706ce2bc411f8a3503f21cfc3788a2d068f148c2b48e0285c7047c1cd80a303f2148c2b48a9905c625fc1a38aa30952163c41f860d073a28140fc85690a46163c42090e502923f1c60886ed1e661f0a1cec1f90a4615a41b281690a7e3fcc0ce4347823e0e6c051924d15310b8e08f839b01462a640fc852305c60d1c9268aa2868f0e6c0fc866b06c62a6c3e1962725990b8eab2811f823e07e4291856924620d1c171883d216e3fd408f4347a1fe0b8c41e90b7023e55d411f8a2485c73f140fc411f83f23f1408f89a7107a441c51390ff166213ec54a411f91ca238c0518b43023e24441738591144e08fe88394e903f1047e08f8b4503f2148c966883d216e442c598411f968a028c5a181f90a461be408f8911259a31cc41e8b47216e15f41a3411f8a7a0b9c25d87810c4a528c36d86370cc1028e08f823f03f215a4051858d109244a441e90b710420ed41ce81f9226e0b8c4d390ff03920b1c7b18a26876b0e740fc8b3121f641dc5498b3925160724077962c873b0e241cb9171068d047e08f82c119cd047e1ce87c303f2148c2b480a30b1a08fc42491291082453c8a986ab0ca2199433489ad0c0a07e4251807524560ffc08f80d907ba02f4ae6847f16d10e761ce81f90ad2028c2c6883f0c1a20f41b890b3280a151490481dd108a28921cec1f90ad2028c2c6883f0c1a0e6c0ee96332c7e281211fc1f90ad2028c11f836703f242cc1b182c10f86454c3558651224908fe0fc85690146163441e90b7104208fc171839d21f62a4a1cec1f90ad2163441e90b7068f2cc4171d123226e2a5211fc1f9047e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8417380a5024614e417185771fba0afa17fc6c901450afe44b88c529960b040ec893111ee0ea447a82ed06d60afa091c0232106004457780a50246225c90c80bd2152241c17f88f71236198c19586d112610bfe011801121062bbc2bb81d303b2199c64f88fb2b863f4436883752095048e90c81230262377a173c0a5126d0b8e2bb885d026206c2170c1d703b20b9a155c0a5055624aa157cdf10e423802155c1d703a609d42bb85bf0b5a0aac29d852f0dee432c93d42ab8b7616b42cc91550b350a460e981d907590a3e052892a851b50dc03b4275851a01da0fcd3b900ed034e069807683d31bfc15541758b4a4b02068c01303ae48fa04ec9152c921cda02ad30500ed00964c992cc8043051c0d5401b8e064342009c01300364e6a009c013014a006c49a86511239004e009807701a60efc74180a50026008400d8175126a24b448e849d0ae622e42c984af107e246484b805526e9008600d801302ea12cc75a87790b39006e0ba84b1004a008400d801301a2407406c8ea92a02029449688c7123a0e442b9849725265422012c0131d52029449c40218026008445d8a6d1259008600d8175002603447549501096a16141df81e91d9a4b9c53683a9121224749ba84971f0a0e2c463401b80260344a6386651d5254044868919128223244a283910e7e1d5c4468a6d2a3622da009c01b00260294496401b96b20092009c0a511320a3c05281f90a5652ac41f860d0026034447f89092c8614cc0ee89288027009413a80a5123207e4039856d0042004c00d809d077e231c66b90e7028e4dec9ba428f814a24e401288c302e909d60ba83bf28c5009601281f9804207a605288b48347036c6cd4025804a15dcab381a3004a15dc29c80a52d62590c0d880bd01a2226449c890906562472012c0250347029449a4025804a068c29381e9220e53fa0f4d39b03d2068c26b80212a6e05246f241e98ca2253a0d1c0a5125a029448e8573004a14aca7f883f212e0294328892900ab05d42c283bf0786250c376874f0e7a37ba012c0a5113100862d581a300aa004c01281e9077e4b9c1b985410b72006c13a8021179a2d740fc402180aa16e42d587810cb6008213ac5ab0b7a0efc97386f700aa004c0f483730a8216e40d0850922361cdc3c081f9a19e00820d1c1750b0a3b3448481f9118e09d4ae283bf25ce226449689290a46068c48e427592720efc97381f902ea1614766827509625ac213ac92d118e4d8c48441f9877e4b9c012854102ea161426883c102ca24940e3851f0712226437c9219127224b449485230f7e127c48e41a3a3960342010c5b9004209d4051418f851e01da08fc6f112b104664cf859281af09f41c040a580aa01da012c5bd02ea1614766802505f6006c1df8013004216ac06b805525ce0294ae28f61124a4a3c6e582af0992251ca5c82e902321bdc2a09139031e380208cc021004a006c009894729723d842de81750b0a3b3417d85ab0dee0bfc0c8872b271d029605281190dde5ac208cc0a5077e004c01092e701ae01542de81750b0a3b3401282fb017a150426883c1003615ec0b28fd101b2147c1c486f90e321c6c389850920fa23ec0358147035252e4ac18f990e7a047c2cc8fdd09020abc0d1811923b1068e00980250042006c3d287a7216e18343aa8953128a499c4ae411f823e24b449c9685268a1efa08fc89d10c2229487b889a814b0084009854102ea161476683bf09a200941e0801b014a52340fc94b9013e068c08f8dca83f315041df80a525ce16ac1ba86271799068e0ba8541077e008400980d7014a523402a85b300361614766820909a200941e094b9013e068c08fc165023e147c38b85088347006c009809f02ea0f0c1e0802101e611fc35f86b710aa237208fc5bd004a0bec14040a5a6320efc97385bd02ea1614766802505f6004c01085ab00361a14264894729721bdc87640a3852201da047c1472c2d01de3db808f014601dc47989b3146e52643b086f1011e01dc4d980a3146e07e426b8fc510e220fc0a388190c1a425c0d580bd019e2dc44aa811f110a2d9a047c0a5011e028c03b81a321fe28da0d1c08f073e1a0a047c7b700ee028c51b81a316e220fc30681f9011e2d9c17092230ec10b864aa831d21ed023e03b8aa5014628dc0d18b71107e425c40c81f9214e1d8419681ab017a2bcc08f8077014628dc0d1883f214e1d840d785590aae18340fc852316e215ac37884db078a06ac07f808f241a4fec8e8838516ea0e24992408f8a7e023c01d80450a364a5c21186cb27c1068e03b81f90a862dc2051c0a503f20b8c17080a3034601dc905814707362a9407f81f90b1615b4a8990e706b20d84035807321661f0c5b393870a663ccc31584e921590b8605183a3293650c4321830b099e0b82185c1f905c7435c3b042e18af20c2a0d1c07703461edc4d941a381460b84052836316b6068a170c1f90a560b842b3857922ae441c3b042e181460e8c0bb82e11ffe03249da81b285c3028ca4d83a3200a50c20d1c39b03f214ac03b8aa516e24f2441f88410c1a439489a81472416068a0f7c5791fb22be20cec1d903ae1d141c340a3814a07e429580a3295620fc420860d21ca06740d1c1dd0ec106760af81f90a56392a08fc1f90ada01dc5c094b5093a113490e8eae814701dc83f8b4e80ef) (ReplayFast.packedGroup 6 0x1da143c28700ed035606a807684ef09dc03b427b84f601da13cc27900ed09ce1398076819b033403b46558caa01da16fc2df00ed0b6616c807685270a4c03b41e183c201da32bc65700ed0a2e145807685af0b5c03b427184e201da270c171293d137e26f843d0a7227748df885d090212cc4988bff17be2fc41dd83df0e7e59b4567421d843a4c621ddc3bb2431137e849843d814a2fea1c7c3fb15f10156052821d17f6007c38a838f13ba52640528bf70de208745fd85230e2a0e3c4ee8be912b22f7c02a814702a258cc925860d1d9e2fc202ac0a50e2a08745fd838f00aa27721c7c38f2cf22e6437080fb107a150c5f4438f828e054c5798bf6843b029400f87150aee570cae290a709022ffc5fb86f10ae20874488838f22e21524443888b035e1834412814709c2137c7fd84f517be46fc25589dd17d22fc421e941c843b429c5fb95c3090215dc2c1854106da1c1c4228fd700d6051c03b93b907360af45f48c7520ca56ec02d8b1b17be55bc5148c99043a31fa316d04f05f616a42d887010c5a0aba38ac76f21fe1dbc38a91590f091c563b787152b8a1d8238ac01f0af6427c7eb88450f0a1c540a8814b00ae486433f92a48edf0294567476b803e0e6a3b0c01f0e2a15ec0b285890f0a1504841921902a2052c057867f004e30148b1939d0e421c6c176959d2ad654b4642830719251c5600f83b521061e12386c489274613f49db470980ae15ea377c5b50e6d1aae8158d1e86ab06a42b241ef8e0e0f0c1aa4013802607ba15ec01305790ace00982b28d0b004c3bd4235802608d2341c0132d2d19fe00992ca8ccf004c82c466180264cba32dc01323c51936009876a8c8b004c831462380261c32309c013296d17c600994548b83004cb0d45bf802653ca2dec01329ad16e600994968b6b004c87045b380261c522d5c01327bd164600992a68b1b004c3b7457d8026576a2a2c0132179149600988288a2f004c86d44f180264ba2277c01321e5134600995c88993004c76a42f580260bd2215c0130c251016009917a83ff004c0ff43ff8026272a1fec01322410fee0098ca68787004c80043c18026188a1dfc01322fd03a600980e88777004c8a143b5802642521cfc0130cfd0e7600984ee8737004c850439780263f621cac01310e90e2e009870886e7004c86e4371802610aa1b3c0131fd90d9600985c0804f004c01341b9903218340dc436396520d8c114822b1a310d8e8978ed086a71d94755432d9e720c6c7584317861e0c4c771430da4520d6c1b08a4886170fbc31642e78026145c288805f1ffa009a171c7eb06260c3c76942bf8bb2554a157c5410e6d0aae7948df309b23c82148c0132cd5086e67e890b04362cba0e7c3f5039d07b6299937b225a101c996417d8aa606b2091c17d024607b42448493183907b6b28817d93e605f4248849513d905f64f989e90952304a091cc2111a2127c60a401f814a05f44628123003e22cc0e981d9052207b418882af1bfd0a46052817d118a048c00f88b3028e07b629594ab107a210485b90e503da48d448341ed83aa076438382ab02e224dc1a994d106b20e245e0818482fb004c052801f1166048c2b685bf0b76074c0ea81ed028e4a8ca8990e710820d641b0806b229e439446d943504be180c313862b1262245c0be807705ae225a0f6c1ed02ba414c493853315f2074c0ec82910e4237c2148c1d303b237fa0f6c3590521007e00f8291003e16fc0e985ad03b2054c37b88fa803f0294aad837511b60b8c0f6801f05c60c2a0f6c2e3057e02941ba88db06b20c2c462955b11ee54d44618936803f248446281d3003e07540ec801911ee03f40f680e11b4636bc1848d8285c7051c15f80a50a82048c0a9891b002216b449383db0a461bc44ac9633122e1834a46883f27fe248215fc0a502460afc0a3815315e6249a15fc123014a24c42a085bb002216b415f872b0e4a0b8c378892709e2246c32c918523450afe0528375057e24c446d85bb03a616b4173891b0cb21944605896485cf16fc0e985ad03b20b9a15fc123014a24c418b837511b6150400885b50b5a006419682bf122e18b404f93970946181409989270de23e6a15fc19112620dd446d854103a607540ec8095112e12a415f871b0e564b748be830d189a102c625851e865b0644091858b014a24c418b83750a8216ec2d687210e2e1c9419680952aa2131448d865923450cb646d80110032245c04f84a30c0a04cc7ce4317814a0dd446d81230ada16fc0e981d50b5a0c5c49883b700d6064419687170e4a1bdc615932d07ba0d8c48b85290be10d8e04a840b067e24fa196c1d503a60dd446d83b7032624c42b6832d06c61bc49c5892686c70dd446d81d303aa0764171872b10aa025444b82c91e5a3ae41848dfa865b24c41ba88db0a82074c00881d50b6a16b448b862d0a52128c302858d10aa21040358193229e4e5c2008927078e246a18bc0a5062e1894392854102460d8c0a989270de20cb448b4363814a245c09180110b5a4e5c49386f1065b256448d4317814a07540e9837511b621540c981d303b20aba185c5bf03a616b40ec82e105cf1bdc70042e383a6076470842e182ca162426785350af24e2c973907d03364c5c38b877e857f074c0ec90ec85571c3c0ea81d9074e05c41ab4123814a24acae382ab051e)) (q (ReplayFast.packedGroup 6 0x10e483786f30dea0daca55884121ca20740a38189030626140ad8710887310e440e81470ee6258c22b89db132a23f41b0914c88731914430877312c6115c4ed852b103a051ca55884121ca48d44e18579240214cc267889708722614270837108e110e632288610ee6258c22b89db0a5620740a394ab1082439491a89c30c3e15e49008157029e14cc26788970312544c0358361132a41bc31584e924a6568c289843920912076322920b10c11dce32290a710c1191622b89db1f8a20fc306883d09ae277c39f86f129f60f1446089d5068e2774a3189d7290626da22bc457096227744ea85770ca22604430864513864dbc48589d30372221a322c45709622774322877288af275c40884568ee715dc9b7898313a5115e22b881d130e261222bc9df13ba19a4229873f13b6220c2b685930ee64bcc41e80d908ae208485b91e1256a270c1c489872226261240ec9dd13be1cfc90c80bd0c8a27544c09653103a270a4c3c9df0e7e1f6c4db47c38af2055c0d7464593ba05c42c4870713be225c8418539243215dc4db81c50b32010c33580af2baa1f0c633802700c619123edc3910fb5260e4c289d50ca2277c4c088610372221caaa490b9216277a4c0c5771fba27744ea86510ae6277c29c889713ee275c4c089c30a9226140d89083255a053c33f81f90be126062bb85390b323f742c1897d12ff06bc0fc83fa91af05447eb42e785ce04fc46b42e78e8a0e9446b82e7039125f638381732876512c996497b97c60374563497997ae12245ec49779b4204146a64975a09e0eb24b9c047282925c6115821319f521f610f8e1290f71894934887c8ad315a443d496f9dce3ab410f8cf292db1cc4aff873285a30b4458c4945848e25124b5c93d0c8e1ce24b3c82508c1249e321863704e910564939218816f426405b841492cb3b740d84963814a25c24aec057004d196e0b4865b236d2536376894c891b0d8424649538c861b524a7c70706da05a42a085690a463f1441f860d29f649dc26e494da716588a2b0c56118ee0e1a157c4cf20120aba166c22f0599251e06680268a1f2c5c1648bf68a0b02ec01342af8aaa251c0d985610abe133c26a850d0aaa14140248159055e109c8b29584855f1354267804902b2143c49e8099032659241574947928e011426784d50a1a14442828159129a02647f2824f084d253626784d5008a05640e9850d0aaa1414ac881f901060e6a4a3c555035d25161258738928323e40a088fa927f0cc49aa493b91d6098249cc233127524de1cd85411bd924d6944867f039124b6add839a9197071c46585449257592c04d4929809201140d5492787fe420a17fc2ff0515249636786c30525117e338845e906f121441b48cf845631e242ec6f527151fe605c92b304e91c461d087110b7d188e94285630eee19f49ac84772be6188a385c4bb2149196e76184cf0a624f94a03870b0cb610ac83c460183d6233a1a6c7050c0107be1a681ee8ddf007c37740c7803a031a0f1c1e3051500be01787f885cb0b9442e492189063852475c1d511d519de32a8676923b0cd4932491980f606bc0d8814b080919360ec86e506c904861da8165038a066c09081aa87b3064c1ec464984324d2a311c64d0c4516fea6585be891b123432445b38e2616ca3edc0e10ce21f6a1f3c67b07cd10e61b8843906c9243e2ac8386921b007c2bd92790be1242eaba89b6921303fca6148fdaa724d3a479cd2b0e9a349a478c49b078e2f544aa48ef80ae0342081c10311de34b40888d8e91df042c9a6461581aa077c14943e787ce185490248ed9996333c1068cc884ab095409382ec91d702bc030802691cb24441ae87ea91c74decaa048dd8dba10ec36a48d98e0e0aba158c5d50561235607d883d0f8220949ff84f52365234ea649649033d234682792632bb9233e84682a7056a390a466c375055d2326778829f1e49231e76d83f519e1230643089d3078e275245fc38b2ae122f60b883a106ad22ee3bb8e2a916f082c48a885503260dda45ac4750c2513862c484e09163088468448af8a820562456c10d017d22ae2a9851e91534d0c6a848a78662292a452c54120f9226e75b889b04563ac2451c151073650642be48a199561a6465244698b0a11a244fc03d26fe4b7a44ec33706ed226e1188eb69133472471541039c9e350c0818d9691233b0424f968e910b22144ed84a10879221624f849d13b9220e4418bef092a276a441c4a90922275a184cc4f18960c2462b414d829a009a440c533072e2be23bfc5df2a9655243bf48758b4a2672434c0d305be04f242ec4bb295d20e60ab84cf07f617c40318612905b13d441688629053170c2f5821f0c11209ea3c96468c83587c53046198d5a4b942ca45fd8c8217f434f86188ffb16d499647fb8c4e1b5a3fcc5c507ea451a3f6d08729f51b9e85881c901da1b9a3c1c5450f051fae0528a628f871354acd846b0c25035e057839a80ef035c03b42b3856601da342c68500ed08d611a80768d071a0c03b42b9857201da3dcd3f700ed199e33380768cef19dc03b45bf8b7e01da2dec5bd00ed16e62dc80768f6f3f5403b47a9a5ee01da3d2c7b900ed16ae2d580768f03450403b44ef89de01da17ac2f500ed1deea8180768ef3521c03b4761a78201da142c28500ed077e0ef807684fb09f403b42838506) (ReplayFast.packedGroup 6 0x13c424587770e06571c06792f90c9a37c2067c67d0b0e007c36e829304ea432406780b106f24ecc26080d506124124a6e80268213021c392848b0eee1c0c4949586810f0294278801f09161ddc3818587239a1cd41ca84c909a21abc26985b70dc61b9431186112a4e0eb416a946d27de25ac61980870212056a1d6c3ad052606a49f94611803e122c8e684d10e061ddc39a83950dca1bcc357861b09e222ec1d6829324f206a430848bb8916473438187770e6a496ca3681aa90ff0de43d4458186f258e415f827489e31ddc81e84f081f3029407c928d1b220c141818d8129923622290c0a501f24a346d044f1803e122c29088c30eee1c0c278873906ea22ec2c0887e91771ddc2458703003e13c439c852106ea1cc4b1a94c90bc209dc9bd88e32aa616c41b3487f814a267416f95c70d1e18b40ad8b1316322c5406f88d50dc257445434709814a1c2424f887e8b03007c24587770e0613c439887390a42161c1ba8581136222ec181831904264b749318de29363384c18183191c5e498c6ec4521814a1ddc2458703003e13c439c82d906ed122e29e85410a6614843bb87032b8e549cae88745250a0294320848b17b6236452c4641814a1902245c0a50e8a122c5f68b9525622b2a245c0a5023e296c05286f1246e3f1c2458bb49217195448549ad8b72242c2da43bb877646d24d5c0d30041269e4928868934b43a409c49a3814a0c324cec0a516151db605283768717161c8e3876d204a0e2a289c13f0a2526562ac81b08fcb35e46e981011a4d1e7e48781b084d3171c109826889870c9426146d98bd61f2c3c395e1235d087e6938fad043e3c6222ac1ab03621554af7442b81ae1b6436a842b09810d461e18350820b0e942e040e387364eca000c26b0fca1e7c0548455020a02fc00080e293270fbc98040c381861e4a46cd23717611846308858709a20e541b986750cfa134c940489b807a2362330c89b0cc12646250849f0879263e1fa8f22899b02ac266498d87de45224aec03b015e25724c5c6dd120a2fa24c4c24d2ba5261e05488a893071c1c809496592ca3ebc7d686951ea922a601988a8930333cc0868d588a27056485a804b24a50e5e28985f9072d2596acc8f590d221a7c7ad4953809245922ddc5ad0b76196406b492da12601da485c953031d236629993148c9f0b7c36e40cf819e0324097864e91af3e4c34f8f8c8813102428f48d39f463e7434f8f4e9193286c5438b1d1632546458548ad991e32846458691192105360a685351bd9220e37996169103507c862485b8b0a536a417c7211cad207609a93d902711ece2a9855518890c7e7118de3063e3a5218ace6b1c420c546f047739cd60c547104759842640e2388c52b0eb11c26a6f8be688bf037c22f46819b3236743488d9a8cc334549878ce88ca70db446c464f87fa066a322c6450d3a1a5c77446459dbe1a44770462d814a2bf416c8b9884ab1ae412a45479c0a46a216ac54102ca234a0aad54d0a8e0b520a6c1550299021e0a880868b7f19fc2f845718b92111c329885b000514ee4648299052a3c6a204c063081211ac1f644e1923a47c2266c02b1159130e152883a88e359c452d4457ab8e4c9a170c15305c110e639f86510c9d0faeab5882e86cb0f0c1ab4347803e4124a16433f8de2461a15ec3a924c60e0a10ec01f0de61bd43fe83eb06c9062600287a281af074c0eb8274813b2c7458b8b110e7e1bc49774077867e15dc7ee93192b86571400f90a7043a035c15e891908ae005c040808300b63fdc04e87070e3223d41a3862d122a01dc0d8409dab8a15dc7ee801f043a0af448c80eb08ae0204b4d93192b863fdc02d808300ba035c21c90a7067e14ec2c1964b0abe310c946847f03123aac817809d068d115e00f9219019a0e6c84142bd803e0cfc98c853b0b060af40cc916d1146033490c44398aee259206bc33f0a76420c90c91630af61c2406b433fab8a15dc7ee821d26321c849c5836d06ea0cfc1a3cb1d162e2c2c39f8347210a2bf21a3c6f10ae21d3c3288b12867f0d1cae28577067e1d8407543478aee064c0d7433fa632570c1ba80ff1fee1cac2bb8fdd2b8a1d6c494903103f23aac0d8801f125214ec1ce83fd0aee3f7410e93190e421c6c39595c30b060cfc93591e90a3d0cfe00b83e92092130a15ec71b0a11062642292191dba03342bb801f108a24647eb814b06da1c1c0b488d7214e3f7498c95c30a76160c1cd82bd11461984496805d2646157c261847f06a640bcaa990c482b703acae389c313b615b40ad896306ba06244c296630af2239c0fec147035d06260ad81892c3a21820c4c0eb2ba21c0c86c83a513b6056c4b1852b1386161c44b8579295621048729235028e220434087b32709056e4a689db214e21840c489dd02b620fc40c860d24de051c0d589d5067e02f46ea834682b727744ed90a702b5062607591590e8a270c94291a52b9626dc94680f9132a4d4c9b2415b90c2148c19f859481d7115c4ed877312c614ac40e814702b6270c075923482b7115c4ed877312c614ac32288610a66277c44b873f0ada52ac41e883f216e425c21c906f0dda1bd4379874f0c96056c035818906e20d942df868507120e844db8757130a5434332843513ad06261b581fd1bee133416c878482b7115c4ed877312c614ac32288610ada))) (q (q (ReplayFast.packedGroup 6 0x29448349b7814a2faa4dac0a5162526ce0528be2935f029456349ab814a2eca4cdc0a517d126660528be69237029448d4997814a270a4c2c0a513b525fe05289d492f302944c2496d814a27724b3c0a517d9251e0528bf0924302945f94917814a2e4a485c0a514b923f60528b1491c7029456448d9814a275a46ac0a51769230e0528bee917702945fc48b7814a297a45ac0a5176d22460528bf490ff029458d487d814a2a1a43dc0a5162d21ce0528b1c905b029452d481d814a2982400c0a514911f6e0528a648f83029450d4785814a1e123c6c0a517211dee0528afc8ef302945ca4741814a2e5a385c0a517311b9e0528b828dc7029451d46af814a2b3233ec0a5156d19e60528aca8ceb0294554464f814a2b4230dc0a514150ea605283a88c2302945fb45b7814a2e6a2cfc0a517fd16360528bfc8b0302945dc4525814a0e1c1c282f707511486970822b10f9145e19b94d489f353e47d4445d89d206ba157c4cf055e40521d5cc51063631a21bbc57912fd0afe2bc81a924d649fc15f82dd85ba38a418e8dd685bb0c6c18c8de681f315e457c81f9107103ce07982dd232a0c3407c95f506ee5a04695865706365144679437792921bc4695430d81e60b748ca830d24b6269a186c2df01e60b748ca8013028e1ccc1bb86d50c96195ca28830d114e43b21bbc2df12160eac149864f28a212d4b0342dd8a7a189404340f380262384079953127a616c416e82df06ee518c346870a86ef532416f91932a6216c41028147232a0dda1d5c6b310d10dde052864b07560272186c0a510aa027216ec0f30bb213e2079d4c905260b7ca6480a309f2177c2d48857052603cc43c837903624424290946319c603e605288fc81e702948c984f90b4a08142ef85d310ae532493c80f321520ddc186887b05ba541403b40f38d1e03cc07c946308b913e642b94c911c2464c93c801f0d1e1bdcaa985b50b62081493a84f9117a03cc07c89a128c61c9422ec07708ba338c74b8e851a9a5354080859e89f302941bb89a089e342bc98144d3ad521b1c66c4405858a19b4012882d102902ee013840504e202ea268c09500ed0fe649092a90d220fe2264c55303611306212807688fb3a5c74783f11d09026604c8076837b1f6c2a880e10fb606f4848854d0f8213f44b3447b885e121c1ef86050f1911d690f807688bb32dc6ca83f51b310eee9e68292820b0e94a6588b502090e662ee8658872b033414842e7852203540d541bf8e8a0e94373938480ef029403b839505ce15e45ed8fc5107e18340df81dd15e629640a3857b02ca1504860819b03560dd49d242e7814a01dc1ca82e717c206fc48b81b1035e051c1ff838915e62f6c170853314b214ac4d792910df22ec441c8171069f02bc0e242e7814a0d3c0df8917035e06c402182e6869f02940df909f176215e45ed834f246e29621a7c0a517ae01dc1ca8579268a0e641a793ff107a208421795b70ab206fc2bd80d9171e11749de866526e22f7a1ccc0a517ae01dc1ca857917b606fc48b83bb14b215ec0b2917301b203b4077839b13a622440d580bd07323caa1ddc0a50af22f6c0df909f11b106fe0528077072a0eec23a81bf13a65a14aac883d01f62b1423d94a128f62ec223dc0a500ee0e540df89d32d0a2b141a784c101ba5a2a23ac0a500ee0e540df94fd2ab2210c433856d17be0eec4e98ac517ae2e3c1638bc3102a52cc5d843bb814a2f840df89d3158a01dc1ca8b8f297a13e20dfc0a5158a0eeca5e8b8f17c201dc1ca891717ae15ac0df8bb1246254649a2949914b106fe0528be1014a01dc1ca8917037e2964a4c8fd72a8a2f6a0dfc0a500ee0e545eb856b2a3a057495190a317be20f43ed80fb03760d3c0df8665096a036423d847d0aae10dc1f480a500ee0e545eb856b254620fc306891703ba2f6c1fd877a877702945628013171e02945ef80a500ee0e5448b8bd729c219445f2883d108603ec43383bb29322964aa1815d2d650eee0528077072a2f6c4d58af280ef029403b877913a501de05295c717c22f5c23a834f00ee29641dd8ac502ba25e45c7848b81ba3f0c338947088eb0294ae38be117ae0eec562853909622f7c32894c513a659cc1568b8e877702941dd881117be571c5f089d3243202f45eb8475171d0eee0528917077511d6052832b21522ec21d6c57b22e606bc077839a872b02945ee437381aa251a1a7c0a517b10d1e1d0838485ab16248fe8ff11c09081e01d803f0525070e326836682130cc48228206819f24a40f34087814a25b2009c77709161c0c04386270e62480c27885872b9619e433e95d10e8a43240098387019e4c6c0e180b5267203f412e80631002147a067c5870e06122c2788087234a189c3bb92032b9619e433e95d10e6243240098745070e14844399383026a20741a781aa8027007c93180130b01021e0528777010e033c81e8376819f13c424587770e06007c06785250e62145c30d86af10fe1632067c08709e21ddc39280cf26e21b543a090a72a61033e0528109010e1c94a9384f109161ddcae3801f26a6033c0a58151116e0b541498275016206a41a3876125c50b5638187770e4a58c40a981470cfa19e42c3864b25f21acc5a8837310d257bc39d9515250611d400a92b306aa493c4308997133624844cc40cf8cea19e408480870e4a) (ReplayFast.packedGroup 6 0x14fc03b43bf848641d21ddc8df19c50ede72c8e8f0d463a5a1c9c66112723adc4588cec86730de4700433384060cdc1a088fa865306ac01e9056861b494c03b41e79e7a0fd47a341958a6641841fd412383a61c741e08943284a1baa090d1ff078103f641380028143109c03b40958b86192203fc9b11c260c6c71b407b8f8226ec43d82d11f8d00be668830719c1006e01781ab003600f490c809500f64e0c44d807f0f0a161c38180a120ae048409f840d0e6d01fe09180950eee006c0d5807b113603f4017803d051a01fc8ca81590c4a12ec09f8141032a0a4c4a085b90d62195caa88ebf032f21cc3bd867111f90656a6487d5203e1cda091c0950eee006c0d5807b11364e0c07e894d005e00f40d890570aa615e400b813f232a227c3128bd10272322448a868b04e653243ea86d70e6e518cb06407f803606ac03d889b01fa02541468579077e015c03f8f87077501ee07e894d0356006c01e828d00f6052c138802682435324081c2930bb2056a07ec103003606ac01780fd032a253414681b10aa6155413888a28207006c0d5802f01fa052c383870105f6268207ec1ab20aa215a04ac94d005e06ac00d803d051a1e24149863d186a16d404a80fd18da4e0c1c940fd81d61e241498c35051a18f42da803d02960634abf832911de55243918c95098e30fa04ac02f003606ac3c48293186a0a344a6863d0b6a00f407e809500f624640a5818d032a0ca4068963d134903f682a802f003606ac3c48293186a253431e830d0cb1027609c810301d5018e43e87c12a2626ea017c01b2b6206ac01e894d0eda4e0c383889b07b242a4031807f005e034405a813f178e4ce2031c4c9125500bead8938303560a3409c807f0816107c1df8513115606c200dd219051a06ac09a801b0b1206c42aa81e7129a02d4017876d029605440cb8fd1073619fc1bc956b270a1c04382871b04e643f43428063024203aa031c0ff00c613140918e1880c7195c215402fa152006e0f380fd0b0a04d40d5801b129a02d40d880630aaa15e43b6889d23260cec19c8bc71206145428f80772bea03fca37872f0e5a56e4b2b8e9719c638e47428699005d006e09a894d01fa06ac0a380630eda4e0c0d8963706660cc43838bc70af250948c982931206192ca37801b076e027207ec1b10af2079c09a81ab129a02d407e919300c704d40d5814b02a2253406880630362154c22a84e111ea58da0f3c94d03ce0de44d041e7826a0a340d5894d016a079c149886107f60e6c46041e7929a48640f381ab1102002c0ab863d0cba509ca0586592b5654c461a87850e061cdc28588fb26ae21e2440c94d026a02d414681ab10c2009c0a0963683df1dd43c241e7912e04d414681ab129a02d40f783fb073623644d189292992079ca12888083df002c030805f03de3f3c4d148d9826a253405a8897051a06ac1cd89a32b7a240c1498135027a12d449286c72636260a44bc135051a06ac5cf80eb027a21841df88d9112e0ed40748929061a1b1c14948d9929a236406782930c7a56aa4a6c1e312520a2a46cd219173e03ac1468861077e04f424081350356051c05a839b11b2197433089bb0f8221ec3789313233923660d5828d10c204d405a839b173e03ac1df829311835094b1b4897896a4cec0c7828b0d8e1b0cb224861826a017c7e780170016415c0d5485990f621cc43f89bb275223f209ac135249e03aa305c5eb0426182a3ffd4ad26d1188e2e4843f10b23c1230ec6511059168625d807689df198c8044393913624aa0f8c3930ffe1e1c0f981f10b42001483443a787ea01da180c3a71c0a47f433f84d50601067e4f881c482b70a4ca14828a810b021403b40eb912e03ac4bf815b0902571c4c28885090a188c46c415b90c203acae3898512fe27e44bc801312da19440ad8963279206ac41f9543017a206430e415b92fe03ac009896d0ca2571c430815b132e26142b98169129a15041b6819f2ab220fc40c9097241e1d3c1e2873d25ce539c1d184ef1181218607595c7130a25fc0a3801312da27f40a9894d235a21824fec651028e26144fc897912c64f24579883f2a86218440c861d02ae053c05e905693f3056c4fc478389aa184a082d385028206741d285890af2055c2998fff0f060412173c1af0ab20e940ce87b905cd27e6854899693e71c84b0b49f18af214cc0d781b1015e20e21f0c3e100ed27be5e380768a6f14dc03b415b8642056a442c885133225fc254899a83ff09cc13881fe93db0754005801500c217024f5c03f27e246824f4d589099909568b38076814b029412a49e7814a593a4c5c0a5131511c605284709193029446449e3814a5a6a287c0a50a1d0276052809c92f702944bd42d1814a0b42075c0a501d50af605282bc82b702940ad48c1814a23024f0c0a52a5122160528884913b029444e49df814a59d24eec0a52ce1276e052966e93b30294b0149d7814a558a4eac0a52b6d274e052944c85d3029417449d1814a55ea4e6c0a52585272e052941a938f0294acb49c3814a57e24e0c0a529c92406052890091eb029447a49bf814a30da4dec0a526bd248e0528922923f029448f4931814a24c24ddc0a5163124be052892e926702944994897814a225a47bc0a511ed231605288c491b7029446d42ed814a0bb2459c0a5116526e60528bbc920f)) (q (ReplayFast.packedGroup 6 0x526c81e89a907060e143218055128e0bdc3f5839f0a5605740ee91310c2221fc29986f506d60f048624625860a10f42a1899a81ff03fc8f7409f81fe027a310c0ff2669185e07f958e8b4303fcb26409b81fe026a262c0ff098903d607f80f481ef03fc07b42ed81fe43d209ec0ff05d903ae09e80ea826f04dc0754139827203aa09dc13b01d512be25780ea8117022c07544d18b4203aa04bc09701d512f626880ea81a7034c07544b5896a03aa259c4b301d504ae09580ea826304c4075448b897a03aa094c12901d504ce09980ea825b04b4075412f825e03aa044c08901d50b5e16b80ea80fb01f407540c9819203aa073c0e701d5049e09380ea80a3014407542df85be03aa152c573242107fe1bc81fe83e30a940f844898912122a2f0c375126d16f611d89ea812b1a7c04a452180d61482292c7470a4916464ba88f88afb48cc0d8455384261b6229fc56b106d031e0eb88ca8047008c06344298472229a1f7c13112e5027e1f7809e87a70fbc1e943d587de0f5203bc42900ed108621080768847108c03b43cf879e01da256c4ad00ed104620880768827104c03b44af895e01da045c08b00ed102e2058076880f101c03b4403880601da29ec62900ed14c63128076812f025c03b4091812201da1e6c3cd00ed0f461e880768a2f185c03b45038c4201da20cc41900ed107e20f8076881f103c03b441d883a01da20bc41700ed020e041807689ef14c403b43e587ca01da1f1c3e300ed137e29e8076846b035c11a44ab83a61a0a1d7c01f0af90c16ae380b7860a1dbc2cf858b09be02dc49687eb0e7e0ebc49687eb10fe057427b91310a061eba1d7d4470e1502de105859f0e7e0c1449687eb0ede05742c584df01fe1c2c27d839123ba06f47e1880d09ee13f437e86fb128e1f1444787570cca19bc4cd83af095618ac05b43af925e24cc07f807712020eba28ad49901d50c163b7801f0f0a10f42b6859f060a54649518911107e18340ee86110a2715e4636876106ee22144be8e8e860b1fac21e85150a26135c57990bb12220c141b695931ecd14563f5843d2a9e144e85386108a0713ec38544f1a8620e1c1d18878869b0d3469044dd92de1a94115967c829b0534aee416d82da539a1cfc39f29351326286946a897718ac03b44b980ee12e407544b7896e01da049c09301d510962449402837b19c40de440d81b6365a1f5c3eb1ca90fce0c780d102690fb61838e5687d7337c0868d48876b0cd4a4243a7999e4dcc0878d3a83cf109403b83a7076a079c68343b587e20fdc68243a7884a01dc7a38d0907e63cfa1a6cf9d07ea3e2a1a1cfad05cb349c1fa8f92848312442438998843710941d341bf9502063a090c4ab00ed03b62968cf909b903966a98d2f227a353a028c0e500260142072c1bf00a102ee461866d0e81014606981ab036215e42aa8af500a20b7c9ca840d051a0b941da80bb24f2238431380ed009250942f095410b6a16c434683ed0c261c7c07286d481db014416f840d0176034c0d885790c4e4e5457a8293051654c42d890a921fa0824a0b825d0e42144c36d40bb81a6014416f81ab09e202ea074c4bf1059039690a879e8177034c02882df081a0b940d5828d076a4e540a381b10af2159c90c82930c9602ec3638869215200f427080e924be0e2426486f10a06275439f89b68177034c02882df051a06acae68af501ca4bf409a803d0175039606982df051a10340d58af501ca42a4876814110f216442d889a72535014606981b10af248640d5878500a203b4344812104360b5c0ad82930a2a17449e9809702520d0c34989e71f15086e07680d901a648643c281b10af206ac00d8859024e090405181d7076a0d3410d87f306c50d363b6851722110906069801b024e509c64494d48243014407680e501a648640d58147036215e42b385550b12074c0249009076a03a42a29425071204848b294ef04822384aa086470e2e1c9c1cc85b1117a0fac27084bb084909060e980d3035601240748051024253bc8b292190f0a06c42bc83b5284a03b4344899523fe0d34854879f0d0a07843b6412181a606ac0e981b10af20ed4a128995070e034c0d592190f0a014457a81d3036215e41da9425201203b4344899504ee19742068273215204846818209048209844b2812913150906128862b2d3904863c281210e65014606981b10af206ac0288049121901460698995109607241c481c502e215ec97e92190f0a06ac0a381b10af2159cae68af501fe02ec120803d0096120409a85bd00a208043b683ef0436132443d4241a5fa4a1c05d40518eda01dc94b82410436268c6dd8d191da201447bc451581a6103457a829302b6509c92490a90411144e06981b10af206ac01e8129121913c620680d3132a212c1da81b10af249e42b392192152051c0249009284a151448680e9270a1e7c9ed838927fa138425d813d012e01dc26489d313aa26dc4cc89b30e7e13c225dc0ff090213241f784bb0f0a575428989d91382167a289cf951afa1e847da44e1929222ec44888b512ce300c3bc44c980ee497c510882b0c1a42dc41f858f0b1a45c42c043fd82820ff439b90c524c9131e70b8cc9020e3622215cce11b3e395a1fec533115d0e762a083fd28920e72213d215084e0c0c6898f2f021a359a213c9811d751036069801a87b3) (q (ReplayFast.packedGroup 6 0x1134218843320a20732106c02f0036035406680e303aa195c106936913ea13dc26781af214e007c1fd84e907560a041f29381076a1db2106c20d042338847478e7f0d821ac40e685cf1d0e4a74745420d82160b420eac0d30035038e017801b0512038c74481d502160b4406941d585123a24069849b1369038e017801b01c6034c05e81d503c726d45dd887b214e1f0417690ee83ab1a8424d84a5091e015459184b1163d038e017801b01c6034c08580cf05a23a1a085c5770a6e1662071c01b01c6034c017801b04fa38fc089810b05a233340ea8d8c81c700bc00d82890c0617f404a80d301c638cc089810b05a2332c6c581d5925a3022071d31d0bf6075204ac633012901164ae8c0900ae038a017c02f0416078c3d480450422082c1b74045805e078c0228275127a0852022c20b044e0a24022802f0e560862022c20d008a088c7184227805e08540f1893d051508561058045042a0dbc667822700aa0b241174227841601140178227045a085497a8220845b082c0f1802f045a1b043d4422f83c6034c0c7422d808a40dc49e802e844f082c0f1802f0d861ea2110ccad199e57940754217874e03aa10ac8ed0423085410882171c2d085602295fb1c59078e0f1802f042a08843958223841a44cc70d422183c608660229036842b078c0229037005e078c10680450e5638c2106c045041a38b41108e12841b08541078e1683c7082c25a413b9d3a019e3a68ea2808b00bc033820b005e011409d92f50269019e2fa820b1901011601785f50416011470b80671c92089c6408cce80cf01146298c55005e17d4105935d040a1cbc03341d59902042209dd5a5005d04269be813a808b0114105801b005e56cc2fa80d31902131c111822119a50116105802f0bea56bc022802f048a082c00d95b30bea07541c183710ba6174406984c704465aa2022c20b18de00be105822d054600bc3ad81092bfa0114117820700b6075413a82930162009c26a89bd267e15c2022c045005e1d6c15181092bfa08b41df802f05460424afe822f0701042610c820d1c4501160c58044805f08b408483b9005e082c90a838129de078a017c3b9021208b4017804504fa0efc1c040458416006a017c3b902120a8c105802f031e04d405a9351215210a2017c20b008a4fbc0178231060e3a521dcc22d054604242de864707721b5c183c3071cbd1b5e10c83071c5d0426151822d0416229c2de864702120ee671b82191d290426105801b041608b43ea82a3008a40c42d283b9021216f62de82312d6d04262d485a5021116f671a821719b50ee637682a3045a082c2de893f063a0ee22dec141128642d2151c22d1ca20a8c9e58e2d0426385c01f820b2066084c70b864721a6395a151cc5318aa08b4105822f05460cdc1c084b50eb6016c99f85710316006a2b8c29328d217f225ad361003510a6030931d2636576444985fd07db12d402a42a3845e391c1058c7d04021d6c00593ef07d908be116820b066210a463e875a845b0a8c1168e511c9208cc1178cce845b55cc105822d06df0a2400d42a385465a0c73682191c610a8e72889c91c9108be2de9572845b55cc10586d7045a08bc10c869f06de38c402d82a3267e17f4738812f0c6234fc98485711cd10a8eab9820b045a08bc1b7803f043238c402d8c5918b6026c04f83d90e46082c116822f043238c4640836e845b1b5cab98e6d045a085466d8e3500b6081401f85fb0bfa3a4c3a38129025e36646a2930905463a023a3c5fb0bfa016c6308c630136027c20e87239fd605a463e46d79cde08bc74841e3a4d604d401f81e28bfb17f436b80548e3f0f8425784228e2b15dc2cf470b8a620152225c517089506b62ab81ac8e0b034c0d547018faa4de4a6492be8dd701041ea459f8a6e167a341c14700d61a0a200c52912b20f1c37684010c06194a36dc6d102791b6602a85310c511a96b1986f1028e25641ec93908d27009c1e194328d1b15dc29c84b30b311a2e26880548d071504847466d87ea0282245c0550916470a330c3e50a3d197604c939c8cb30f6425e819a8c57004c02a4629895a18961f084208c230b6402a444b87c610821dec36b0a82024c9104009889e112c2e483bd0011167e25c8598832b133c0ca446f897610f626f83e100ed0f061f0847e868b45cc3b5430580ee4e9c21141b590b603da082c3452bc502deb25809a80ab015408290a9016d04160288054816f01540da81050e2a02dc48888e500aa06d438a87eb02be167c49887850e7e105484191b507121c2c0a3848122e22224872923515d613d409093b7128d04164cd80b7213610f42a1883d216e24442cf95750e1502de3a28055074a4e142c487030eea02dc267810511063fc49f140b780aa0e944888fd11385015618283c106ea21fc237891100aa02dc38195710fea1c2a1e0c46f07820c142a08055016e1c0c49885872afe1ce446885d32a921d141c380d304e2228c0d5446f860a015481e80b6860b0c1421e856d0fd64a8c41f860d08de0774308447987c211e2237c305087a15b43f592a310824394295857908de24440fe923488df0f042bc8533099e02dc38189310b0e1d141d1949b1bde3ffc069948f036611bc0ab83c30a3d0f0605b8703060a10f42b689310ede1c2c312883d107e210407d860d21ca1b8448887450746) (ReplayFast.packedGroup 6 0x2941bb9008814b042c0a680a5018301544c880bf89522662052c10b029a137c31487088007582c085814d04c602141b980031c46385c35180550e12250401584df0c5100ae1bb94128007582c131808506e62504001818b0bfa00ac39d81e2805705b4b00400384ea0afc0d7830f0606050472d4001829a16740008e5901ae00ac089811119c6353401d80a51d2e0edc0718055031649ac3d28e451c560834ad48e390486000a052ce590226338c017825125da38ac74281cd0b9e00e43e6880900660f2429e89908067126c25289988057000472c80d718da034c4ca95cd01d6025c6f786eb08fa094412b8e2b00070c3c73a4001814a0b7c0008ce3000600cc6a6813700564c3472280ab05ae0a1405f8e2b0f3a1e64ae787951d2e17443f98e3929aa1aac02995e71d4217bc185403385be197a001c0a501a6053405282df00aa3a7434e8e970002338c6a681ab08860b5c001879d20163c14742804b0e7617547519031063638aa000c0a505be0154636814d025a049c6a681ab1b4202a400087711d3a1a742218e9705ae17bc1588e850b92030409d830a800304b46a681271b4202a40f28e2b006609ec05f8e450f3a1e640008ea106364d047518e39054e154c42f8e97041e1c9473a40a5829a029402a80c50c961b1435a8285050e195c3db8e971d4238ac0d58977021e338c01e8e07041a39d4114929e818b029402a82d9029a03146a681ab12ee043c671803d1c0e015c73a809b0296034418980a327de3a8a062ce9d014a053414182791c56391431980c519c6188c18d8e851d461cec10c40c5850638ac06680a500aa0b640628da11dba3024602834504330c646f440c59d3a09e47228633050638ac2e580a500aa05340628ea10da609ac97687e71d0a1e2c4ad8218818b1ae49a08e970eb238e2052c14d0d1e129c06287711d3a1a7474b80a509760ba2052cd4d12ee043c0528ce2818b053425384a10952167424a8c1307c2192c142827b050e1edc7158e45035657344bb810f0066031423b8ce30f3a4d040528e070f96376c8d78e968447025c075421b897a211210cc5cb087e201a106c3d708f904ee2e885d30275053674780ad815a388418d830f1d1a1c8473540cf87ca592c03b40b1815a388418d83191d1a1cec6f040ad815a02c412482851d120a0c0d594c9045902c605682851d12027471f8cd9029a39ac0678e87016208cc2778e8f0faa0b6411b80551c661a440298e8b098653343c240cf815a092c067414d815a0a0c0a680b112a606aa0a6c0ad048e1f52058ce8719b2086c73f40ad813a38fc72780d703c2077c056821919b249ac74486330162459411c8e87041a38cc2e1864907ea0f5c73f40b19c9e02b410c926b1d12336406b81df005e027471f8e6b016208f4719829500a60c4c18882fd1d1a378472e9263064220ea058ce6b0432042472780d704c223ac18882fd237a3782056ce4f01ae077c01781d3013a38fc11d8251049a38cc7438e6b052a17ac189831105fa3a346f08e5d0282498c1908267014e02b401380571b2d027604e80b11c423a3c0a6831b0e423a320a6c09d0162088c71040b1816209dc90a8e4f04323a2406b825104190276058814d013a09dc0588d43029a365c02a809d05be040466c827b1d1e3a2402a82d91a86388436686bd1d0e3a2c318831b1d1a089c803917d04520c0c02d82011cd60cc472e42279172084639d81aa829b01540588d43029a393c98682df1d1209dc16c8e2104223a2c3188e8f0d9a089c80381ab11721cec116c74d1d19089e05a917d00c24d4410ad0a92bb1084635e8e8e829b02d402a80b10582035c10c8057029a084407b867b1d1e1ac41498207049a12ac4778e6b05f20bf472e421181620b0410c80d70112084412681e11cd60c4c17e83111d1a39746f081ff24c50846160805505261ac4747414d81620b0410c802f01ae02d402a8d4303ae3a2c10a8e21052600cc0a68e7f0b9e0b4c16080d70162086410a80b5044e3a2c02b8210842b485412885fc842302c41608219005e075c1498215029a0842113c2c1043200f40d540b184f2393c06b818b0c2a09e4727818b1d1209f471085cb005e089c05881d7045a09141178e76848b09f4710831b06060c641878e8d1cba3784735832f24c508be069838905223b74aec8cd900c24c4471987c90536214a116c2791c9e062c74486510f1a0b1c069422784f202c40eb8c5d18be042401d827d1c420c6c1818319061e3a3472e8de11cd6050448e8027216a1394b2542159c42027c07f8215016a02741298223861e39aa10ace2103ae0c641cd8de0829b027410c80571c42350c06b802f0bb6010410a814d25da0f5c94f8e86829b010401386991d0e095c97d8419029a03fa10ac5db042a035a10cd37301d50856075809701120f5a106c6a11831078e0c585fd124e137c225842107c22b54009868681c70edc36e805481af035c017801b017a034c07184a503c5038e4dd89b50cc62eec43d40d781c6083406b802f0036035406681d5021602f44dd89b505a2150c710884922521dec10a811701b2036c2f8887c842b00bc08589bb136a150c41f860d05a201ac18d83192c6659546f083cb10f613a473f420d805e006c07181d5021602f4325818b041a015416389bb136a0b445f2856b1c4238fc41f88190f02))))) (q (q (q (ReplayFast.packedGroup 6 0x18848c2814f099e160c1f780cd06e64b442df83e9024a0fa41c383810ac60d4c23f81bf91ea4182092c1bf07f9041e36892d0817f15dc2c1804d052609d402383d707aa169c2ef84cf017e12c49f9837f050102fe0268293008e0f5496884cf258e15dc02a8221009a0a4c02383d7258e59a402a40a5816a015c07b4095a9da09c40ff83a306a101363ea820b009a178c15781d313ea40241eb821724d609f414180cd017e1a3c29e80a511ba1b7498484ad0226034c27b8377284604940838e451d3a3a5c04a8e38820f005c0898c951eb23d546868efd20c220a42f585f7109e40ac0fb8321267a1ba41b340a58bc601341eb80bf042e0a0c069926b03b2095405284812612086421590d309a61d340838d9a8433178c02689f50e7606ba052c283014a034a0ecc7d50bc601341eb80bf0a7a085c066828301a6402427b82af03a607649848403095a0ddc03082610e36184c99e41d98a7a13dc0e9837707ca021403b40bf83b202fc3c287030b0e086480485e3009a0f5c27b82af03a6089c116c0cf06ed089e0ec80bf0f0a086402a8217050649ac2f1804d13ea0abc110cfbb112502fe0ec821900aa085c14180d324d6259405f8227044102fe05f88d2844f11b4262422183b2086402a821701a649ac110822d044e02fc9848fa2845b1a7c3508f9d1b9e4c240838d228443076402a82170506034c05f8f4f26124b2468641d98432015410b828324d6178c02683d72b8e46d4090822103b1089e6e981071a4d08862f1804d07ae085c02a8219236a0484141926b08ae224a10cc2170bc601341eb84110506000c06940bf894202fa10bc04d0bc607be4fa81b083b31a244b241c9895a01520e3c2df00a904de36880548183072410b81d707fe10540ec81c702de05c409f851b0a163f4402880d1132a5734b1b83290096012485892630b6208240f791d3018204dc986801b28ce278412e413785264e0416c876c818316c42d4851b0a160304835815b08ee04dc09e41ef932a086402a81ef08da108c253809c8433573410c829300361b0412e42198d7a40a210bc1c702e215fa0ecc1d9038e05bc09f8fd100a2072407b800d20ad076610b83ff03b20e0210bc1c702de01440e480b501ed085630b86cb0141079638981e4841f464c93c80f6841b14c4256843c83eb1e1426f875c83e71ca438c85f30811031e06384c083e30b640f0829283cb1c6c47d41e380be57620e8c783004d06fe1da82fa82db0e943b183a324fa147a0b1d1910141051601e80fe82771a3c09e412d89762332087c1670cc103d60b3816306e5031e253834c8183015405084a70b420d32003c1450182006c00380f5021e031c1f5812d02da314c62a81df03c204d40c780b502763f9c36582611ca206fc25680f70e3641820dfc3d7255d05b60868d47204634e20a2c12d028a030209bc5a1097504b602a80c707d603d400d80071fce04b490a889302da093c38e81bf1cad04b606383eb021e03d400d8007026e0434096824f0e3a2e7c1898d4a837f0c4c5cf416d821a1a546a34137805e04da0a2c6c71fcd04ee00d810f1fce1ca43968260826f38ec71688951a75031e07a80c1018e1acc2ee92fe818f030409a846d01ea006c0c781df267a031c8d88fe6821f030409a8fe7021e11b435d90df037d043e07a80c11fce043c363813504fe569c3cf80610682509c104412d821a1a646a2410f826a018400d80f5047a08e400380c1051a063c44980b503c2077c02a802701ee5764256928902d60f5cb2b8379021e0512089c9650daa015207ac0c1026a0a2c05a80f500c2576485482090b4a3f9c14986c702b503d600d80f51c2e09647f3831b105d03d600d8259000e043469b8fe706361c846a54007800e04b409a801b000e0a2c05a8293199e030486f806107d657648548fb919b61a6402a86c719c5001e6678cad018204d40ef8113242a3334055800719b603d466590df04720fac5cf82990d32466492882cc800f32b46678113242a333405581d103be0304017824f047a2e7c66582951fce04dc1f585ed0c6a09bc3f0878703ea07cc00383210646461466b813b0dbe1b9442685cd19c104ee43c8311198504de361813508da46c431b912719aa1d4419281f08227338c66e818f199e030409a81131fde1b2c1f5869500a9044e66e818f199e077c060848119b6044c130869f00aa1c8426940f599b6333c65680c1005e48546668ce3052a02ac2f58135051a1b1c02a869907d611b48d8884704ce1f84190878705724ca40278027251203d2096c01b04b233247f3831b2cc1044e09a80b5051a08e40308b9f01ee576417e893506f23342087cb9f018204d4149810d1a8e043c130806101a2050417e8d3c821f08f47f78d3920463522060c14d0442085c08980ea814b0534019800380060294087801f014a000c0608373049a000439080e28223142c28d842081c70b740a082808183000c052810f019a0424060853d01c60f8407b40e38982038c4ab85fd042a46a2060c10b01820532087c00107ca021408480610e56038e03b84c104ba13dc80440d787c2035426f8377060a026c0c8905a8007000c25d8003021600bc0a680d7164612a438540d7829a14c44c840038006029608580a4818b137c21040a5829a00bc168400381aa000c00b808512760422001c0032c16) (ReplayFast.packedGroup 6 0x133c057814f0822100c209840f009a097c131827905b213142c2805f0b5e21bc31f806111d610d4aec820902d6091c2ae405f801a15e403483cd0822103c22e86ee80534154006c00d282216b401480f50b5206fc03484110826103c0268653033621e41404029809a06fc006804705ba038c0ac400d83ea01340578293037e046c100814f00d210442018413081e169402f868f095a003435f82d90da2092499e822102021f9410b8029040a41740ca820300ca0d24a49405f8b5206c4034814f009a02bc149813d07a2028c20184130aaa15640d5805f03fe58dc0a0866729b221e20ffc04d015e028c0df81fe80bf01a40a784c50b0a06fc08d84110826103c02680b52bb20184830825f123a017a0ffc37900bd07d693a81aa837f177ca08821080bf00340a781f5027a046c03484110806104c207804d03fe4cf42338585037e504406682790b4e5764030805f04be0e042b0890f0ece08ba0dfc0690236053c057840f009a58dc05180b52bb24cf42c281b10aaa06fa0ffc00d029e13142c2800d029e07d409e80690806103c02681ff21da1e143818b33025a06ac9c1919302d907fe0348403282209e41c383810ac63b2457d41f5801a046c057814f00d210442018413009a0a4c2629411019a380402a81a903fe119c23695d9115a259402f81f483ff0154a11878516660d4c449400d8236053c0348413009a12b4006933d0bbe07fc11ed047098d07fe11b86d121d9046e03484110806103c026823d001a16a42ef83d1023607fc12242498da23ec2122c5891c0223ec876962503ca318428f41ff863e03041d08878823701a411e800d07a2177c2d280af0402053c209804d03fe046c14981f10da232243478e2b1a9a3a744fd8e388237013403480af047a00342ef83d10b5a046c1ca82450501046e02680690826053c10080af047a00342ef83d103fe12b405e80d909020f1416082d902361e9c3d58819108604645928b232cb62c9a0ffc5ad03fe03342f8424586f209d20ffc5a50d1e0a4c0f886bf0da204043f28029040a0ccc4f640298052357c6be8d35056a2142014c9fb253e3c72006c069095a1a3c0578201029e1044209804d28220f6c149800b001a00a435f82d90da203dc0ff8101235e1f3c4059101048a171c30485e91f6909162e186092666179c1028f1c847b053c2628245047904066d68cf302023562122c0690b5a0f44122851109aa19fc0e24245848a01a41e885df082602bc0a784110806103c0268249049647e4755424b809a01a42078413080610440a780af048a177c1e882490b5a1f8c2f842498b5a16a4236867f01de044c309813d048e226443c90ec848f092412f834b0692091a124c3350676091e06091aa848b01a42088403081e013411e85a90b5a177c1e882450b121c1c0b8851f0aba15541808784848b162412283ad04924e0438d82470a3d092626a952d02b20c22123d6250a8a03340d942458b1215543c287030c26147c39b801d2c4a0bec700423da4ea50440d54237863610aa057c0af044f4f4c9b481aa843318dcacf40af80d2133c05784ad0b0a176c2bc9026815f01a4209814f098a1b243638411009a508c05782ff016a03dc0308142815f053c03484130806176c26286c90d8e08649b39423267a162432a80af01ee006402f87fc8433002c006804701ee3302100c14f00d21044209804d0416089c0a780690822100c209840f009a08640268069081e104c2018411040201340348413082230bc1c9820b029e100c2078055059208dc0ca4201841608043688393185e06546168237991631c41158c308403082c1004233ac4a4e0c82d422790aa1b6c26e4219841604f4368820186c61a6c0ca8ca3119e30e20f7d2e10a42364a0a7c069095e1044209840f009a014406981ab00961cec0a781ef05ae0a2c98d813483df034c0f790c50356080400a8017075e415a0f7c7b30361065619e9444829f01a406981ab0822100c209804d028604ac0a780a3032a075c9d88271073506560348411009a104c0ca80d303561cec0a182d7081e021a0cac04d00d2104c20880d3028606ac39d804b09a2100c2078785137e1c0c39b81b10aaa15e4b12851e829f034c0d5804b0bb607ba0a1c25d003504962679275230501a603480d30356012c0d880bf8af20f52034c0bf009a086430b8069028615e411380cd0f5a16a42d686570bbe06bc2bc8275258e011c267858509c6053c1fd85bf07d204948ef90ed28ca07940ca41258ac623743bb812511f60e0c117d2eb0751089e02682930366176c4c64143809a041c1e98657052501a610c86d100d21b3c16c814307de041c3d692b70bbe4e2c0d784e3010d050e10c86d1009a41541e985df07aa012c44c406984321b2402680690af2041c1ea83d30146012c2ef833880d3086436886c9009a01a405181b306f2264c8764069817e086430b86d1044e158c425843708c6119c16c804d07de041c3d683870b4a16a42ef905d27160bb40a1889900d20fea113c585009a06c408387ad1bde177c1bd90ec84431a6c5448c48843302fc2d04217987a30e40808c46817f02fc2ed83d70f860f4a0ffcd751b9e040469140bf83ee02fc4c985df0f5a06aa0fbc57703b3034c0d840bf8aee02fc0d88107808e0f5205fc5770362007c2978af900960f5c2d480bf020e)) (q (ReplayFast.packedGroup 6 0x20fc40c9055017a4ab47ef82d90c562482092c62b002604942a18849225220fc3068969093e22ec2a0836d129e58cc1e283c7028e0cd43858163124201ac04c94bf1682065a092c01312923f14315883d09f626da084c013135e127c166812525ce054c006804d021219f41b683148213042441e90b70cea55d4315864e824b19e40848841229e20f485b8821002626bc24f86750c56193c212957511c619f407390f70d061002073c5410392039a084c0130a8626ba075c2cd002618ac40e861b0fb620b44b486e281cf05a41f085850e160cd421e870706da4314996877e81c3185c0a640a7a4c60e1a023c04707aa0f5c2ef90e28047098c12d805b01fd004e06981c7014e06ac00d801300a2008c0d885792326078c31583a92c6e050443c81590b6202241048142814f034c0098051004624a40d59057028258dc31583a88027071c07080d3003606ac00980150bc1004e0e380d3003624b404980eb00261a2c09a81ab0296054410580e107360fcc06880a70402066c0fa813d2b720b3c0924023838e038402880230cea034c00d81ab028e039c37192190f1a071c3a0856b2792439c41e806b104203ac09a83ed0d160364303891681cf1e3428a892d01264e7c3bc874121ee0f62011c02301a606ac0a3848b13322bcc0d885791291008e31580e700461c12073c1c70d16034c111801a8047071c01180e181a60a32011c1c70672008c06980ea8047051c0e380e10b0a0ce4383848b00a200f40ea836b05a201f406989952b9a04e46f780e70786009c349802302820e248d088fb05261bb4325826703821634448873f25dd038619c848b00a2071c07088c311c624841c88109092e0532084c9210436242c9e4883d005e06ec07d81972a12025c06c810881c30ce42458051038e0bac38584df01c212140a640e1885e0144357858d0722038433895231116209423083dd00ee025c0ea42eb89060f7c19e8821107a4a84357858d0e7e0baa19cc48b00a20fb434583390d5e1634a5888c286731a2c1f6848100a2071c29492a1107a210407d8821216e453c19e88e31246247c490873f07221efc3ab84fd0dfa1bec33780d300360ce41de80d92a12242a19cc68b0902071c00d813504160ce219ec607238a03844eb42f787c20f6432c84bd02a20c1204ac70f01290706325852514ce187c17b92150dda49fc0a38871038222ea19dc5330e010ce6035835e866b137c36c4333825e006a05bc2ed082e02da011c023275a009a0e8c1d12bb10c967ae874d1eb10c8e2c1858703290c7e25d829d87ca028201cce851cb238e47158e971b420a7401c860a86171a3c18543118d1e1682184c68f268d0856347862080ab085402a420d841a0152183c68f09890c06347851283e307c402a42ff8c520152081c68f0205056e347815a85f326b402a40f381e60152174c68f07310b7e34785ba85bb1a3c28741758d1e05d216cc65b00a90b4e492805485a30f9c02a42cd9022015215fc7fb00a90ae6347903a856b16e402a42b18cee0152157c68f06a50a9e347951685471a3cb2042998d1e0ba214ac68f13990a2634789ca850f1a3c4e042818d1e52b213fc68f08c909d634793d084df1a3c813426b8b660152133c5ab00a9097e34795d484b31a3cad542558d1e419a125c68f2b690926a328054848f1a3ca1342458d1e1d0a11ec68f285508de347940a845f1a3c83542218d1e2a0210bc65500a908463bb8054840b1b3c02a42038d960152100c6c700a907fe35d805483f71adc02a41f58d6601520f1c62700a9074e3478686837f195c02a419b8d8601520cac68f0f0900662c38efe8023006400880fe81bf037c06d88e282e707743bc414f87ea32d209ecf21131e33fa092cf451a1a0fd47aa4123801607ec818411b8bae074c2da812281eb137c22540ddac9603fa057c029029901fe02c8165013501a62ed84cf26d20492032c0dd0ce9017e81687170a3d00a60578069081e00342bb859b03f200a425c8121096e160c20884030826013402f90830182012c00f85f10a8a03dc03093830a3e1c6c1be825f027a09d202fc0af00d2103c00685770b3607e425c8121096e160c208804d00fe01940ba857d01465044267805e80cb015403280f501b6037448b407f80fe0152057c069081e00342bb84b70b0602ba080c17328bd03d633a89af1d4a238a057c7ff036101fe3fc889305261a240ba875f1bde5042032d33d0d01017e2bb859b03f2160c344843b0fa100a6496800d801a429c009800d00d2133c057814f0806103c026802900aa131409e89e30b0a0a4c02f806513463922032c01f0566517a02fc01f0eda06541da92eb0e0e0acc1ab40298026053c100801f001a15e403483cf099e100c20784ad00521db4383805f032a0ed497581f906c9017e2c48a89267a3102014c04d270200342bc845c8027003400f805f06d600a402680690826100c208814f040202bc1e683cf0af2133c07a801308a61614256886f00aa1ff41bb81af00ca1cec12e947304f21e147dd875100fe1a0430081011c4e0c6c74f4101a66217b43e987d70fbe200c13586730c623902009c4c505b2004c13a825d260e044c3908237047903d606680f5098a03dc16c949481eb033400f80f50af2133c2c284670aca1d243fe40f58a8a078a02fc029019a00342bc8069079e) (q (ReplayFast.packedGroup 6 0x99c2fe403b81b22012015c50d1872326c3368ca2803b0334309801589aa0dca005c2cd002603fc30b80dd00ae1322001c00300ea004c01582ed01ce007c00583350082026c00a80170b7d002e073800300ea00ac03f801305da011400e800b0136003c01f927f00761db42c8403b8076460c01f84df0b12004c0b887070a3e102c18a832f1212072a005c01f00ea039c005801500ae17041d0801f002a002c073807500ae170400b8003005601fc3b685910676058203fc01305da137c2c480c1007a026c03f801700ba464c380932d0e0e04144d1876d03ca50f47b3402b80ea039c2bd805701b2011400f82e100d6000c2c482cd002602342408709075a058c2aa802b114902360098119109244a408b811d017a0206160801a80eb039c03a82e10a824e44422814702c604243a88045059a004c384955d09c101d600180751166006c07380cd01aa0a442a2808110021c1c0cf81608103000c03a801b019a039c0098045116603542f880d905220e24416849f02121bfc8b887bf111613d42948825041a522c4854075800601140738589002602342528091014a1db40b88707105a1f0408f8075116e3364b44820506760202052c045011a004c25282cd01ce15049c8816301c10246073854b008a004c04684a5000620b43e0811f00ea22dc66c85330e02081409b8362811b039c26f820d011a458c371890b0212011433883b310590236001808d0f820114001820d011a039c170899f11fa042402280132d261dea046c70b09be000c073808d0af64e44422935103de1c2c26f87d529921304050813720990236106870b0006004c02280e70eda007404687d506760a0c13b84c1026e03cc9d78346811b000c0738081114e0cdc060927e8103137409b81da803b127c2498a6a80070244001861101ce0074052828b022a15ec1ba8081011a22940a580d0814b00740018611051a078c0738589009a09340aa80a50af6150404088a50bc202d40b2919710ea058c0c7877d056a147a052c115003b000c00e8611051a078c084875109be02140b780a5009a0784126842101ea146439b8111031e2b5415f4111842e48540e140a581ce000c00e8611010a05bc14681e300260a2c14980a502d604440e2416f851a0cd4026829302d70ddc89d416382ca20cc1a2401d8122007400180e70c220a340b18165011a06ac419814b0b7d058e073858903c6000c00e81c901221844014815502c618540ef803d037e080444c95531be1058e07381e3000600740e480910c22162401481550362155c02285290902267c2c7883d216e042400980ff02de017402b81cb08fe0e24332952282ab0a3400984cf25ce15e4299894320da037437a871305f1024600180130c22001a00ec2cd0026185c26f800303c600a4048865d003a143426a84cf230657dc0504091800600a426f81e301ce146c0b581650652028200ec01d0006184414682cd03c6004c30b813909be039c2c4809102aa02d40c78217037e0ad4100851f209a0f8c0e1415581ce000c308858902aa09c40c741558c220a3426f81e30026085c15a820102aa147c826896b19810246308828d059a004c30b802701ee185404882011981007607382cd0026185c0f18139003a004c07b81c482ab184414684df03c6004c149828b037e0ad4100851f209a0f8c205864d084d04e626f808502c5000e16681e30272055407380cd09be004c0e28003041a03dc0b1c3e5063e003403b40038272055407381c501b2184405e8045002601ac00184811b8e55620b0c389021201140738013105a22dc24f85230f7e0e8437f880082ab007c073816b027b05bc1b9413981ce007c08a857b02ca0dd49ce90c102962572092c2cd128602c600680b0822b01142948013094a15b4416858f107a42dc08f88b7003e042407386e32aea027c4004109821218ac3ed410981ce0b8431588bb008a004c4db849f244a2124894883f0c1a15ec06c86a50de201ac4ac85b7023a02641618872808b0114166881c81af004c1f084df041a0cd402081d0813f1c1c0b8819e808b039c7e8838902ca15ec166862b0a82007c2c6873f013e035c9c8907d03563f5c1ac834f008a1604178917111121fdc4e3832681af0b344cc8fd1071215ec0098151029619fc461870d0e81027e17082cd1122266400f85410af603640b283751bda4e7404c907d073601ac89f80ef118500ae0d5801301aa027c19a80d7201200ac44c40eb893e0532073c0eb059a0424357862b01ce11442c082cd0c5616348b8888d20e60584166862b0b1a004c7e1874081cf0b340848541051e004c0b4836d0e0e039c973938b0af2054c42e93d7022a3dac0f682d907ae05f4384809928da0c52073c2cd02121abc166889101ce1d0444387bd059a18ac2c68013072205ec2808fc281cf0b34378862b0b1a1cfc4cc80130c1a255407388c30e820e44386410980260424092878d0c5615042b5849f0a8616dc41f88490e7e0554306909722521b9c1b681390ef2253c3789633078a0f1c3a78147066a1c2c0b1844711d2245a09cc2cd25ce054c006804d06290496009810901b6049409c854312d220f407d86e10c5626e209cc9ab0c564bc44db41258212007c0b481250af204e4315836d136e04540de82d9136504e6084812525ce0f1429a8579003e004c2b5854312d2) (ReplayFast.packedGroup 6 0x44035828f1332002c37680132b0220c441a88130f1e21b42c08707100a03c4077921701ae13fc019918a80af011401c85850022002c00181770af206cc39d807f066a18440f18154808b00e42c282cd008a57344ca8def112100e631582cd0b1a0b3402b88c31332004c854803880af0b3446180131332000c357862b02ba16342448740807300e43a04045859a26642b7801100d6002c37680030d5e06ac0ae9176807307a42c040118072002c0088533099e000c166874100ae1604022870113760d8466987210e4a30ec62284dc80af00e4166862b0b1a2664001801302be0d7437f81e92aea0e344618889041a43943fb852d252a061a022c1e30c22002c00886f5059a0a3c1b5826304c2048c1bb403980220b341478003002601cc038870b137604e41bb4011859a18ac2c689990006004c44881dd105620840088073041a230c21287408023002c16680110e421c74001889103ba20d43c7882b01f621b4669858106c226ec30882630e8255048b5803880230b34001889103ba20ac410862b0b1a26640098741084a230c106803300e60f1c690800d1a39002e00182cd001600440bb8641059a002c00888910006077441580fb0e8242a401cc2cd0006004c357862b02ba3f0c2c640119286585c00884e3099e0b34005828f005201349c083ab06ee0004385871b019d00461668013006602ba005c01100160114001801300e60b340198cd9001a250a008c011001601140488003002601cc16680330a5615b48ab884121ca453c01c835911f2051c0c180571eca18448b040398006004c03982cd00663ef43ec815f007226aa02bc003002601cc872852b23aa060c0c0815f13be00e61e388b480230114048804d0006004c039852b0ada455c42090e50021002e02280910006004c039852b0ada455c42090e500160134008d1cf1356047c4a188b48017002c04880030026011403982cd006614ac2b69157108243948e783170ad245343ec88b5028e0f14279400b808a000c0bb801305da184402d80730ada002c008803905a6096c1ac914d028e226201cc045000605dc00982ed04a2015a008c00b059a004c022800d000605dc176861100b601cc019852b0ada455c4249129017a035408b80ff01b2013c00881fb0072015e022800302ee004c176824d0e6500460228013000605dc06a80ff00ba0b34019852b0ada455c424912900e602f408b80d90016185c23f8557085a158c0528045000605dc00982ed0022024403982cd006614ac2b69157108243948a780570c06095c7b2894b11f1015e001852b0ada455c05e8611107e2064089864b037e0e2c22789b7002f26ac47f878c80170b3400980450c2e1614006800302ee0bb4308805b002207fc1018201040e03fc02e80570492567c2168017014a096c2f285b50e5a002a052c0030a56004c2b69157109244a402280bd158202440bb82ed00b601cc16680331082439441f881904fa473c4d586e7089e1d3429d401783fe004c001817705da1844100820701fe015c166861700ba567c12480170b0a00440f881ad0b6a0564299800a8123004c0228003014a01cc2b68090814b0b3400980450066000c0bb814d064201cc7518ce1026e07fc10182ed00b600bc72b8e9f1d2a38dc2f4829f0fdd02460018313063a453202dc00302ee004c02d823b048603fc01e88f8810b15e40744045810a0112047c01300cb037c0328916810b1c0c10884df0e161cc2022c0030a56004c2b69157107e18340ee8045014a021400f883d09be1c2c862836b012213ec04789af013e12fa048c0030a56004c2b69157108243943bc877b2c2e051c608408f808a000c29580130ada455c41f849f0c1a07740528085107a13ec22f808f024a19e2047c70709be156c2af81710a3e0f840488966810b007c001852b002615b48ab883f0c1a20f40bb81dd011e13ec47f845f11aa19f445a8437041a137cb0b838f010a01fa047c00300261e343738779011e08fa048c2cd0121029600989b7093e0b3404688bb012313dc05892be811b435c0014045808a02342c2873d066a0f146f7873f0a9a000c29580130ada455c41f860d103226dc45d849f08921d2c26d408d812215b404680748123011439f80a4808b0244022856d039201d405280030a56004c066891712d223fc471880511a90336001852b002615b48ab883f0c1a5a4c014894302e502962b680030a56455c41f860d014901162b680030a56455c41f860d008a0296014894303ba22ea022c0450e0e1be400981c9267a15b424080030a56455c41f860d059a45141c480c12c2e077427040458ada072403a8481000614ac0099157107a208426f870b0e6e0d6402285b7124210bc22d83dd09fe00a49ee80a0808b0d6438584df0392004c99e80d90ada01d424080030a5601148a283890182585c38581c901b21204001852b22ae20fc306883d104202948d9802907ba13fc9ee830c814b000c0ee8966808b000c295856d22ae20f441084fd0dfe01148d988d506d623f2048c0030a56004c2b69157107a42dc046891b136e1e3403a84fb08f211d44d780ef01e219943a986f901ad0236075801280eb004c4db89b32d261e32022c56d0006004c37c85010e6e0d649c4403f8af206cc06680d50c22133c29981e326f6585c441826b0dea184c3d683e3072e)))) (q (q (ReplayFast.packedGroup 6 0x1642408041024e06c4ae6857913ea0f5423c817480bf0b5c062827700b205c402d820d0152096c2e395cf115200e4109822906360c0c12f9341080e105c6418f071e2e017c780425f845225c468b92271a21096e13b805b1c490836062827904ee016402d84810c0608346d4812719de0fdc0d581b1009627d421e8174841b0b5c062827904ee016402d85c706320c6c1068127263a25c445481ab000a1cec6468d24841b361439d8dd080b3016402d84811f1e083418c831b1c1a1cec7d941e587ee1302062c0c50c060f1424083f10982171402c805b03ca096c13c82771aee35549a08d5d042607343e7880b04d1096e00480c500b601742e283f103ca034c6b040c587e2171402e805904f6062c0f280c51ac507960048441006a2a5a062c603078a12041f8811503ca0f8406242598bb601d212bd15f1151095688f80ee81ff176c07f80e108e9094611d802907c20c32125c23b0299000e191800284932544001424788b2000a122d23b000509061858002847f0c44001423d8612000a10ac215000508ee1838002846f0c0400140c7818e000a09dc13b0005040e0818002817702ec001415b82b6000a117c61d0005088e120800284431014001421b88f6000a10bc3f9000508461748002841b1914001420591ae000a101c7bb0005080616f800283ff278c00141fb85ba000a0fac439000507c6246800282eb05d400141ef97ca000a0f6c8a1000507a630c800283cb0ae400141e3855e000a012c025000506e60dc800283c3442c00141dfaa3a000a0edc2f3000507562d1800283a70cac00141d19606000a0e5c8150005072615d8002838f454c00141c3aa4a000a0e0d621000506fe4ec8002837b0a9c00141bb8546000a0d9c299000506b64e88002834f0a5400141a58512000a0cfc287000505e60bc800283370a040014197855a000a0cac6a70005060e15b800282ff2f0c001417d93ee000a0b9c27f000505c6990800282df09d4001416b98e6000a0b2c26f0005058612f800282ab5164001413784b2000a092c2550005048e1258002823341ec0014117a85e000a08ac247000504460bf800282133bbc0014105848a000a07fc23d000503d611b800281e73a9400140efa116000a075d1a30005039e449800281c34cac00140dfa41e000a06bd1230005034685f8002819b08bc00140b18442000a057d31f0005029634c8002813f0b2400140918cd6000a047c6690005023634f800280ff1a54001407b8ca2000a03ad041000501be243800280db1264001405d8d46000a02dc69d0005016634b800280af127400140558942000a022c4a9000500fe0e9800280771aa400140398c0a000a019c4a7000500be2518002804712440014017858a000a009c2c7000500460ca8002801b1ab4001400b80d601cc23740098006128425484a70902042c4cc4003802e15e400880030a56004ca5588492252002c0d881af003e02f4272873b0046002424995c1022e01ac1bb83e50e160282004c023002e15e40018013036202f426b80110a5652ac4249129107e20642b6800d093e053408b802f00e601bc03684730392153c0d281a7123e0022006c011002e15e40018013001a06bc0a3800b0e7614aca55884121ca00e2011c011002e15e40018013001a06bc0a3800b0e7614aca55884121ca008c0198039935e26cc0ae90f9066900ce01180d90022000c29580132956210487280170af20b340d781471822002c39d84e5003e15b424f814d06ee00bc0ae90e701b643e403581c907ca18b402a9422805f000c0068017003e002c2bc81af09ca0ddc00881470a5652ac42090e5246a06c4267867d11c60acc38385852891008e0068453011d005e0068017007219e200bc011000614ac00994ab007220f43bc84fb0c5622ea006c03b0046000c008852b005e003400b402f80161bb400180110a5600ec8448023005d0036006801300060044295856d22ae00ec39f802303c62104872883d216e15e4299803309da051c060823f07121b9c0bd93030a02235487c82fe8067007c006800b0e7600ca01dc0130006004400586ed211218ac00f8023001a05dc4ed89b9136e22ec75385790de61bd40a3957d006700a401f402f916a23fc3bc4023803e18ac001801100161bb48448023013e22ea011c0130006004400586ed2112007c006836b0e0e078c2b68177005e1de4b498611100a45ac4b380f101de54c4aa080d70c2a008a017c01f013d00360018013059a002c3768177001a236c017899d013e01ea017c00d00060044295862b10e623fc3bd400d800600442958013059a15b48ab884121ca05dca87802f1356127c01988b50af214cc380876d1822051c3b9800d26ed00ce00180110a56004c2b6915710824394a87802f1356127c00586ed00e2212489487ed12b20f1419a88d516821b9a017c013000601c400882cd0ada1624005862b0e0e05c4017878d00ea0b0c01d803307c2083419a932d245d00ee00180110a56004c2b69157109244a401d811c805f0044009849f000601c4295856d22ae2124894880501b20474160802e80730234008c2cd0022224402d8003059a00444488149133215bc022800b282600e400986af066a05741e380ec802300e42c28011059a0a3c005837700b20ac410e4045859a011402b889100b7000c29382cd0072) (ReplayFast.packedGroup 6 0x243201ac20f121900c693c91930369003e015800f1c560c6c751400f806e003c015805b00623ec47aa85dd24d6485407089891aea3c8c7d78d230156406426640318056003c01b805b009a00c4069926b1f6e0c9402e84f9007e413401a824d06860c3201ac6f103f500c6015800f006e016c02680350bba485410880e1131218bc02780531eba3d6c68680071e3e3594018935b28a208e477e4053814a35f47938d29015613343cc87dd04d9013e96280a52b7100d602d804d064a017427c803505ca0934ad882ed066500d61d8804d1f2600d402d8325009e082c126823911e63c64086802d01f9013e1d8818f02260c940dd804f043e3c644798053021a01e401680c280b70a1474e404fab621074043403fa57e15d411f84f6801f003c01bc02b00cd003e0158037001e3eda01bc02b006e003e08a80f5026e174431e8639003e0d9c1c2832f10f20bec44c800f049e40c201bc31b063a3bb44a98e0e8063359478f8dfd1e8a02ac01b900d006100ae3908725005600fc90581ab2136504c02780d2807f016c0158253036606aa015c7250e421c9c39d8c6d007e135426790b5005500fe390805b0e761c9403087210e4a016c3938717007e17642d3873b21360924000805f1d4204cc1dd808880bf01f4027c059018d00fe39387210e2e016c027873b003e017c0708063027606cc051807f04e200fc04d80cd207a1db40a8839c8137007c48985f925ce055c28f83c30ed900fe32180af007e02e490987691bde244a044c71f01420f8c01f40638e42016c39d872505ae094c06380592b8e05cc96886f680bf1cec02d87250e421c9c02f82d704a6031c84e805880bf1c84392805f0e4e1c5c02d804f028e007c1ac813b188a06cc028807f09ba22fc0fb8063108a265415e406382760144031407f8266000203ec03d2c96064c04d405f91c2139c390805b0e761c9402f806185ae094c063909b00b1017e0d981b080b71c94390805b0bb2038402f85d901ea54c4aa4857902c9017e0f68c9480b71c843928e9d1cb2023474b4059847e0942027c945299101062ec8074805b063c149804d2cfe241401682051f2601fc7ca8fef13ca04d2016c02d00f635e2016c4471d39009e0a680d300d601440998129003606ac1058097012602240a392190362159c05f8579004e00b47428039078e26bc873882c807322dc8738678805b01ac448899914520f1c70491f7000a3d146e28431052e3c82013c22f035a439c0d340058316010400280a50072171c1128027130e013c6b98d7d005235bc0e687c70f9240ac3f8913d005a357c6b480b1037a17ec1d184af279e053a027c027007200140c5921504f6040c02c805b0052013a02dc04104f648540c580050072009c08185c7044a261c18d8d7080b3171c1128987014a0c6c6bd404f84f648540c581030072171c0028225004e261c31e805900b607343e387c920561fc489e802d009e356a02cc27b242a062c08180390b8e00141128027130e06f43b2805900b70c6c6b640598b8e08944c381cd0f921fc46a0802d85420b2a013c02d04f6016401c8333011201f4094818b242a075c138802702060c64181831b1b0e05046dc402d80b200a401c818b242a09ec02d802d0206017c1fa831b1b85017e13d818b00b648540818061007100b60c58005014a00e411280590052016c02f921504f612bc058802d0206018618d8cbe805b171c154802d0f9a1e5c12b807900a634c202fc603197a37046e68d330312573a02dc18b04f6180c00d818b242a09ec12e806104c602d408a8209066e0bd4b1b40598082027201cc04100720272027c1e300e900e600280a5242a389c31e8259242a387c02780050316485401c8e1300b634da01cd215007204a46c4404f807209ec199807d012604a431e825900d6001490a80b1037a090c25985471c3e36240c5921504f638ac081876505c60a843c687410dc619d469b81ab088a032a01cc005014a062c90a827b0c0600e40278029118e04d486f8142809f00e490a863d008233641fa82591dad00e631e8603007209642604039800a062c90a827b0c0600a42578039009e02c467a8059197233ac6578ce500b700d48dd904280b3180c65880591b5a34bc6d1805b039e369a02dc29b0246369202cd0170f221e4c815879b20860392027c0a51db633c46d58d57006a08c495540398316485413d805a800b09ec00292151c2d001613d8005031634ea002c63d04f6180c02c804f00b2485413d80050b8e180cae788a910aa4c3c18c8303063633146808d0b02820cc4827400584f6016401480a9007200147264039a42a09ec301820b045600e442a8cbb095e4d44854931a800b02a4002860304f6016402f83f5199d017e0c5921504f612bc3d18cbb00b7006c12e80512635016613d92150316040c2e3921504f6016405488a9041600e41098229097a0cb43b6831b06063bec1988f2c80b3010413d8d8f04f604a418d8f4c80830174062804104f618f490a82591e8a3acc18d830f1e861c84798404f84b2079a020c05d018a016c0208f41009a0a4c00480d280830024062827904ee016402d80411ad63b642e3804f024e4d046df8f0f0152084c454404f80b6120430181e51a35010616b80c504f209dc02c805b00be35540208cb3191a013c029933f1ab9010613b8279018a)) (q (ReplayFast.packedGroup 6 0x6ac0a3955d090200bc01182f71365008600a81f7133215b4951883f0c1a05dc04281d9002b005401989af125a42a44d58471002a00cc4d79083028e246c20a83890aee00844e789b7125a20b40af9171111243945758181030a14dc03580710a4e26d44a484bb06ee00a414e4033804226dc00a892d105a05743c68fc31f96035a010d5c7002b26640228015002200844d5805b135e4564416847102be1c440a3803280b700844d589990ada05fc3c640219332011400a80110e060014010882d2d0e26bcaac883d0fd2526c1d1878d0cca50c4a3080db04ca07ac0e440219332011400a800300221c0c01090891292526c1d18745099e15e46f782d51fe23ffc3c6843b081a26ba019c999008a556442090e50642057c01989dd15d500ce4cc80452ab220fc306884121ca00cca8789b50a5605dc19084bb000a11c48e784bf00d64dec02c804d06323b1a027c66521b100de39b87330e060042019c52b2469008637686f1000a2524267938b0a66250cb0b873702ae47ec02d40159332011401085950c1e0052010c5230a56252441692e702a600a40268ee51c1500564cc80450b2a20f485b8021135600544d791d3136e55d43c64021933240f44db8021105a56fc4d781db0f19008648d8237097d0056101878c801f086461a8074801701ec02b81ef1086219c01d8665107e183440c857319ee113c47880d9085a0f02004c0f500bd00160078003003e00ac004872b0e5a1c6c0028021034e266402a800b11221bc400a8fa10066176c02780e101763e9200ac359047e016400a806b23d62072019c6f1133201540d38f89078e18943a081111185002e00280090042266402a802b001e1cac396871b034e000c00f800a804300ac007800900221cac396871b000a000c00f8045004200cc03d80370017133c4a1961702ae00a4005822c806f00ac007800900221cac0028021006600dc03088b6806f0014022856d2b2a003c004837500560044395872d0e360014010803300f601142b68003003e2064030887b03f6071c00a8037078a013c29f8966802b08ec02c83e101060644ad880150a3d00de26086252b6206dc4b34033808a20b49c58653129226ac8ac89af29e21e32010c0450e360044001802b02ee4674295883f108218348728021097e133c4a1961702ae051c02d923506d626aa010c045233a20fc30681dd0a561c6c01083a521b2030433289f3004a004c3bc4021808a467441f860d03ba05dc02e8943005202b2002c051001e0024395802b06b200cc0028999135e018c4a480d3006e00a40104063a716585c4e2882c804301444d789990de24444010882d2aba12f4111843d136500de02889af128625243789111004220b4aae84bd09021302002c03300a2003c004871b0e5a1cac001801f00560d6403d8573000a018c33c889100ae00dc06981ab028e239c45b8375097a21ec38f896704421de201bd009044e00a401b4063899e250c1bb8029019d001603d8033001e002438d872d0e56000c00f802b09ae1bc40308005090201bc46183e1087a189407f84bd012e022c8048ca90eda08cc1da8e00800b014403086af0de215cc03d8359000a1ec4411886500c6207420d90c70292057429381870a9a20c4035881b08920f143a0871f0212230a031c37501a606c40d5801b0aaa57bc16083e1017600ea002c0610de201ec40c860d212e0a940ee80df017a20741e281ab2b9a0dd425e84550296054432985ff0036271c260829d02563c4c78b80050a090186378807b00ae4894aae883f028e258202ec0570ae6164c4218867107a03ec03d8679116e550c2a890a3294a060c3bc4033801207642bc803313322524025c02f2aba034c01040338e0a003c00481d90af2155c2aa871b0e5a1cac0088003003e00ac0d48033009608f402e806106ea11540a58151003611ac1f4827b0a090186015800f00060024008872b0e5a1c6c0ec85550aae15e40d48033009608f402e80512326018400d836b24fa216c09a90b5049a038a030c0f50ab2003c004801100bf09ec278405d803e017449481510526179416b876d14ce0e7a02ec01f2c4a147c42d846907d2526c02e813505ae1db40a5839b04e2141202ec13301cd012e007806d015900ce02583d480170bbc1eb85e3006d0026015892d0aee571c00480510d1a46d42cf800b00661f6c49080311176052410b4033925a571c005807b0066242c0478c0102fa22da019c73f125a571c005857300f6106c019836b00ba23542a488e280bb1cfc0bc817d116900ce03d803112ce21ec047821a806300a44a1400b936e20b44d789b30e7e05740bc89ab06d607c44da40098056003c001871b125a00c401980092432420c8da8043005204842ba80348013571c4db873f125a20b41ac89af02ba414c0048949099e250cb0b8157028e016c1b589ab23ae2bdc4bd90e50242002c0c0405b905a26d405b807100523362019c0310f1a24b4018882d2b8e26dc015801f012200cc4d78415236a0e2401495230aea221c30680e8806701cc0198154806300ac00780312b8e15dc49691b5005215d402d8121267a01940df80af1b39016e02a807b036202f419f8053917622dc33c877900e60552027d009006e176c1e980fe806f3e8418d8ede80631c6c396892d003e48648418043236a4e0c07c96250062) (q (ReplayFast.packedGroup 6 0xe940604003802a00b401c803f035607bc42188670362155400184df07c200644ca858500f63a7400e8031000e081c11a92d28063005426f858b058204ec0e584bb027219940b68774803b06ac26f8019027e1c0c0a8810f031a0fcc018801c807700ec00a403f802a162c01d803f035e15e405e802d005e00540f7883f1032015c03d82a5089a13646f2403f802a1d1405e80390b0a00b42b581ef107e206403d824518ca10b41aa4039802a00b42c58057049500b600a8061002a0144001805703de053441e84af1042034c00a81b10af219e44b381090ef1000e00a80570ad600b4035803300a2009c01f80030e8a067438180470096053409781330356006c0a380930071011e26785790a6637bc0d881af2c9602cc1fd4033802a162c02b803280870e9406082e6805b00542c580570066005402b814d005a00fe00a858b0077004403d8e9c805b00542b594c1107e183401682c1026206c40d58579028e499c03d81c705ae21ea016c58b002a1c0c0ce8745047a16140698029036206ac016818f0526006c09a8555009209c4139846d073a046c0734031897604ea017c0150e0607bc4218867109244a402b8779022e004c33c804f01dd00ae07a8878804b041c0154023a19a07ba000c0150ea2008c036802500a200bc0088027000221141d48005003e429c2a085090342066439a81670a3a0e6caa980c92c6d000600a80010dc6207430d92a12172035a017c1f7004b0054011806d0002009449686e3045e1cfc04880130076014c43186ff216e200406890a90c35009600a802300da1d440088047004a08fc02183691efa429cac98f6880471d4401180af037e00bc38a80111d4100be00a8001005e24b437180f3121500be3a88011005d008e3a88023002200fc24084af008e00940b48ff912be1c1c281954913dd00960238031002a15ac03d873f004a1b9c02a8887111a425c866874f244a1bb49c5877880ab1bfc87d817b245a19d2029c015161e03ba012c0250029011e00a80010dc62074012c0910026075401282db10c500fe00a8751004600441f084df000200fc21e842101fe011c02a8057097a2072023c0271f46010c04c822e807f005425d86030ea2004401f80570086009c0224043827607fc7a7403f802a000440e8741034a024439f819510c642dc0688757245a1aba015c04d07a616942ea85db014603340088246803b01dc01480a0801f0284826802b23d900063a8800f0b1201440008577139e420c90c8043017a42a401f909d008e0074011819f015e07e401485f10a8a301407b831f053a06cc0ff8c9103e5007600780510002486405e90a9008e00fc0bb8073003a071497e813c808f005447b81d3120d00762bb89cf213a420c90c801f002a014410a80f1028a010c23580c107120dcc00e84d50df21c6ca108cd30e7a1d5403d8573110e425ca97403f8002003c2bb89cf0a16165c0e280150ea200042bb89cf001e01440148161210605dc84e92d10a6e085403980f1028a34a468e8091078e1de2000c00f2152005439f857300f61d44008800f00a20154018852b259e20fc4218001212e219c014874f03aa1bb4373803f25221de41c480c12bd100c600a85810e82004caba809104a900be00a80550ea208ec0cf80af1f4d003e00a800f0062011c38a805500f600bc4718197122d00be00a873f0ae61c5421781c1102e00bc12240478062003c00a804711c605ac35740478ea2004402384810476016c013805280b7230c0ef891680a7005439f857300f6137c21781f50382180c40b887708921d3c1e286ed209a0282023c75100220002018c015001e01b4018823d029900c60078577139e08540fb402f817a4862007c1770ea21614007873f005e008c29c868d236a426c02380530cf2133c3e180dd0e2600c2029c0150ea21cfc017868d004606b40294047802a1d4439f802f00461a340398539035a011c33c80538372203c443967b09fa078433a4047918a1614267800519a60ddc1ae83e9020219f2017c0150ae606b435780570a564b3c41f9097005e1d3a022c01509be12bc38f80ff01d500be00a86ed0d5e00442b98585000200a474289430cf20f1c26c83e1095e0114035841f234e4532007c0150b0a1d440ae802f00460f840088001090212bc26f804500d6107c03d873f1d3a011c00287510022003c39c80d90e0e4bc42c04047802a15cc03d852b259e3ef441f8359212e41c401b4045802a0044671807100021204635817700b2180c28b84bb0a06236c4dd88c9024a01ec29581e905660b04003402f8b0a00bc00a806d0ea20044022802702ee053406989952b9a06ac6a680291d0a0eec2238e9d022a03d42e8884b0d0a0d9c1208def284a0b5c0ad4045802a01b4019c23f029900be00a815d0b0a05dc3a88577139e12cc039802f0066051c87c87b50f5606c405e9481058208040fc8029008a133c29792d1007e0fec0cd87130e3a592c66d808d19b9011600a806d00a500ce00a806d02ee1d440d580472576014a017c0150aee05742b783c703fa03b2011c1210215008602888390e2600fa00ac01501a606ac0a38021004620b423881f7002a01444d795131331008e0028147002a246c496851502a226644a4955d090200bc26f84bd0a0e0c12010c01512360084416892d0a2a05a44cc894901a6) (ReplayFast.packedGroup 5 0x150006007c00085872b8e1c0c3a0807b00861abc00284cf0af214cc0cd8377036241840d180d2800b005400180010e8a571c03d800500121c0c00f88910de2002c74d9381000e1774024809480170034737830f05fa3894b1c8e60801306ac0d793e9291215e413e9639070d001e00a80030002571c03d8005000e1604381894311221bc40048f811f220d6c1ae83c7137604b440e40098e8a03d443c84f1242a23ea003c04d0e7623ec0158eca8003000c000858d243203542bb89cf005212040fc81af125a4e0c0fb909b0a72007c00480070c9e008401a94210be1002600a8003000216342bb89cf005224b43ed807b000a486429c8583003e1cf43a4841b1176066c27583771cde087415989da800f005400180010b1a486405e8577035e24b49c1857300f607dc2c18355085a113c40f9129022e16da001c003000e1d14381800b001a003c1d18b33286204143dc80090282062c90a85d10bb6194c4a1919302b200f400d82f504c5003e0018007001603d408a8745001e084409b800909e2062c00d8005282d003e00180f50016001c3a2827309e100363a2804102de09cc1d180a680171c140198003000e1c0c26f800b008204dc002873680171c1400680070e8a161c001863b1bde09cc1c386372936137c08a858b00160b040ff8005282e58e401b400b8006001c3a285870c7637bc00a80070b16015c0d5814d017a08ec005802e801b0054001864b0c0612ec38281ff03a2008c4354007802a000c325858b00ae00040038019003a4dec45d92251092210c8948867004a004401685a70c7209cc1c3800f0c06107c25d800d10e60b0404f801701a601140ad89212c72497415589e90995003e000801109be003c0358027081608ec10c80d9023a004c2db402d8b16004402082111131009600a858b00ae0004003801d26f622ec00c80030022382c7c584d91f52010431b863b1f4e11d40df401d802a0064001864b0b16015c00083c50052007445d9225107e03fc40c853f1241007601485db00d215e40088c9d02c9006600a80070006015c2c5801905de00a401280d52bbd006600a800700024dec08f88ba800f0054001800701a6051c325858b00ae00040d880110af2009c9e988bb244a43dc42184df001e219c30184bb01020032003c0070002000c32581470b6e00542c5800103de210c4338849225220fc306864f00ae044408c81170386248403580bd0c06016482a843d24ce22ea003c015028e000c325800100a203041d089b90b6e044449081630fb6276c75340038b1600ec01f81ab0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33956 : (runProg 6 (evenMask 217) (s33956,get4 s33956 0) p33956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h62 h64 h78 h80 h87 h90 h93 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u32 := (R u62 (R u30 (R u26 Z1532 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1537 26) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z983 u87 87),Z4900,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1863,(R Z5789 u102 102),Z1863,Z1863⟩,⟨Z2626,Z7246,Z2626,Z2626⟩⟩,⟨⟨Z175,Z3879,Z175,Z175⟩,⟨Z1131,(R Z5193 u22 22),Z1131,Z1131⟩,⟨Z2049,Z6384,Z2049,Z2049⟩,⟨Z2830,(R (R Z7378 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z354,(R Z4404 u87 87),Z354,Z354⟩,⟨(R u26 Z1311 26),(R Z5333 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2224 43),Z6818,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7518,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4770 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),(R Z5505 u22 22),(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7037 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3308 124),Z7764,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1000,Z4947,Z1000,Z1000⟩,⟨Z1884,Z5843,Z1884,Z1884⟩,⟨(R u124 Z2668 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z191,Z4026,Z191,Z191⟩,⟨Z1156,(R Z5217 u22 22),Z1156,Z1156⟩,⟨Z2065,Z6678,Z2065,Z2065⟩,⟨Z2856,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z380,(R Z4562 u32 32),Z380,Z380⟩,⟨Z1360,(R Z5391 u102 102),Z1360,Z1360⟩,⟨Z2242,(R Z6873 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3091 124),(R Z7617 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4795,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1610 93),(R (R Z5561 u87 87) u102 102),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3380,Z7838,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1022,(R Z4973 u87 87),Z1022,Z1022⟩,⟨Z1956,(R (R Z6108 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4196 u22 22),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1201,Z5254,Z1201,Z1201⟩,⟨(R Z2097 u102 102),(R Z6747 u64 64),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2877,Z7442,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),Z4604,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,(R (R Z5444 u22 22) u32 32),Z1397,Z1397⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6924 u16 16) u80 80),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3143 109),Z7669,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z750,(R Z4825 u87 87),Z750,Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5676,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z7155,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1040,(R Z5016 u32 32),Z1040,Z1040⟩,⟨Z2022,(R (R Z6274 u16 16) u80 80),Z2022,Z2022⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7349 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z320,Z4296,Z320,Z320⟩,⟨Z1244,Z5299,Z1244,Z1244⟩,⟨Z2180,(R (R Z6777 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2916,Z7476,Z2916,Z2916⟩⟩,⟨⟨(R u43 Z531 43),Z4696,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1427 26),(R Z5474 u22 22),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2323 109),Z6978,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,Z7693,Z3242,Z3242⟩⟩,⟨⟨Z922,(R Z4868 u102 102),Z922,Z922⟩,⟨(R u107 Z1815 107),(R Z5760 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z988 u87 87),Z4925,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1869,Z5797,Z1869,Z1869⟩,⟨Z2651,Z7276,Z2651,Z2651⟩⟩,⟨⟨Z179,Z3883,Z179,Z179⟩,⟨Z1140,Z5201,Z1140,Z1140⟩,⟨Z2053,Z6456,Z2053,Z2053⟩,⟨(R Z2837 u87 87),(R (R Z7384 u16 16) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z360,(R Z4476 u32 32),Z360,Z360⟩,⟨(R u26 Z1315 26),(R Z5339 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2229 107),Z6824,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),Z7529,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4778,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1572,(R Z5527 u87 87),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3327,Z7821,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3688,Z35,Z35⟩,⟨Z1004,(R (R Z4956 u22 22) u32 32),Z1004,Z1004⟩,⟨Z1888,Z5865,Z1888,Z1888⟩,⟨Z2673,(R (R Z7305 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z195 1),Z4048,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z5225 u32 32) u87 87),Z1161,Z1161⟩,⟨Z2069,Z6694,Z2069,Z2069⟩,⟨(R Z2864 u64 64),Z7405,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z386,(R Z4568 u32 32),Z386,Z386⟩,⟨Z1382,Z5407,Z1382,Z1382⟩,⟨(R u43 Z2247 43),(R Z6882 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3095 124),(R Z7632 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4803 u22 22) u32 32),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1623 u87 87),(R Z5576 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2508 113),Z7078,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3394,(R Z7842 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,(R Z4992 u32 32),Z1027,Z1027⟩,⟨Z1964,(R Z6168 u64 64),Z1964,Z1964⟩,⟨Z2731,(R (R Z7333 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z275 78),Z4220,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1220,(R Z5270 u32 32),Z1220,Z1220⟩,⟨(R Z2101 u102 102),(R (R Z6764 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2882,Z7448,Z2882,Z2882⟩⟩,⟨⟨(R u26 Z475 26),(R Z4626 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1401,(R Z5448 u22 22),Z1401,Z1401⟩,⟨(R u45 Z2306 45),(R (R Z6929 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7674,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4842,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1754,(R Z5686 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z7160,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨(R (R Z1064 u22 22) u29 29),Z5028,(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z2028,(R (R Z6288 u16 16) u80 80),Z2028,Z2028⟩,⟨Z2795,(R (R Z7355 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z331,(R (R Z4332 u22 22) u32 32),Z331,Z331⟩,⟨(R Z1249 u87 87),Z5309,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2201,Z6783,Z2201,Z2201⟩,⟨(R u113 Z2937 113),Z7483,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4735,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1447,(R (R Z5481 u22 22) u102 102),Z1447,Z1447⟩,⟨(R u45 Z2330 45),(R Z7015 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3252,(R Z7722 u64 64),Z3252,Z3252⟩⟩,⟨⟨(R Z934 u90 90),(R Z4876 u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1828 107),(R (R Z5764 u32 32) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z4932,Z992,Z992⟩,⟨Z1875,(R Z5817 u102 102),Z1875,Z1875⟩,⟨(R u124 Z2659 124),(R Z7292 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z183,Z3976,Z183,Z183⟩,⟨(R Z1146 u94 94),Z5207,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2057,Z6482,Z2057,Z2057⟩,⟨Z2841,(R (R Z7388 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z369,Z4498,Z369,Z369⟩,⟨(R u30 (R u26 Z1319 26) 30),(R Z5373 u32 32),(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,⟨(R u107 Z2234 107),Z6835,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),Z7552,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z599,(R Z4785 u87 87),Z599,Z599⟩,⟨Z1592,(R (R (R Z5543 u32 32) u87 87) u102 102),Z1592,Z1592⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7057 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3351,Z7828,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,(R Z4960 u22 22),Z1008,Z1008⟩,⟨(R u45 Z1898 45),Z5982,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R (R Z7310 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4076,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1165,(R Z5230 u87 87),Z1165,Z1165⟩,⟨Z2083,Z6724,Z2083,Z2083⟩,⟨Z2868,Z7424,Z2868,Z2868⟩⟩,⟨⟨Z395,(R Z4574 u32 32),Z395,Z395⟩,⟨Z1388,(R (R Z5419 u22 22) u87 87),Z1388,Z1388⟩,⟨(R u107 Z2270 107),Z6887,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3099 124),Z7645,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94),(R Z4808 u22 22),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94)⟩,⟨Z1669,(R Z5663 u32 32),Z1669,Z1669⟩,⟨(R u113 Z2512 113),Z7107,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3433,(R Z7848 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,Z4996,Z1031,Z1031⟩,⟨Z1969,(R (R Z6236 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u62 Z2748 62),(R (R Z7338 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z285,Z4240,Z285,Z285⟩,⟨(R (R Z1225 u22 22) u32 32),(R Z5276 u32 32),(R (R Z1225 u22 22) u32 32),(R (R Z1225 u22 22) u32 32)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6768 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2886,(R Z7452 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z496 78),(R Z4636 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1409,(R (R Z5464 u22 22) u32 32),Z1409,Z1409⟩,⟨(R u45 Z2311 45),Z6939,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3211,Z7678,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4848,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1773,Z5698,Z1773,Z1773⟩,⟨(R u113 Z2549 113),Z7168,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩⟩,⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨(R u93 Z1076 93),(R Z5032 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2035,Z6302,Z2035,Z2035⟩,⟨Z2807,(R (R Z7359 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z344,(R Z4356 u22 22),Z344,Z344⟩,⟨Z1254,(R (R Z5319 u22 22) u102 102),Z1254,Z1254⟩,⟨Z2205,Z6790,Z2205,Z2205⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7499,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4741 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1457 124),(R (R Z5487 u22 22) u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7025,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3261,Z7744,Z3261,Z3261⟩⟩,⟨⟨Z957,(R Z4882 u102 102),Z957,Z957⟩,⟨Z1849,(R Z5770 u32 32),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z7201 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,(R Z4938 u87 87),Z996,Z996⟩,⟨Z1879,(R Z5824 u102 102),Z1879,Z1879⟩,⟨(R u124 Z2663 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z187,(R Z4012 u32 32),Z187,Z187⟩,⟨Z1152,(R Z5213 u22 22),Z1152,Z1152⟩,⟨Z2061,Z6542,Z2061,Z2061⟩,⟨Z2847,(R (R Z7392 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z376,(R Z4556 u32 32),Z376,Z376⟩,⟨(R u30 (R u26 Z1324 26) 30),(R Z5377 u32 32),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨(R u107 Z2238 107),(R Z6847 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3083 124),(R Z7563 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4791 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1602 93),(R (R Z5547 u32 32) u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2483 u80 80),(R (R Z7063 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3372,Z7834,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1017,(R Z4967 u87 87),Z1017,Z1017⟩,⟨(R u109 Z1936 109),(R Z6026 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2712 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4096,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1169,Z5249,Z1169,Z1169⟩,⟨Z2093,Z6733,Z2093,Z2093⟩,⟨Z2873,Z7432,Z2873,Z2873⟩⟩,⟨⟨(R Z403 u80 80),(R Z4588 u32 32),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1392,(R (R Z5424 u22 22) u87 87),Z1392,Z1392⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6918 u16 16) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3103 124),Z7650,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4818 u87 87) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5667 u32 32),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2516 113),Z7126,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1036,(R Z5012 u32 32),Z1036,Z1036⟩,⟨Z2017,(R (R Z6254 u16 16) u80 80),Z2017,Z2017⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z300,(R Z4260 u87 87),Z300,Z300⟩,⟨Z1240,(R Z5288 u102 102),Z1240,Z1240⟩,⟨Z2175,(R (R Z6773 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2890,Z7470,Z2890,Z2890⟩⟩,⟨⟨(R Z509 u90 90),Z4672,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1413,(R (R Z5468 u22 22) u32 32),Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R Z6945 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3236 u64 64),(R Z7684 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4862 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R Z5754 u32 32),Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3510⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z1124,Z5046,Z1124,Z1124⟩,⟨Z2044,(R Z6346 u64 64),Z2044,Z2044⟩,⟨Z2818,(R (R Z7374 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4384 u32 32) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1299 93),(R Z5326 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2214 43),Z6801,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,Z7507,Z2999,Z2999⟩⟩,⟨⟨Z567,Z4746,Z567,Z567⟩,⟨(R u93 Z1503 93),(R Z5495 u22 22),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7033 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3296 124),(R Z7753 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z962,Z4890,Z962,Z962⟩,⟨Z1858,(R Z5778 u32 32),Z1858,Z1858⟩,⟨(R u113 Z2613 113),Z7234,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z984 u87 87),Z4921,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1864,(R Z5790 u102 102),Z1864,Z1864⟩,⟨Z2628,(R Z7247 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z176,Z3880,Z176,Z176⟩,⟨Z1133,(R Z5194 u87 87),Z1133,Z1133⟩,⟨Z2050,Z6386,Z2050,Z2050⟩,⟨Z2834,(R (R Z7379 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z356,(R Z4408 u87 87),Z356,Z356⟩,⟨(R u30 (R u26 Z1312 26) 30),(R Z5334 u87 87),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨(R u43 Z2225 43),Z6819,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7523,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4772,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R Z5522 u32 32) u87 87),(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7039,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3309 124),(R Z7765 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4951,Z1001,Z1001⟩,⟨Z1885,Z5846,Z1885,Z1885⟩,⟨(R u124 Z2669 124),(R (R Z7302 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z192,Z4028,Z192,Z192⟩,⟨Z1158,(R Z5218 u22 22),Z1158,Z1158⟩,⟨Z2066,(R Z6686 u64 64),Z2066,Z2066⟩,⟨Z2859,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z382,(R Z4563 u32 32),Z382,Z382⟩,⟨Z1362,(R Z5392 u102 102),Z1362,Z1362⟩,⟨(R u43 Z2243 43),(R Z6877 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3092 124),(R Z7626 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4798,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1611 93),(R (R Z5565 u87 87) u102 102),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2505 49),Z7068,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3388,(R Z7839 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z4974 u87 87),Z1023,Z1023⟩,⟨Z1959,Z6122,Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4200 u87 87),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1207,Z5257,Z1207,Z1207⟩,⟨(R Z2098 u102 102),(R (R Z6748 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2878,(R Z7443 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),Z4608,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R Z5445 u22 22),Z1398,Z1398⟩,⟨(R u45 Z2299 45),(R (R Z6926 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),Z7671,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z767,(R Z4839 u32 32),Z767,Z767⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5681 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z7156,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1041,(R Z5017 u32 32),Z1041,Z1041⟩,⟨Z2023,(R (R Z6276 u16 16) u80 80),Z2023,Z2023⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7351 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z323,(R Z4322 u22 22),Z323,Z323⟩,⟨Z1245,Z5302,Z1245,Z1245⟩,⟨Z2196,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2196,Z2196⟩,⟨(R u113 Z2924 113),Z7477,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4708,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1444,(R Z5476 u22 22),Z1444,Z1444⟩,⟨(R u109 Z2325 109),Z6979,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,Z7694,Z3244,Z3244⟩⟩,⟨⟨(R Z930 u90 90),Z4870,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1818 107),(R (R Z5761 u32 32) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R Z4927 u32 32),Z989,Z989⟩,⟨Z1870,Z5798,Z1870,Z1870⟩,⟨(R Z2652 u60 60),(R Z7282 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z180,Z3884,Z180,Z180⟩,⟨(R Z1142 u94 94),Z5202,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2054,Z6474,Z2054,Z2054⟩,⟨(R Z2838 u87 87),(R (R Z7385 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z363,(R Z4484 u102 102),Z363,Z363⟩,⟨(R u26 Z1316 26),(R Z5353 u32 32),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2230 107),Z6827,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),(R Z7530 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4779,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1589,(R Z5528 u87 87),Z1589,Z1589⟩,⟨Z2435,(R (R Z7054 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3328,(R Z7822 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z4957 u22 22),Z1005,Z1005⟩,⟨Z1889,Z5960,Z1889,Z1889⟩,⟨(R u124 Z2674 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4062 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1162,(R Z5226 u87 87),Z1162,Z1162⟩,⟨Z2080,(R Z6708 u64 64),Z2080,Z2080⟩,⟨(R Z2865 u64 64),Z7406,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z389,(R Z4570 u32 32),Z389,Z389⟩,⟨Z1383,Z5408,Z1383,Z1383⟩,⟨(R u43 Z2249 43),(R Z6883 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3096 124),Z7633,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94),(R Z4804 u22 22),(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u77 77) 78) u80 80) u94 94)⟩,⟨Z1656,(R Z5577 u87 87),Z1656,Z1656⟩,⟨(R u113 Z2509 113),Z7079,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,Z7843,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z4993,Z1028,Z1028⟩,⟨Z1965,(R (R Z6170 u16 16) u80 80),Z1965,Z1965⟩,⟨Z2734,(R (R Z7335 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z276,(R Z4224 u102 102),Z276,Z276⟩,⟨(R (R Z1222 u22 22) u32 32),(R Z5271 u32 32),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6765 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2883,Z7449,Z2883,Z2883⟩⟩,⟨⟨(R u78 Z486 78),(R Z4628 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1404,(R Z5449 u22 22),Z1404,Z1404⟩,⟨(R u45 Z2307 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u62 Z3163 62),Z7675,(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨(R Z776 u77 77),Z4843,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1755,Z5693,Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z7162 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R Z1065 u22 22),(R Z5029 u102 102),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2029,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2029,Z2029⟩,⟨Z2796,(R (R Z7356 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z333,(R (R Z4340 u22 22) u102 102),Z333,Z333⟩,⟨(R Z1251 u87 87),(R (R Z5313 u22 22) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2202,Z6786,Z2202,Z2202⟩,⟨Z2942,Z7484,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),(R Z4736 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1448 124),(R (R Z5482 u22 22) u102 102),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2331 45),Z7018,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3255,Z7728,Z3255,Z3255⟩⟩,⟨⟨Z936,(R Z4877 u102 102),Z936,Z936⟩,⟨(R u107 Z1830 107),(R (R Z5767 u32 32) u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z7191,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,Z4933,Z993,Z993⟩,⟨Z1876,(R Z5818 u102 102),Z1876,Z1876⟩,⟨Z2660,(R (R Z7293 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z184,Z3984,Z184,Z184⟩,⟨(R Z1147 u94 94),(R (R Z5208 u22 22) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2058,Z6486,Z2058,Z2058⟩,⟨Z2843,(R (R Z7389 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z372,Z4500,Z372,Z372⟩,⟨(R u30 (R u26 Z1320 26) 30),(R (R Z5374 u32 32) u102 102),(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,⟨(R u107 Z2235 107),(R Z6838 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3079 124),Z7559,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z605,Z4787,Z605,Z605⟩,⟨(R (R Z1594 u29 29) u32 32),(R (R Z5544 u32 32) u87 87),(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7058 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3352,(R Z7829 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,(R Z4961 u22 22),Z1009,Z1009⟩,⟨(R u45 Z1899 45),Z5984,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4082 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1166,(R Z5231 u87 87),Z1166,Z1166⟩,⟨Z2084,Z6727,Z2084,Z2084⟩,⟨Z2869,Z7427,Z2869,Z2869⟩⟩,⟨⟨Z398,(R Z4575 u32 32),Z398,Z398⟩,⟨Z1389,(R (R (R Z5421 u22 22) u32 32) u87 87),Z1389,Z1389⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6898,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3100 124),Z7646,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z4812 u22 22),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5664 u32 32) u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2513 113),Z7114,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,Z7849,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1032,Z4997,Z1032,Z1032⟩,⟨Z1996,(R (R Z6246 u16 16) u80 80),Z1996,Z1996⟩,⟨(R Z2757 u22 22),(R (R Z7339 u16 16) u80 80),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 Z287 78),Z4250,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1227 u22 22) u32 32),Z5284,(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6769 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2887,Z7466,Z2887,Z2887⟩⟩,⟨⟨(R u78 Z498 78),(R Z4648 u102 102),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1410,(R (R (R Z5465 u22 22) u32 32) u102 102),Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6941,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),Z7679,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4859 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1778 u102 102),Z5701,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2550 113),(R Z7169 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3500⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨(R u93 Z1077 93),(R Z5035 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2038,Z6304,Z2038,Z2038⟩,⟨Z2813,(R (R Z7360 u16 16) u80 80),Z2813,Z2813⟩⟩,⟨⟨(R Z347 u87 87),(R Z4366 u22 22),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u26 Z1258 26),(R Z5321 u22 22),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2206,(R Z6792 u64 64),Z2206,Z2206⟩,⟨(R u124 Z2975 124),Z7502,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4742,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 Z1458 124),(R Z5489 u22 22),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7026 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3262,Z7745,Z3262,Z3262⟩⟩,⟨⟨Z958,Z4884,Z958,Z958⟩,⟨Z1850,(R Z5773 u32 32),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z7226 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R Z4942 u32 32),Z997,Z997⟩,⟨Z1880,(R Z5827 u102 102),Z1880,Z1880⟩,⟨(R u124 Z2665 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z188,Z4016,Z188,Z188⟩,⟨Z1153,(R (R Z5214 u22 22) u102 102),Z1153,Z1153⟩,⟨Z2062,(R Z6650 u64 64),Z2062,Z2062⟩,⟨Z2850,(R (R Z7393 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4558 u32 32) u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 (R u26 Z1325 26) 30),(R Z5378 u32 32),(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨(R u107 Z2239 107),Z6865,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3085 124),Z7564,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4792,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1604,(R (R Z5550 u32 32) u87 87),Z1604,Z1604⟩,⟨(R Z2484 u80 80),(R (R Z7064 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3373,Z7835,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,(R (R Z4969 u32 32) u87 87),Z1018,Z1018⟩,⟨(R Z1939 u102 102),(R Z6028 u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2713 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4104,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1171,(R Z5250 u102 102),Z1171,Z1171⟩,⟨Z2094,Z6736,Z2094,Z2094⟩,⟨Z2874,(R Z7433 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z404 u80 80),(R Z4592 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1393,(R (R Z5425 u22 22) u87 87),Z1393,Z1393⟩,⟨(R u107 Z2275 107),(R (R Z6920 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3104 124),(R Z7651 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4820 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5668 u32 32),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2517 113),(R Z7136 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,(R (R Z5013 u32 32) u102 102),Z1037,Z1037⟩,⟨Z2018,(R (R Z6256 u16 16) u80 80),Z2018,Z2018⟩,⟨(R Z2782 u126 126),(R (R Z7343 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z308,(R Z4274 u32 32),Z308,Z308⟩,⟨Z1241,(R Z5291 u102 102),Z1241,Z1241⟩,⟨Z2176,(R (R Z6774 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2891,Z7471,Z2891,Z2891⟩⟩,⟨⟨Z512,Z4680,Z512,Z512⟩,⟨(R u26 Z1415 26),(R (R Z5469 u22 22) u32 32),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2319 109),Z6951,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,(R Z7686 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z883,(R Z4863 u32 32),Z883,Z883⟩,⟨(R Z1782 u102 102),(R Z5755 u32 32),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2554 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3514⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,⟨Z1125,Z5047,Z1125,Z1125⟩,⟨Z2046,(R Z6348 u64 64),Z2046,Z2046⟩,⟨Z2819,(R (R Z7375 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R Z351 u87 87),(R Z4388 u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1304 u90 90),(R Z5328 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2221 43),Z6802,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),Z7510,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z568,Z4747,Z568,Z568⟩,⟨(R u93 Z1505 93),(R Z5498 u22 22),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7034,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3297 124),Z7755,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z970,Z4893,Z970,Z970⟩,⟨Z1859,(R Z5779 u32 32),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z7236,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z985 u87 87),(R Z4922 u22 22),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1866,(R Z5791 u102 102),Z1866,Z1866⟩,⟨Z2647,Z7255,Z2647,Z2647⟩⟩,⟨⟨Z177,Z3881,Z177,Z177⟩,⟨Z1134,Z5196,Z1134,Z1134⟩,⟨Z2051,Z6450,Z2051,Z2051⟩,⟨(R Z2835 u87 87),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z357,(R Z4420 u87 87),Z357,Z357⟩,⟨(R u30 (R u26 Z1313 26) 30),(R Z5335 u87 87),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨(R u107 Z2226 107),Z6822,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7526,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4774 u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R Z5524 u87 87) u102 102),(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7049,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3314 u126 126),Z7797,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,(R (R Z4952 u22 22) u87 87),Z1002,Z1002⟩,⟨Z1886,Z5853,Z1886,Z1886⟩,⟨(R u124 Z2671 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z193,Z4032,Z193,Z193⟩,⟨Z1159,(R Z5221 u22 22),Z1159,Z1159⟩,⟨Z2067,(R Z6688 u64 64),Z2067,Z2067⟩,⟨(R Z2861 u64 64),Z7399,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z383,(R Z4564 u32 32),Z383,Z383⟩,⟨Z1365,Z5398,Z1365,Z1365⟩,⟨(R u43 Z2244 43),Z6879,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3093 124),Z7630,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4799 u22 22) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1614 93),(R Z5567 u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2506 113),Z7074,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,Z7840,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,(R Z4975 u87 87),Z1024,Z1024⟩,⟨Z1961,Z6148,Z1961,Z1961⟩,⟨(R u113 Z2725 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4214 u32 32),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1208,(R Z5268 u32 32),Z1208,Z1208⟩,⟨(R Z2099 u102 102),Z6752,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2879,Z7445,Z2879,Z2879⟩⟩,⟨⟨(R Z455 u77 77),Z4620,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1399,(R (R Z5446 u22 22) u102 102),Z1399,Z1399⟩,⟨(R u45 Z2300 45),(R (R Z6927 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7672 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4840,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1731,(R Z5682 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z7157 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R Z5020 u32 32),Z1042,Z1042⟩,⟨Z2025,(R (R Z6278 u16 16) u80 80),Z2025,Z2025⟩,⟨Z2787,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z328,(R Z4324 u22 22),Z328,Z328⟩,⟨Z1246,Z5303,Z1246,Z1246⟩,⟨Z2197,Z6779,Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R Z7478 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4720,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1445,(R Z5477 u22 22),Z1445,Z1445⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6981 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3246,Z7695,Z3246,Z3246⟩⟩,⟨⟨Z932,Z4872,Z932,Z932⟩,⟨(R u107 Z1819 107),(R (R Z5762 u32 32) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,(R (R Z7184 u16 16) u80 80),Z2574,Z2574⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R Z4929 u102 102),Z990,Z990⟩,⟨Z1873,Z5807,Z1873,Z1873⟩,⟨(R Z2653 u60 60),Z7287,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨(R Z1143 u94 94),Z5203,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2055,Z6476,Z2055,Z2055⟩,⟨(R Z2839 u87 87),(R (R Z7386 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z365,Z4488,Z365,Z365⟩,⟨(R u26 Z1317 26),Z5358,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2232 107),(R Z6828 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3042 107),Z7543,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z593,Z4780,Z593,Z593⟩,⟨Z1590,(R Z5531 u87 87),Z1590,Z1590⟩,⟨(R Z2456 u64 64),(R (R Z7055 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3337,(R Z7826 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,(R (R Z4958 u22 22) u102 102),Z1006,Z1006⟩,⟨Z1890,Z5970,Z1890,Z1890⟩,⟨Z2677,(R (R Z7308 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z206 1),(R Z4064 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1163,(R (R Z5227 u87 87) u102 102),Z1163,Z1163⟩,⟨Z2081,(R (R Z6715 u16 16) u80 80),Z2081,Z2081⟩,⟨(R Z2866 u64 64),(R Z7410 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z391,(R Z4572 u32 32),Z391,Z391⟩,⟨Z1385,Z5411,Z1385,Z1385⟩,⟨(R u43 Z2251 43),(R (R Z6885 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3097 124),Z7641,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4805 u22 22) u102 102),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1658,(R Z5580 u87 87),Z1658,Z1658⟩,⟨(R u113 Z2510 113),(R Z7081 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,(R Z7845 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,(R Z4994 u102 102),Z1029,Z1029⟩,⟨Z1966,(R (R Z6172 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u62 Z2736 62),(R (R Z7336 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u78 Z281 78),Z4228,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1223 u22 22) u32 32),(R Z5272 u32 32),(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6766 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2884,Z7450,Z2884,Z2884⟩⟩,⟨⟨Z489,(R Z4631 u102 102),Z489,Z489⟩,⟨Z1407,(R Z5450 u22 22),Z1407,Z1407⟩,⟨(R u45 Z2309 45),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z7676,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4844,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,Z5694,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z7164,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3495⟩⟩,⟨⟨⟨Z146,Z3835,Z146,Z146⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5030 u102 102),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2032,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2032,Z2032⟩,⟨Z2797,(R (R Z7357 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z335,(R Z4350 u22 22),Z335,Z335⟩,⟨(R Z1252 u87 87),(R Z5315 u22 22),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2203,Z6788,Z2203,Z2203⟩,⟨Z2946,(R Z7485 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),(R Z4737 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 Z1449 124),(R (R Z5483 u22 22) u102 102),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7020,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3258,(R Z7732 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z941,(R Z4878 u102 102),Z941,Z941⟩,⟨Z1833,(R Z5768 u32 32),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z7192,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,Z4936,Z994,Z994⟩,⟨Z1877,(R Z5819 u102 102),Z1877,Z1877⟩,⟨Z2661,(R (R Z7294 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z185,(R Z3996 u87 87),Z185,Z185⟩,⟨Z1149,(R Z5210 u22 22),Z1149,Z1149⟩,⟨Z2059,(R Z6492 u64 64),Z2059,Z2059⟩,⟨Z2844,(R (R Z7390 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z374 u16 16),Z4512,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u26 Z1321 26),(R Z5375 u32 32),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2236 107),Z6843,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3080 124),(R Z7560 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z606,(R Z4789 u32 32),Z606,Z606⟩,⟨(R u93 Z1599 93),(R (R Z5545 u32 32) u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7061 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3353,(R Z7831 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1010,(R Z4962 u22 22),Z1010,Z1010⟩,⟨(R u109 Z1930 109),Z6010,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4084 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z5234 u87 87),Z1167,Z1167⟩,⟨Z2085,(R Z6730 u64 64),Z2085,Z2085⟩,⟨Z2870,Z7428,Z2870,Z2870⟩⟩,⟨⟨(R Z400 u80 80),(R Z4576 u32 32),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1390,(R (R Z5422 u22 22) u87 87),Z1390,Z1390⟩,⟨(R u107 Z2272 107),(R Z6900 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3101 124),Z7647,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z724,(R Z4814 u87 87),Z724,Z724⟩,⟨(R Z1673 u94 94),(R Z5665 u32 32),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2514 113),Z7116,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3436,(R Z7850 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1034,Z4998,Z1034,Z1034⟩,⟨Z2006,(R (R Z6248 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2764,(R (R Z7340 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z290 78),Z4252,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1238,(R Z5286 u102 102),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6771 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2888,(R Z7467 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z500,Z4652,Z500,Z500⟩,⟨Z1411,(R (R Z5466 u22 22) u32 32),Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6942,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R Z7681 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4860 u32 32) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1779 u102 102),Z5704,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2551 113),(R Z7171 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3501⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨(R Z1091 u87 87),Z5041,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2041,Z6330,Z2041,Z2041⟩,⟨Z2815,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z348,(R Z4376 u87 87),Z348,Z348⟩,⟨(R u93 Z1292 93),(R Z5322 u22 22),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2212 43),Z6794,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2986 124),Z7504,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z559,(R Z4743 u102 102),Z559,Z559⟩,⟨(R u124 Z1459 124),(R Z5493 u22 22),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2356 109),(R Z7030 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,Z7746,Z3263,Z3263⟩⟩,⟨⟨Z959,Z4885,Z959,Z959⟩,⟨Z1853,(R Z5774 u32 32),Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z7227,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R Z4944 u102 102),Z998,Z998⟩,⟨Z1881,(R Z5828 u102 102),Z1881,Z1881⟩,⟨Z2666,(R (R Z7299 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z189,(R Z4020 u102 102),Z189,Z189⟩,⟨Z1154,(R Z5215 u22 22),Z1154,Z1154⟩,⟨Z2063,(R Z6672 u64 64),Z2063,Z2063⟩,⟨Z2852,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4560 u32 32) u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z5381 u32 32),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨(R u107 Z2240 107),(R Z6868 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3089 124),(R Z7565 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4793,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1605,(R Z5558 u87 87),Z1605,Z1605⟩,⟨(R Z2486 u80 80),(R (R Z7065 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3375,(R Z7836 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,(R (R Z4971 u87 87) u102 102),Z1019,Z1019⟩,⟨Z1949,(R Z6098 u64 64),Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4120,Z247,Z247⟩,⟨Z1172,Z5252,Z1172,Z1172⟩,⟨Z2095,Z6745,Z2095,Z2095⟩,⟨Z2875,Z7434,Z2875,Z2875⟩⟩,⟨⟨(R Z405 u80 80),Z4596,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1394,(R (R Z5426 u22 22) u87 87),Z1394,Z1394⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6921 u16 16) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3105,Z7667,Z3105,Z3105⟩⟩,⟨⟨(R Z748 u16 16),(R Z4821 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5671 u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z7149,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,(R Z5014 u32 32),Z1038,Z1038⟩,⟨Z2020,(R (R Z6270 u16 16) u80 80),Z2020,Z2020⟩,⟨(R Z2783 u102 102),(R (R Z7347 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z309,(R Z4276 u32 32),Z309,Z309⟩,⟨Z1242,Z5297,Z1242,Z1242⟩,⟨Z2177,(R (R Z6775 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2892,Z7474,Z2892,Z2892⟩⟩,⟨⟨(R u43 Z519 43),Z4690,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1416 26),(R (R Z5472 u22 22) u32 32),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2320 109),Z6955,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3238,(R Z7687 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R Z906 u22 22),(R Z4864 u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1784,(R Z5756 u32 32),Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R (R Z7178 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3517⟩⟩,⟨⟨⟨Z173,Z3876,Z173,Z173⟩,⟨Z1127,Z5050,Z1127,Z1127⟩,⟨Z2047,Z6356,Z2047,Z2047⟩,⟨Z2821,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4392 u87 87) u102 102),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 (R u26 Z1308 26) 30),(R (R Z5330 u32 32) u87 87),(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,⟨(R u43 Z2222 43),(R Z6805 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),(R Z7511 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z573,Z4750,Z573,Z573⟩,⟨(R u93 Z1507 93),(R Z5499 u22 22),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7035 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3300,(R Z7758 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z971,Z4894,Z971,Z971⟩,⟨Z1861,(R Z5782 u32 32),Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R Z7237 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z986,(R Z4923 u87 87),Z986,Z986⟩,⟨Z1867,(R Z5792 u102 102),Z1867,Z1867⟩,⟨(R Z2650 u60 60),(R Z7271 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z178,Z3882,Z178,Z178⟩,⟨Z1137,(R Z5198 u32 32),Z1137,Z1137⟩,⟨Z2052,Z6454,Z2052,Z2052⟩,⟨(R Z2836 u87 87),(R (R Z7383 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z359,(R Z4474 u32 32),Z359,Z359⟩,⟨(R u30 (R u26 Z1314 26) 30),(R Z5336 u87 87),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨(R u107 Z2228 107),Z6823,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7527,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z589,(R Z4776 u102 102),Z589,Z589⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),(R Z5526 u87 87),(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7051,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3322,(R Z7816 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R Z4954 u22 22),Z1003,Z1003⟩,⟨Z1887,Z5856,Z1887,Z1887⟩,⟨(R u124 Z2672 124),(R (R Z7304 u16 16) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z194,Z4046,Z194,Z194⟩,⟨Z1160,(R Z5223 u87 87),Z1160,Z1160⟩,⟨Z2068,Z6690,Z2068,Z2068⟩,⟨(R Z2862 u64 64),Z7401,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z385,(R Z4566 u32 32),Z385,Z385⟩,⟨Z1381,Z5403,Z1381,Z1381⟩,⟨(R u43 Z2246 43),(R Z6880 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3094 124),(R Z7631 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4801 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1617,(R Z5572 u87 87),Z1617,Z1617⟩,⟨(R u113 Z2507 113),Z7075,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,(R Z7841 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1026,(R Z4978 u87 87),Z1026,Z1026⟩,⟨Z1962,(R Z6166 u64 64),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R Z4216 u32 32),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1211,(R (R Z5269 u32 32) u102 102),Z1211,Z1211⟩,⟨Z2100,(R Z6763 u64 64),Z2100,Z2100⟩,⟨Z2880,Z7447,Z2880,Z2880⟩⟩,⟨⟨Z459,(R Z4624 u102 102),Z459,Z459⟩,⟨Z1400,(R Z5447 u22 22),Z1400,Z1400⟩,⟨(R u45 Z2301 45),(R (R Z6928 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7673,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4841 u102 102),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1742,(R Z5683 u102 102),Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z7159,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1063 u22 22) u29 29),Z5024,(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z2026,(R (R Z6282 u16 16) u80 80),Z2026,Z2026⟩,⟨Z2792,(R (R Z7354 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z330,(R (R Z4330 u22 22) u32 32),Z330,Z330⟩,⟨Z1247,Z5306,Z1247,Z1247⟩,⟨Z2200,Z6781,Z2200,Z2200⟩,⟨(R u113 Z2934 113),(R Z7482 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4734,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 Z1446 124),(R Z5480 u22 22),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2329,(R Z6991 u64 64),Z2329,Z2329⟩,⟨Z3250,(R Z7696 u64 64),Z3250,Z3250⟩⟩,⟨⟨(R Z933 u90 90),Z4875,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1827 107),(R (R Z5763 u32 32) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R (R Z7186 u16 16) u80 80),Z2575,Z2575⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,Z4931,Z991,Z991⟩,⟨Z1874,Z5810,Z1874,Z1874⟩,⟨(R Z2654 u60 60),(R Z7289 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨(R Z1145 u94 94),Z5204,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2056,Z6478,Z2056,Z2056⟩,⟨Z2840,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z366,Z4496,Z366,Z366⟩,⟨(R u30 (R u26 Z1318 26) 30),Z5362,(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,⟨(R u107 Z2233 107),Z6829,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3044 107),Z7548,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z594,Z4783,Z594,Z594⟩,⟨Z1591,(R (R Z5542 u32 32) u87 87),Z1591,Z1591⟩,⟨(R Z2457 u16 16),(R (R Z7056 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3339,Z7827,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1007,(R Z4959 u22 22),Z1007,Z1007⟩,⟨(R u45 Z1892 45),Z5972,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R (R Z7309 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),(R Z4068 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,(R Z5229 u87 87),Z1164,Z1164⟩,⟨Z2082,Z6716,Z2082,Z2082⟩,⟨Z2867,Z7423,Z2867,Z2867⟩⟩,⟨⟨Z392,(R Z4573 u32 32),Z392,Z392⟩,⟨Z1387,Z5414,Z1387,Z1387⟩,⟨(R u107 Z2269 107),Z6886,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3098 124),(R Z7642 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),(R Z4807 u22 22),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94)⟩,⟨Z1660,(R Z5583 u87 87),Z1660,Z1660⟩,⟨(R u113 Z2511 113),Z7084,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3432,(R Z7847 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨Z1030,Z4995,Z1030,Z1030⟩,⟨Z1967,(R (R Z6234 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u62 Z2745 62),(R (R Z7337 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u78 Z284 78),Z4236,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1224 u22 22),(R Z5273 u32 32),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6767 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,Z7451,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z492 78),(R Z4632 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1408,(R Z5453 u22 22),Z1408,Z1408⟩,⟨(R u45 Z2310 45),Z6932,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7677 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4845,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,Z5697,Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R Z7166 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,⟨(R Z1068 u29 29),(R Z5031 u102 102),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2034,Z6296,Z2034,Z2034⟩,⟨Z2802,(R (R Z7358 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z341,(R Z4352 u22 22),Z341,Z341⟩,⟨Z1253,(R (R Z5317 u22 22) u32 32),Z1253,Z1253⟩,⟨Z2204,Z6789,Z2204,Z2204⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7488 u64 64),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4739,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1456,(R (R Z5484 u22 22) u102 102),Z1456,Z1456⟩,⟨(R u45 Z2334 45),(R Z7021 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3260,Z7743,Z3260,Z3260⟩⟩,⟨⟨Z954,(R Z4879 u102 102),Z954,Z954⟩,⟨Z1837,(R Z5769 u32 32),Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z7200,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R Z4937 u22 22),Z995,Z995⟩,⟨Z1878,(R Z5823 u102 102),Z1878,Z1878⟩,⟨(R u124 Z2662 124),(R (R Z7295 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z186,(R Z4010 u32 32),Z186,Z186⟩,⟨Z1151,(R (R Z5212 u22 22) u32 32),Z1151,Z1151⟩,⟨Z2060,Z6540,Z2060,Z2060⟩,⟨Z2846,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z375 u16 16),(R Z4554 u32 32),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1322 26),(R Z5376 u32 32),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2237 107),Z6844,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3082 124),Z7562,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z607,Z4790,Z607,Z607⟩,⟨(R u93 Z1601 93),(R (R Z5546 u32 32) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2478,(R (R Z7062 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3357,Z7833,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,(R Z4965 u22 22),Z1016,Z1016⟩,⟨(R u109 Z1931 109),Z6012,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4088,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,(R Z5248 u32 32),Z1168,Z1168⟩,⟨Z2092,(R (R Z6732 u16 16) u80 80),Z2092,Z2092⟩,⟨Z2872,Z7429,Z2872,Z2872⟩⟩,⟨⟨(R Z401 u80 80),(R Z4586 u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1391,(R (R (R Z5423 u22 22) u87 87) u102 102),Z1391,Z1391⟩,⟨(R u107 Z2273 107),(R (R Z6917 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3102 124),Z7648,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z736,(R (R Z4816 u32 32) u87 87),Z736,Z736⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5666 u32 32),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2515 113),(R Z7117 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3437,(R Z7851 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,Z5001,Z1035,Z1035⟩,⟨Z2009,(R (R Z6250 u16 16) u80 80),Z2009,Z2009⟩,⟨Z2773,(R (R Z7341 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z296 u102 102),(R Z4254 u22 22),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1239,(R Z5287 u102 102),Z1239,Z1239⟩,⟨Z2155,(R (R Z6772 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2889,Z7468,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z503 78),Z4656,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1412,(R (R Z5467 u22 22) u32 32),Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6943,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),Z7682,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4861 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1780 u102 102),(R (R Z5753 u32 32) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2552 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨Z1122,Z5043,Z1122,Z1122⟩,⟨Z2043,Z6332,Z2043,Z2043⟩,⟨Z2816,(R (R Z7371 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4382 u32 32) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1293 93),(R Z5323 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2213 43),Z6796,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7506,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z565,Z4745,Z565,Z565⟩,⟨(R Z1460 u90 90),(R Z5494 u22 22),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7031,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3295 124),(R Z7747 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z960,Z4889,Z960,Z960⟩,⟨Z1856,(R Z5775 u32 32),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z7228,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,Z4946,Z999,Z999⟩,⟨Z1882,(R Z5831 u102 102),Z1882,Z1882⟩,⟨Z2667,(R (R Z7300 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z190,Z4024,Z190,Z190⟩,⟨Z1155,(R Z5216 u22 22),Z1155,Z1155⟩,⟨Z2064,Z6674,Z2064,Z2064⟩,⟨Z2853,(R (R Z7395 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z379 u16 16),(R Z4561 u32 32),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1327 26),(R Z5390 u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2241 107),Z6869,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3090 124),(R Z7577 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z615,Z4794,Z615,Z615⟩,⟨Z1608,(R (R Z5560 u87 87) u102 102),Z1608,Z1608⟩,⟨(R u49 Z2490 49),(R (R Z7066 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3378,Z7837,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1021,(R Z4972 u87 87),Z1021,Z1021⟩,⟨Z1955,(R Z6100 u64 64),Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4194 u22 22),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1173,Z5253,Z1173,Z1173⟩,⟨(R Z2096 u102 102),Z6746,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2876,Z7441,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z434 65),Z4600,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R (R Z5427 u22 22) u87 87),Z1395,Z1395⟩,⟨(R u107 Z2277 107),(R (R Z6922 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7668,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4822 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5675,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),Z7154,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1039,(R Z5015 u32 32),Z1039,Z1039⟩,⟨Z2021,(R (R Z6272 u16 16) u80 80),Z2021,Z2021⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7348 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z310,Z4288,Z310,Z310⟩,⟨Z1243,Z5298,Z1243,Z1243⟩,⟨Z2178,(R (R Z6776 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2893,Z7475,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z522 43),Z4692,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1421,(R (R Z5473 u22 22) u102 102),Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R Z6958 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3239,Z7689,Z3239,Z3239⟩⟩,⟨⟨Z921,(R Z4867 u32 32),Z921,Z921⟩,⟨(R u43 Z1789 43),(R Z5757 u32 32),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R (R Z7181 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3519⟩⟩,⟨⟨⟨Z174,Z3878,Z174,Z174⟩,⟨Z1128,Z5053,Z1128,Z1128⟩,⟨Z2048,Z6374,Z2048,Z2048⟩,⟨Z2827,(R (R Z7377 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z353,(R Z4396 u87 87),Z353,Z353⟩,⟨(R u26 Z1309 26),(R (R Z5332 u87 87) u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2223 43),(R Z6817 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),Z7512,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z579,(R Z4769 u22 22),Z579,Z579⟩,⟨(R u93 Z1510 93),(R Z5502 u22 22),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7036 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3307 124),(R Z7762 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z982,Z4897,Z982,Z982⟩,⟨Z1862,(R Z5785 u32 32),Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z7238,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33956 ok33956)
