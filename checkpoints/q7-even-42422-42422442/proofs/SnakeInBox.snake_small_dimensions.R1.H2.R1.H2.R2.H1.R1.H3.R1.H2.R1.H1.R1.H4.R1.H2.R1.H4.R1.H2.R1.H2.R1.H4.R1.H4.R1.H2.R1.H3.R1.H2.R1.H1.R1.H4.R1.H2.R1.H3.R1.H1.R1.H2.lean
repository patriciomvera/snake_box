import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s35588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 9003083054849314373668) (lf 57349)) (node (lf 3020234789) (lf 7822320286348798918672) (lf 3020234789) (lf 3020234789)) (node (lf 97926681079912863791333380) (lf 927833888658145320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 8560036922513145774088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92919001325703) (lf 13086703644) (lf 8781505966376422457404) (lf 92919001325703)) (node (lf 59926672416811) (lf 900803493190123544) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556239) (lf 9371810780636921724982) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315699) (lf 6567806579146423091212) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600770206283894702214) (lf 954863187500105782) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133053122240674) (lf 1116992771199516700) (lf 133053122240674) (lf 133053122240674)) (node (lf 2023647) (lf 1117002666804510792) (lf 2023647) (lf 2023647)) (node (lf 1148555360443678942) (lf 6272631656766815633428) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12282159239) (lf 7822104113566684741648) (lf 12282159239) (lf 12282159239)) (node (lf 67624193466427) (lf 86866519343134) (lf 67624193466427) (lf 67624193466427)) (node (lf 106994141370981130044981282) (lf 1062965521542905892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 114359947362352) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3539327) (lf 1044928579018031146) (lf 1597587)) (node (lf 12282290311) (lf 756688302966538264) (lf 12282290311) (lf 12282290311)) (node (lf 8486430125394151096454) (lf 9371765739143089799212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 8707709954294892953608) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 878296495940796446) (lf 1138699) (lf 1138699)) (node (lf 59927477723149) (lf 954846689524023320) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523156041) (lf 1144014369366736950) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130803) (lf 7010564465713276665868) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520417992845) (lf 136352529055802) (lf 88520417992845) (lf 88520417992845)) (node (lf 958525) (lf 927851479636181020) (lf 958525) (lf 958525)) (node (lf 8120901657) (lf 1144050653250650208) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 8707628896098669903892) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 6198817656675055681552) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 1144001175227039774) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 116011227922480) (lf 7315726437) (lf 7315726437)) (node (lf 3375433) (lf 747687701318516772) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10000375941) (lf 107212048007184) (lf 9003074050948594499626) (lf 10000375941)) (node (lf 57727649128485) (lf 7822131139562495524888) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 900814488574951468) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 666609713886167052) (lf 15906676909) (lf 15906676909))) (node (node (lf 42333143965709) (lf 774711505823563816) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 86866519113756) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1745107) (lf 954876376337989690) (lf 1745107) (lf 1745107)) (node (lf 136905775554793) (lf 9003074034455920082956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 954873085252239432) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 136347495694364) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056413) (lf 122604942131212) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 7231970434992514236436) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 9371702673355143708688) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 7822194198753371848744) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 720652915320127496) (lf 16443547845) (lf 16443547845)) (node (lf 3539285) (lf 801730896981262372) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208417415) (lf 900827138058944536) (lf 1099005860212703280) (lf 11208417415)) (node (lf 127554691580040) (lf 774702703892070424) (lf 127554691580040) (lf 127554691580040)) (node (lf 1053955576127045770) (lf 1116987273641721900) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114718439) (lf 1044923083876270092) (lf 17114718439) (lf 17114718439))) (node (node (lf 94567664820356) (lf 900827139401121836) (lf 94567664820356) (lf 94567664820356)) (node (lf 130853293572238) (lf 94561892663324) (lf 130853293572238) (lf 130853293572238)) (node (lf 729171) (lf 1144019866924712000) (lf 729171) (lf 729171)) (node (lf 16846332093) (lf 7231970431693979353102) (lf 16846332093) (lf 16846332093))) (node (node (lf 116558232961156) (lf 1117009266760155220) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120705079) (lf 7379472335485979164702) (lf 8120705079) (lf 8120705079)) (node (lf 6241820749) (lf 122606553661476) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 1098968479770247204) (lf 3326245) (lf 3326245))) (node (node (lf 106113677910161) (lf 9371765723749927010320) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362575921) (lf 7379562412976084877352) (lf 4362575921) (lf 4362575921)) (node (lf 16577781927) (lf 87970057420808) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 9002812838871671652388) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 936839987327270950) (lf 1106053)) (node (lf 774711505958748292) (lf 954842291477512208) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1026937276696404162) (lf 9371900844932887904296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835670185) (lf 7674611221371986198536) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 92919001325701) (lf 13086851100) (lf 8707746011679214305340) (lf 92919001325701)) (node (lf 33538124898317) (lf 1116976278525132824) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 954863182198439990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131093) (lf 8560054939110678544396) (lf 8121131093) (lf 8121131093))) (node (node (lf 44531361898509) (lf 1116992774085738550) (lf 44531361898509) (lf 44531361898509)) (node (lf 499763) (lf 116553870163996) (lf 499763) (lf 499763)) (node (lf 2023575) (lf 1117009263874179148) (lf 2023575) (lf 2023575)) (node (lf 8523817057) (lf 7010501419716539875348) (lf 8523817057) (lf 8523817057))) (node (node (lf 10330573011789929414664) (lf 711647907975233552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 1144001175226892318) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876163) (lf 1098994318561935396) (lf 1876163) (lf 1876163)) (node (lf 3440955) (lf 846774597218435122) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 105564055560256) (lf 7231925411090868355114) (lf 1409359877)) (node (lf 26940786663461) (lf 864774695634042904) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 927836086473277484) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 107212987383838) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 7822347312344609701912) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523123217) (lf 927847081589604410) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783987) (lf 7231970430594467725324) (lf 17114783987) (lf 17114783987))) (node (node (lf 114909770817679) (lf 107215269232704) (lf 114909770817679) (lf 114909770817679)) (node (lf 4093943829) (lf 113254932774940) (lf 4093943829) (lf 4093943829)) (node (lf 16711885001) (lf 122604673695752) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 855765297221992468) (lf 3326217) (lf 3326217))) (node (node (lf 2080595979) (lf 7822131135164449013776) (lf 2080595979) (lf 2080595979)) (node (lf 12953559213) (lf 954849988864278558) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 134155384815664) (lf 7852630117) (lf 7852630117)) (node (lf 3342667) (lf 8560036937906308562980) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 89619862126608) (lf 1071954575231434800) (lf 13221666949)) (node (lf 3288670217) (lf 6346436649659320827928) (lf 3288670217) (lf 3288670217)) (node (lf 8560262142083443769540) (lf 9150485875051465343020) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1648386740300103758) (lf 7231790286609372577804) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 80999653353768227677749252) (lf 92369916264488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819194023) (lf 1144001175226662940) (lf 12819194023) (lf 12819194023)) (node (lf 1744981) (lf 136347495694394) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933528) (lf 936836692953399310) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220629) (lf 113262784528460) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 6715371534432717832222) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 1004407179904008204) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 9002866873271107174420) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777367054) (lf 7379472327789397770256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 819747495050919976) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 6936606350433440595976) (lf 1892455) (lf 1892455)) (node (lf 3473751) (lf 936838887815643172) (lf 3473751) (lf 3473751)))) (node (node (node (lf 22541666230281) (lf 107212585041944) (lf 8707709977384637136946) (lf 22541666230281)) (node (lf 10994736881380184383522) (lf 9150359763266782461976) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535388872717) (lf 900819985864540214) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927441) (lf 6272631652368769122316) (lf 16040927441) (lf 16040927441))) (node (node (lf 87420906365067) (lf 94568939520044) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055115281) (lf 927836086473162780) (lf 26941055115281) (lf 26941055115281)) (node (lf 581655) (lf 9371873836529263165504) (lf 581655) (lf 581655)) (node (lf 16443482301) (lf 8781496933888400261134) (lf 16443482301) (lf 16443482301))) (node (node (lf 3691192343) (lf 136352529055840) (lf 3691192343) (lf 3691192343)) (node (lf 532521) (lf 774706003769131038) (lf 532521) (lf 532521)) (node (lf 794719) (lf 1004393987374891044) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 93469226172458) (lf 3326247) (lf 3326247))) (node (node (lf 105563922088080) (lf 954842291477364752) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115624304800) (lf 864783493874843688) (lf 106115624304800) (lf 106115624304800)) (node (lf 13282196222757368004648) (lf 6272631650169745866760) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195235) (lf 8560136017098110894116) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7674692302657953431590) (lf 1597573)) (node (lf 1026915284114751620) (lf 7822347307946563190800) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 819749694074175532) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 6936777487219280986120) (lf 7449960523) (lf 7449960523))) (node (node (lf 110512261177481) (lf 116561319460892) (lf 8781713131959281877052) (lf 110512261177481)) (node (lf 26941055082509) (lf 7822284261949826400280) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 7822347328837284118582) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712114405) (lf 846753699786522636) (lf 16712114405) (lf 16712114405))) (node (node (lf 26939175837705) (lf 105564055535674) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058533) (lf 900825483422728220) (lf 4094058533) (lf 4094058533)) (node (lf 5973385289) (lf 1144050653250650188) (lf 5973385289) (lf 5973385289)) (node (lf 211114689232960) (lf 8707601874500905631764) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 119307817394325) (lf 79168729743376) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550600218) (lf 9371810767442782191646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 950357389318963242) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 1098976176351641650) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 878288798419763216) (lf 7010609518202224869418) (lf 4630618117)) (node (lf 3288670247) (lf 954846689523630104) (lf 3288670247) (lf 3288670247)) (node (lf 99135754527523827993837576) (lf 1144008871808286764) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1639370194860736556) (lf 720654015100207116) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 10403045515) (lf 107212987531294) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059277) (lf 9371900836136794882072) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395921) (lf 1144019866924613690) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 8781496932788888633356) (lf 16577781943) (lf 16577781943))) (node (node (lf 114909770817673) (lf 105564055797824) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716799950563344404) (lf 139646433067036) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 761931) (lf 950340894631034892) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 1071938082557001748) (lf 3162383) (lf 3162383))) (node (node (lf 86871821664394) (lf 756683906128085008) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244511) (lf 1144001175227203614) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 1062972119552196658) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 6936741473815424745508) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 107212584484888) (lf 936852081955274800) (lf 2617319431)) (node (lf 92919941079177) (lf 7822176175558769311768) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 94564443062316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1958123) (lf 738678309214519308) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017453136398098436) (lf 1144006675268616232) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040583339) (lf 864783491727163420) (lf 16040583339) (lf 16040583339)) (node (lf 102762974726248130400632852) (lf 7600959383852160712768) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523833403) (lf 6936714440123032567822) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946329093) (lf 136352529055820) (lf 1946329093) (lf 1946329093)) (node (lf 1107986125593821334) (lf 756691603917439006) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 116009215361044) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 9003083046053221351444) (lf 3440927) (lf 3440927))) (node (node (lf 105014032031887) (lf 9150359758868735950864) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325175) (lf 9150404808059149271080) (lf 17114325175) (lf 17114325175)) (node (lf 7449927751) (lf 6936615357632695353352) (lf 7449927751) (lf 7449927751)) (node (lf 3440987) (lf 1098968476816900132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79790579942186610048679940) (lf 1144021517937393688) (lf 9002866889763781591090) (lf 79790579942186610048679940)) (node (lf 11611234443) (lf 7379517368183718068248) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 100062001053750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15973843152) (lf 7010501415318493364236) (lf 15973843152) (lf 15973843152))) (node (node (lf 9731956871) (lf 1144008874291871788) (lf 9731956871) (lf 9731956871)) (node (lf 1369121227708629008) (lf 1144008871808172060) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1827033) (lf 1116998268757999680) (lf 1827033) (lf 1827033)) (node (lf 137455329837244) (lf 765699907515662356) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10268893331) (lf 1144050657881211000) (lf 10268893331) (lf 10268893331)) (node (lf 991273) (lf 7084369466302363254814) (lf 991273) (lf 991273)) (node (lf 1827023) (lf 122606552743972) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 882798996190953514) (lf 3309867) (lf 3309867))) (node (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7600959370658021179432) (lf 565315) (lf 565315)) (node (lf 13282196222757233557544) (lf 7010501413119470108680) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3309929) (lf 7231979450987862016036) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 801734195516145706) (lf 1204363)) (node (lf 12282306727) (lf 1116971880478933008) (lf 12282306727) (lf 12282306727)) (node (lf 15503794375) (lf 7600878308063751618604) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 7010609499510527197192) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454313395251101828) (lf 136352529055772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 7822320290746845429784) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 954863183003811894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117027414004498644) (lf 1044912086343614476) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035389073414974177288) (lf 113262784528442) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852154917) (lf 105559559241756) (lf 7852154917) (lf 7852154917)) (node (lf 8120967257) (lf 9372062995410194464846) (lf 8120967257) (lf 8120967257)) (node (lf 3219847) (lf 6936723450620822208532) (lf 3219847) (lf 3219847))) (node (node (lf 972865490711134356) (lf 954842291477118992) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362575931) (lf 9371846796239801221150) (lf 4362575931) (lf 4362575931)) (node (lf 1990851) (lf 116010422517808) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 1062952876890751036) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 107212047859728) (lf 8707709972986590625834) (lf 9463472261)) (node (lf 7046766631) (lf 6198817661073102192664) (lf 7046766631) (lf 7046766631)) (node (lf 114912455614601) (lf 7822284272944942678060) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726061) (lf 7674485122781442850828) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624500363) (lf 107212987695134) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884133) (lf 756691601501437980) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448465) (lf 116553870311482) (lf 14027448465) (lf 14027448465)) (node (lf 991349) (lf 7674728317161321299980) (lf 991349) (lf 991349))) (node (node (lf 936836693155233928) (lf 1144019869408149568) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4228309031) (lf 1144027563506122780) (lf 4228309031) (lf 4228309031)) (node (lf 1007643) (lf 950349690724188172) (lf 1007643) (lf 1007643)) (node (lf 3375385) (lf 8707664924895688933396) (lf 3375385) (lf 3375385))) (node (node (lf 10478164998020038606868) (lf 7600815242275805528080) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 69823350956063) (lf 7084324435803647606824) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241445) (lf 1062972120223285308) (lf 15638241445) (lf 15638241445)) (node (lf 3375445) (lf 8560054952304818077732) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134560903) (lf 878301993096364056) (lf 1098981670956531760) (lf 10134560903)) (node (lf 92919873962120) (lf 6715389545532692463640) (lf 92919873962120) (lf 92919873962120)) (node (lf 99740291179273090748661770) (lf 9371873825534146887724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718415) (lf 846764700271607820) (lf 17114718415) (lf 17114718415))) (node (node (lf 79174300680324) (lf 94568939208748) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040386703) (lf 92365419511836) (lf 16040386703) (lf 16040386703)) (node (lf 8117540287063797563540) (lf 9371846814931498893376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056427) (lf 846754799298150414) (lf 2056427) (lf 2056427))) (node (node (lf 83572884127876) (lf 1117005970372755534) (lf 83572884127876) (lf 83572884127876)) (node (lf 450585) (lf 9371702681051725103134) (lf 450585) (lf 450585)) (node (lf 1810525) (lf 1004392886789505044) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 846766900637040676) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843072142) (lf 819734302119346192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 954855485616898088) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 666607514862911496) (lf 15638257863) (lf 15638257863)) (node (lf 3375457) (lf 7674647265562168016932) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605869320014209030) (lf 107213926793244) (lf 9003074055346641010738) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 819738701508034584) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 864791189114060854) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 8781388846397831544844) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 878307492667850806) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 100060658843676) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 1144024264971223112) (lf 1728711) (lf 1728711)) (node (lf 8523800687) (lf 855771900063236116) (lf 8523800687) (lf 8523800687))) (node (node (lf 10671546515) (lf 6346364587667236257808) (lf 10671546515) (lf 10671546515)) (node (lf 8120705049) (lf 819742000042917918) (lf 8120705049) (lf 8120705049)) (node (lf 12986944728738600517712) (lf 1004406082002976804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 97867272699952) (lf 3244337) (lf 3244337))) (node (node (lf 1368227) (lf 864770299735310352) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9371846801737359360040) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 9002749773083725561864) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244397) (lf 9002947946860493013028) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90117) (lf 3211631) (lf 765703199339659302) (lf 90117)) (node (lf 88255274378863047984037892) (lf 900799096754339856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 9150512894450206359592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016073) (lf 765686706665242632) (lf 16712016073) (lf 16712016073))) (node (node (lf 110511187370119) (lf 105564055535644) (lf 9002866895261339729980) (lf 110511187370119)) (node (lf 33538124898341) (lf 83567984459800) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197523471) (lf 7822320307239519846454) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224480056519836713138) (lf 6936741460621285212172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 954870335600754742) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 1144014369366392860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826967) (lf 1144024264971386952) (lf 1826967) (lf 1826967)) (node (lf 1148555360443547838) (lf 738671705970737172) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6715326495144419672198) (lf 684626314640162832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33539064487979) (lf 954849988058759198) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1062972118612672548) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 127554087092272) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3211649) (lf 1062942977795948586) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 774702701744455704) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 864785690750566444) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 8781496930589865377800) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739467) (lf 819744752982736926) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 83569326784536) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750412365) (lf 9372062982216054931510) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114800375) (lf 8707664920497642422284) (lf 17114800375) (lf 17114800375))) (node (node (lf 114908697059469) (lf 139651063988282) (lf 114908697059469) (lf 114908697059469)) (node (lf 303125) (lf 109957605818396) (lf 303125) (lf 303125)) (node (lf 14564368585) (lf 950336496316022792) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 9002776801278559600660) (lf 3547567) (lf 3547567))) (node (node (lf 2080612379) (lf 6715326490739862650896) (lf 2080612379) (lf 2080612379)) (node (lf 4362575917) (lf 7822347315643144585246) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 127558314950704) (lf 7852597349) (lf 7852597349)) (node (lf 3408201) (lf 6567788577942053109796) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074117765) (lf 927848735286345744) (lf 846774590507466800) (lf 11074117765)) (node (lf 2751766537) (lf 711652310450946072) (lf 2751766537) (lf 2751766537)) (node (lf 128107668971721) (lf 7600959372857044434988) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 6567707499954620760076) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 878296496611885096) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 954849988058529820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 116554675683386) (lf 1728707) (lf 1728707)) (node (lf 1121531563521933528) (lf 765699907113009166) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013723795) (lf 109964249792584) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322675) (lf 139646433230876) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810587) (lf 950362884863918092) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 8707709960891962720276) (lf 3391773) (lf 3391773))) (node (node (lf 10551960965571011592206) (lf 6715389541134645952528) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 774711501327269928) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 6051162634893771505672) (lf 16443547813) (lf 16443547813)) (node (lf 3359063) (lf 846766893926055972) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 927848735823216664) (lf 1099008059235991600) (lf 13356032135)) (node (lf 127554691563656) (lf 7600833261072361553944) (lf 127554691563656) (lf 127554691563656)) (node (lf 44535388921925) (lf 1144008871808598060) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 1062937482385784844) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 107213927055404) (lf 1171471) (lf 1171471)) (node (lf 130854635782286) (lf 864785690750451740) (lf 130854635782286) (lf 130854635782286)) (node (lf 729159) (lf 7822347334334842257472) (lf 729159) (lf 729159)) (node (lf 16846266557) (lf 7674692289463813898254) (lf 16846266557) (lf 16846266557))) (node (node (lf 116558434312324) (lf 1117009268907638868) (lf 116558434312324) (lf 116558434312324)) (node (lf 3691323417) (lf 774706002426953758) (lf 3691323417) (lf 3691323417)) (node (lf 6241820701) (lf 14966587440) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 765703206855852070) (lf 3162407) (lf 3162407))) (node (node (lf 106113677861009) (lf 864770297587777552) (lf 106113677861009) (lf 106113677861009)) (node (lf 532529) (lf 864783492532666408) (lf 532529) (lf 532529)) (node (lf 15503777959) (lf 846764700003172360) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 7010609514903689986084) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3228021) (lf 1044926379994775590) (lf 1138821)) (node (lf 1026915284316102818) (lf 79171280273424) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 954873085387358340) (lf 1116985074618466344) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9150634525732254580904) (lf 846751500763267080) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 110511187370117) (lf 113254932439068) (lf 8781532987974186729532) (lf 110511187370117)) (node (lf 59927477723179) (lf 1143997876692008984) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929432590) (lf 100062001201206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724918087124272316500) (lf 8707628891700623392780) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 26939175854089) (lf 1116999922186387510) (lf 26939175854089) (lf 26939175854089)) (node (lf 417829) (lf 6442926108) (lf 417829) (lf 417829)) (node (lf 9076798002143725928598) (lf 1144030862041055308) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817025) (lf 7231862348601457147924) (lf 8523817025) (lf 8523817025))) (node (node (lf 88520954929301) (lf 756683904920027152) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 7822284265248361283614) (lf 34638576050203) (lf 34638576050203)) (node (lf 1925351) (lf 1099000915631702052) (lf 1925351) (lf 1925351)) (node (lf 3473723) (lf 855781796473192498) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 878285499884830736) (lf 8560090984400371990570) (lf 2483101701)) (node (lf 2751782949) (lf 900803493189877784) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874249) (lf 954857684640153644) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639370194860933196) (lf 8707800026287440527368) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10403029131) (lf 864780749256523806) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 927825092565123096) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412305) (lf 954868679756480570) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 7674692288364302270476) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520417976457) (lf 927848738507571264) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236837) (lf 116553870311452) (lf 7852236837) (lf 7852236837)) (node (lf 14564270233) (lf 950373879711924232) (lf 14564270233) (lf 14564270233)) (node (lf 3178765) (lf 882786895388868628) (lf 3178765) (lf 3178765))) (node (node (lf 3959676955) (lf 9150296708473952649232) (lf 3959676955) (lf 3959676955)) (node (lf 12886450348) (lf 9150539910550412492830) (lf 12886450348) (lf 12886450348)) (node (lf 7315693637) (lf 950363986925699122) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 8707610890496253411364) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 107212048171024) (lf 1098976173398310960) (lf 13221798021)) (node (lf 7046832169) (lf 6715371531134182948888) (lf 7046832169) (lf 7046832169)) (node (lf 7969930299079227113608) (lf 9371846803936382615596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1648386740300070990) (lf 8707529812508821061644) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 81000834017446539126980612) (lf 107213658783784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11476983951) (lf 774711497837576220) (lf 11476983951) (lf 11476983951)) (node (lf 64327135043605) (lf 139646433230906) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708339416) (lf 6272631653468280750094) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1946361877) (lf 116559171977292) (lf 1946361877) (lf 1946361877)) (node (lf 855784546461073558) (lf 756691602709479454) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728715) (lf 1062972117002059788) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 9002947938064399990804) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572064459407374) (lf 774698305845559312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 7084369471799921393704) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 7674476113383164837896) (lf 7449944167) (lf 7449944167)) (node (lf 3490135) (lf 1044925280483147812) (lf 3490135) (lf 3490135)))) (node (node (node (lf 40133852274697) (lf 1116982327987077144) (lf 8781496953679609561138) (lf 40133852274697)) (node (lf 10994736873683535806474) (lf 9371720692151699734552) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928820162573) (lf 100060658876470) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906709713) (lf 738667307924226060) (lf 15906709713) (lf 15906709713))) (node (node (lf 9731956875) (lf 107213927219244) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605713) (lf 954857684640038940) (lf 35737416605713) (lf 35737416605713)) (node (lf 974871) (lf 954868680561950784) (lf 974871) (lf 974871)) (node (lf 15906611389) (lf 7674728318260832927758) (lf 15906611389) (lf 15906611389))) (node (node (lf 2080563219) (lf 139648916504672) (lf 2080563219) (lf 2080563219)) (node (lf 532505) (lf 9150359766565317345310) (lf 532505) (lf 532505)) (node (lf 778319) (lf 950352990869733412) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 801734202898137130) (lf 3162411) (lf 3162411))) (node (node (lf 105563922038928) (lf 79171280125968) (lf 105563922038928) (lf 105563922038928)) (node (lf 106115624304800) (lf 9150449844055423057960) (lf 106115624304800) (lf 106115624304800)) (node (lf 13282128667113555558440) (lf 738665108900970504) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178857) (lf 8707709969688055742500) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 8560136018197622521894) (lf 1138823)) (node (lf 10846928731713944436742) (lf 954842292282884112) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302198343) (lf 7084369473998944649260) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 7010564463514253410312) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261243017) (lf 10939531292) (lf 9003056047545201262654) (lf 110512261243017)) (node (lf 59926672416805) (lf 864774697781821464) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532717199) (lf 927841585239539766) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114389) (lf 855760899175481356) (lf 16712114389) (lf 16712114389))) (node (node (lf 44531361882121) (lf 107215269134394) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 105558217064476) (lf 4094058517) (lf 4094058517)) (node (lf 8120901717) (lf 9150539936938691559502) (lf 8120901717) (lf 8120901717)) (node (lf 211114689036352) (lf 8781388850795878055956) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 119307817394313) (lf 864770297587531792) (lf 119307817394313) (lf 119307817394313)) (node (lf 94905178115550791936065562) (lf 7822320294045380313118) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1990891) (lf 1004400584847409194) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 855787294031331388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 878294295977984016) (lf 7231970447087142141994) (lf 2483200005)) (node (lf 26940786663433) (lf 83569326391320) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 7379562415175108132908) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429720636300764741676) (lf 6051171644292049518604) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11476787339) (lf 927848736225869854) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884139) (lf 1116976278525444120) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750363153) (lf 954873077803057210) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372063017957968363702) (lf 9002857861673805905932) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 720655664502898824) (lf 107215269396544) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 954876376337989660) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 1004384090159480844) (lf 1007709) (lf 1007709)) (node (lf 3293455) (lf 1098959680723877908) (lf 3293455) (lf 3293455))) (node (node (lf 33537050976269) (lf 7084306408210998558736) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823350956091) (lf 9372062969021915398174) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906709733) (lf 1098994319501459506) (lf 15906709733) (lf 15906709733)) (node (lf 3408207) (lf 7010528450110397169700) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 878288798956634136) (lf 1044938474622779440) (lf 2617368583)) (node (lf 128104447402149) (lf 756688306724732952) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 1116987273641558060) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114718439) (lf 765699906978791436) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743115) (lf 1144021519011135528) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040419471) (lf 900812289282998300) (lf 16040419471) (lf 16040419471)) (node (lf 134704738771093) (lf 7822320312737077985344) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255332411) (lf 6936723447322287325198) (lf 8255332411) (lf 8255332411))) (node (node (lf 5704491029) (lf 139651063988300) (lf 5704491029) (lf 5704491029)) (node (lf 1107989974220062870) (lf 7822176178857304195102) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 738671708319547412) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 765702107344224292) (lf 3473695) (lf 3473695))) (node (node (lf 8191075032088930599054) (lf 9371720687753653223440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551833759) (lf 9371765736944066543656) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449927719) (lf 7674485120582419595272) (lf 7449927719) (lf 7449927719)) (node (lf 3490139) (lf 6936777502612443775012) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760533807327459983364) (lf 107212987154460) (lf 9002947954557074407474) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 819738700165857304) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 1116992771199549494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15973810384) (lf 7674584201973245181964) (lf 15973810384) (lf 15973810384))) (node (node (lf 10671497359) (lf 1144021519279570988) (lf 10671497359) (lf 10671497359)) (node (lf 1369129474381414416) (lf 100059450884124) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1777863) (lf 1144019866924875840) (lf 1777863) (lf 1777863)) (node (lf 137454792966332) (lf 87970862727188) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 10671562903) (lf 684626310076760080) (lf 10671562903) (lf 10671562903)) (node (lf 991257) (lf 7379517371482252951582) (lf 991257) (lf 991257)) (node (lf 2089183) (lf 950357388916310052) (lf 2089183) (lf 2089183)) (node (lf 3457325) (lf 1044928582776586282) (lf 3457325) (lf 3457325))) (node (node (lf 352291) (lf 864770298393133072) (lf 352291) (lf 352291)) (node (lf 581699) (lf 7822320299542938452008) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 7674584199774221926408) (lf 16712016103) (lf 16712016103)) (node (lf 3342697) (lf 8707718976887310499876) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 846770192460939306) (lf 1335435)) (node (lf 11342766215) (lf 1143993478645809168) (lf 11342766215) (lf 11342766215)) (node (lf 15503843527) (lf 7822239236948668891180) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 7231970428395444469768) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793297612932) (lf 139648916504604) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 900803494800850968) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 9150539923744552026166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 1062926485121531916) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090457605750796) (lf 116561319460922) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7852154901) (lf 1116998268757737500) (lf 7852154901) (lf 7852154901)) (node (lf 6510288921) (lf 1117009263874277460) (lf 6510288921) (lf 6510288921)) (node (lf 3252619) (lf 765693303735009300) (lf 3252619) (lf 3252619))) (node (node (lf 972861642219094152) (lf 79171279880208) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222026781) (lf 954849988058906654) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 122607492284464) (lf 1597603) (lf 1597603)) (node (lf 3293509) (lf 936856485370658884) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 864780748316999696) (lf 9002857878166480322602) (lf 10000343173)) (node (lf 57727112241161) (lf 6346391613663047041048) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 864785692898099244) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941733) (lf 720657313635139596) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 1116999920575774750) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 774706000279355420) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 6443073594) (lf 14027399313) (lf 14027399313)) (node (lf 8121131113) (lf 8707800028486463782924) (lf 8121131113) (lf 8121131113))) (node (node (lf 936836693155217544) (lf 1144021520621748288) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 34638307680295) (lf 116554675683356) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608356753915930) (lf 1004392886252634124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408153) (lf 8781451901190661357588) (lf 3408153) (lf 3408153))) (node (node (lf 10478164998020038606860) (lf 7822176171160722800656) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 34638576148511) (lf 7379472340983537303592) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443613413) (lf 1062972120357503038) (lf 16443613413) (lf 16443613413)) (node (lf 3391829) (lf 8707628904894762926116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208302727) (lf 107212584730648) (lf 1062953972912341040) (lf 11208302727)) (node (lf 127554691580068) (lf 774702702684110872) (lf 127554691580068) (lf 127554691580068)) (node (lf 15772278987) (lf 954857685445673004) (lf 15772278987) (lf 15772278987)) (node (lf 2089199) (lf 855771899526365196) (lf 2089199) (lf 2089199))) (node (node (lf 774698310208405636) (lf 864785697394393132) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583311) (lf 1116985074618007580) (lf 16040583311) (lf 16040583311)) (node (lf 9003002018649834406036) (lf 954868679756578880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816755) (lf 936826793187737614) (lf 17114816755) (lf 17114816755))) (node (node (lf 954846693886673028) (lf 1144027568137027662) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991287) (lf 6715389548831227346974) (lf 991287) (lf 991287)) (node (lf 6510321749) (lf 950352989795991572) (lf 6510321749) (lf 6510321749)) (node (lf 3195173) (lf 855774099891798052) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140077751713934) (lf 7822239221555506102288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592317) (lf 92365419659304) (lf 4362592317) (lf 4362592317)) (node (lf 15638257831) (lf 7674512142180183867400) (lf 15638257831) (lf 15638257831)) (node (lf 3408225) (lf 8560090981101837107236) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760605869320014209028) (lf 100066497314844) (lf 9003083062545895768114) (lf 79791760605869320014209028)) (node (lf 26941055131685) (lf 9150404799263056248856) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806795) (lf 7822284278442500816950) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443662515) (lf 9002749775282748817420) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 900827140072210486) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 927841584031383580) (lf 3959873587) (lf 3959873587)) (node (lf 2023635) (lf 9150512912042392404040) (lf 2023635) (lf 2023635)) (node (lf 8523735103) (lf 1044923084413141012) (lf 8523735103) (lf 8523735103))) (node (node (lf 12282159251) (lf 6715299469142098378768) (lf 12282159251) (lf 12282159251)) (node (lf 8120508441) (lf 9150404802561591132190) (lf 8120508441) (lf 8120508441)) (node (lf 843877) (lf 950363985986175012) (lf 843877) (lf 843877)) (node (lf 3260721) (lf 103364830920752) (lf 3260721) (lf 3260721))) (node (node (lf 1400995) (lf 9150449830861283524624) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 92365419806760) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 747672308155727880) (lf 16712016101) (lf 16712016101)) (node (lf 3260781) (lf 9003056033251550101540) (lf 3260781) (lf 3260781)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 6936741474914936373286) (lf 90119)) (node (lf 95119098552453) (lf 9150485859658302554128) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 954855486422417448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016041) (lf 6567806576947399835656) (lf 16712016041) (lf 16712016041))) (node (node (lf 84122371432581) (lf 107215269134364) (lf 7674728343549600366652) (lf 84122371432581)) (node (lf 24741897609229) (lf 954846689523875864) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 900819987475267638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 7010528436916257636364) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 100066497658934) (lf 9346855575561) (lf 9346855575561)) (node (lf 133052920774802) (lf 105557411708956) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023623) (lf 9372062992111659581512) (lf 2023623) (lf 2023623)) (node (lf 1148555359906676926) (lf 6567779561946705330196) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1253401) (lf 9150269686876188377104) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 86867861520414) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925349) (lf 1071972720797663268) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 129753110380592) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3277185) (lf 1098971775351783466) (lf 1089541)) (node (lf 8486322021408760414342) (lf 819738698689249304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 900814488306401324) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 7674701293364533772296) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 878301993499017246) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 1116976278525280280) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523155985) (lf 900825483422728250) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130791) (lf 9002812825677532119052) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520417992841) (lf 900827140743299136) (lf 88520417992841) (lf 88520417992841)) (node (lf 958501) (lf 1117002666804314140) (lf 958501) (lf 958501)) (node (lf 16711885013) (lf 1004379691844468744) (lf 16711885013) (lf 16711885013)) (node (lf 3227913) (lf 801722100888240148) (lf 3227913) (lf 3227913))) (node (node (lf 3959660571) (lf 711647909854298128) (lf 3959660571) (lf 3959660571)) (node (lf 4362575901) (lf 927828391100006430) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 129757338239024) (lf 7047258181) (lf 7047258181)) (node (lf 3424585) (lf 6936723459416915230756) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221601413) (lf 954852740864573456) (lf 855781789896425520) (lf 13221601413)) (node (lf 7046766629) (lf 9150296712871999160344) (lf 7046766629) (lf 7046766629)) (node (lf 128107132035209) (lf 7822320301741961707564) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648386740300103782) (lf 6936642381429482881036) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 42334217674757) (lf 878301994170105896) (lf 42334217674757) (lf 42334217674757)) (node (lf 1062952877763674252) (lf 86867861291036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1990867) (lf 1117009263874179130) (lf 1990867) (lf 1990867)) (node (lf 136905708437736) (lf 87970460073998) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013756563) (lf 1117002671837872200) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1144050653250650140) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1004406080392364044) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 9002857866071852417044) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613777399830) (lf 774698304637599760) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 9150359772062875484200) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369543845) (lf 6272523563778688778248) (lf 15369543845) (lf 15369543845)) (node (lf 3408215) (lf 855774093315014692) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7305658333200028598407) (lf 954852741401444376) (lf 7010609522600271380530) (lf 7305658333200028598407)) (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9372062976718496792620) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960233) (lf 1071944681640542220) (lf 16040960233) (lf 16040960233))) (node (node (lf 43432789811215) (lf 954857689941966892) (lf 43432789811215) (lf 43432789811215)) (node (lf 130854635749518) (lf 900814488306286620) (lf 130854635749518) (lf 130854635749518)) (node (lf 729111) (lf 927847082797678656) (lf 729111) (lf 729111)) (node (lf 16443613405) (lf 8560136005003482988558) (lf 16443613405) (lf 16443613405))) (node (node (lf 1237015) (lf 1144030866671910996) (lf 1237015) (lf 1237015)) (node (lf 8120623145) (lf 7600833264370896437278) (lf 8120623145) (lf 8120623145)) (node (lf 6241755165) (lf 122607493185586) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 91270202916902) (lf 3211559) (lf 3211559))) (node (node (lf 88521290481808) (lf 900799095143612432) (lf 88521290481808) (lf 88521290481808)) (node (lf 106115691421857) (lf 7600923341861002149928) (lf 106115691421857) (lf 106115691421857)) (node (lf 1908841) (lf 1044923083607834632) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 7231970443788607258660) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7010609516003201613862) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1116971880478769168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1144006672785342504) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 936823494652854280) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001391241) (lf 113262784528412) (lf 8707800054874742849596) (lf 92919001391241)) (node (lf 59926403964941) (lf 7379562404179991855128) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300559) (lf 1116992771199696950) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114419) (lf 9002776796880513089548) (lf 16712114419) (lf 16712114419))) (node (node (lf 44531361898505) (lf 1144014371850010678) (lf 44531361898505) (lf 44531361898505)) (node (lf 417813) (lf 136347495383068) (lf 417813) (lf 417813)) (node (lf 1777753) (lf 136347495694412) (lf 1777753) (lf 1777753)) (node (lf 8523620417) (lf 7674584206371291693076) (lf 8523620417) (lf 8523620417))) (node (node (lf 88520954929289) (lf 774698303697944592) (lf 88520954929289) (lf 88520954929289)) (node (lf 67624193450027) (lf 864777996316704798) (lf 67624193450027) (lf 67624193450027)) (node (lf 1990887) (lf 122606686961702) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 882803394237464626) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 89619861569552) (lf 8707664936990316838954) (lf 4630585349)) (node (lf 22542605918217) (lf 83567984214040) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 94564442914860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1639370194860933164) (lf 8781587002582412951560) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11476770955) (lf 878307491057238046) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 954846690329395224) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 105559559241786) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 8560136003903971360780) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697043081) (lf 954868685058244672) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852236821) (lf 6443073564) (lf 7852236821) (lf 7852236821)) (node (lf 16711884953) (lf 1004417075240370184) (lf 16711884953) (lf 16711884953)) (node (lf 3195149) (lf 1044916484390125588) (lf 3195149) (lf 3195149))) (node (node (lf 10671579283) (lf 9371657637358869921808) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 9371900839435329765406) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1004407182454145074) (lf 7315693605) (lf 7315693605)) (node (lf 3440973) (lf 765702099828031524) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1105927) (lf 1116999919636250640) (lf 855787287454646320) (lf 1105927)) (node (lf 57727649128457) (lf 756688304174596120) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560226109437932765320) (lf 927836086473424940) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114718443) (lf 8781316788803793485836) (lf 17114718443) (lf 17114718443))) (node (node (lf 81000834017453136398098442) (lf 1116985077504344104) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040419495) (lf 819747494782369820) (lf 16040419495) (lf 16040419495)) (node (lf 102762974726248130400632900) (lf 1144050653250650170) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905574121688) (lf 738668407435853838) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 46731190542357) (lf 116561319460940) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 7084306415907579953182) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 1098994316951322636) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 9003056024455457079316) (lf 3359007) (lf 3359007))) (node (node (lf 105014166282391) (lf 7822194185559232315408) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117023) (lf 7379517376979811090472) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047274567) (lf 8707493781512778776584) (lf 7047274567) (lf 7047274567)) (node (lf 3359067) (lf 1062939679261065252) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926016521) (lf 1116999920173121560) (lf 9002857882564526833714) (lf 40134926016521)) (node (lf 90068884532266470469812234) (lf 819738698957897752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458639373) (lf 927841584031416374) (lf 51132458639373) (lf 51132458639373)) (node (lf 130857723298000) (lf 6567779557548658819084) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 113809185431691) (lf 1116987276527599660) (lf 113809185431691) (lf 113809185431691)) (node (lf 11215908654132547092496) (lf 94564442800156) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038938879508502) (lf 9150539929242110165056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 137455329968348) (lf 738678309751390228) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 2080563207) (lf 139651063988320) (lf 2080563207) (lf 2080563207)) (node (lf 991297) (lf 9371720695450234617886) (lf 991297) (lf 991297)) (node (lf 1040479) (lf 1004396186398179364) (lf 1040479) (lf 1040479)) (node (lf 3195179) (lf 846770199171924010) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 1116971880478621712) (lf 1335331) (lf 1335331)) (node (lf 12953567392) (lf 9371810772940340330536) (lf 12953567392) (lf 12953567392)) (node (lf 108807751456828358694338600) (lf 6567779555349635563528) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211625) (lf 8781496945983028166692) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 8707709970787567370278) (lf 1204359)) (node (lf 10847144912192706764834) (lf 9150539902853831098384) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 98531217785703672605851654) (lf 7379517379178834346028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 7674647250169005228040) (lf 16040960235) (lf 16040960235))) (node (node (lf 6198790635083801870468) (lf 13087014940) (lf 9003074061943710777406) (lf 6198790635083801870468)) (node (lf 33538393350157) (lf 9150449835259330035736) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 9150512902146787754038) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641205973) (lf 882782497342357516) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44533509398541) (lf 109964249595962) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852236851) (lf 927847081589604380) (lf 7852236851) (lf 7852236851)) (node (lf 5973385241) (lf 1117005965339394126) (lf 5973385241) (lf 5973385241)) (node (lf 211114286383168) (lf 9002749779680795328532) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 720660063086346376) (lf 900799095143366672) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124557991190806554) (lf 900806793335734302) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925315) (lf 1004406082405629994) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 936852087324147772) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 878301992559493136) (lf 7674692304856976687146) (lf 4630683653)) (node (lf 57727649128487) (lf 1116976278524887064) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 864785691555921964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639370194458083372) (lf 639588116121894924) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 13624270987) (lf 954852741804097566) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 1143997876692320280) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448521) (lf 1117002666804314170) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 8707718963693170966540) (lf 2039929) (lf 2039929))) (node (node (lf 936828446616682632) (lf 1116998271643877440) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3691405351) (lf 113256140750876) (lf 3691405351) (lf 3691405351)) (node (lf 761883) (lf 87970326142988) (lf 761883) (lf 761883)) (node (lf 3375377) (lf 6936777493816350752788) (lf 3375377) (lf 3375377))) (node (node (lf 10478020865789331144716) (lf 7379454313390888255504) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356211743) (lf 6715389554328785485864) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443580645) (lf 1099000916571226162) (lf 16443580645) (lf 16443580645)) (node (lf 3457359) (lf 7231889378995314442276) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764852231) (lf 774708756306296856) (lf 1062952873400696880) (lf 4764852231)) (node (lf 128104447402121) (lf 9150341748868272947224) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 1144008871808434220) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 87970325856268) (lf 16040911055) (lf 16040911055))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819161231) (lf 92364077334556) (lf 12819161231) (lf 12819161231)) (node (lf 134704470204565) (lf 900825485033406528) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 7010510423617259749390) (lf 2089211) (lf 2089211))) (node (node (lf 117108257235091) (lf 954876383787122766) (lf 117108257235091) (lf 117108257235091)) (node (lf 532535) (lf 756691605259616286) (lf 532535) (lf 532535)) (node (lf 2056347) (lf 950349691261059092) (lf 2056347) (lf 2056347)) (node (lf 3490079) (lf 90170691289124) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843104918) (lf 819734300911386640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 864783491727310888) (lf 17114325151) (lf 17114325151)) (node (lf 16040927463) (lf 720657313366704136) (lf 16040927463) (lf 16040927463)) (node (lf 3539291) (lf 7010564478907416199204) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 107213658325020) (lf 9003056040948131495986) (lf 79791760605864921497911300)) (node (lf 15771984011) (lf 7600878297068635340824) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 1144014369366425654) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15839592656) (lf 8560027917512914272268) (lf 15839592656) (lf 15839592656))) (node (node (lf 113810124972175) (lf 107214597996598) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369129474381381648) (lf 864791188308672540) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 2023641) (lf 9372062987713613070400) (lf 2023641) (lf 2023641)) (node (lf 134156258083004) (lf 801728704534691860) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10268893319) (lf 5829855753602429288464) (lf 10268893319) (lf 10268893319)) (node (lf 4362412057) (lf 819741998700740638) (lf 4362412057) (lf 4362412057)) (node (lf 1826975) (lf 1004400584444756004) (lf 1826975) (lf 1826975)) (node (lf 3178801) (lf 1062942981286101034) (lf 3178801) (lf 3178801))) (node (node (lf 417827) (lf 7600923328666862616592) (lf 417827) (lf 417827)) (node (lf 614467) (lf 900812290893873192) (lf 614467) (lf 614467)) (node (lf 15638257865) (lf 8560027915313891016712) (lf 15638257865) (lf 15638257865)) (node (lf 3178861) (lf 9002866882067200196644) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 855777391849898026) (lf 1597579)) (node (lf 15503532199) (lf 9372062961325334003728) (lf 15503532199) (lf 15503532199)) (node (lf 13893165191) (lf 819749696624312364) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 7674692286165279014920) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793767399558) (lf 139651063988252) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723173) (lf 9150485864056349065240) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 9371900852629469298742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523817079) (lf 1098955282677366796) (lf 8523817079) (lf 8523817079))) (node (node (lf 10035389090457605750792) (lf 13087014970) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 499749) (lf 1144019866924613660) (lf 499749) (lf 499749)) (node (lf 8120901705) (lf 1144030862041153620) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 6567806583544469602324) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134344) (lf 1116971880478375952) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124077) (lf 86867861667870) (lf 4094124077) (lf 4094124077)) (node (lf 8929278100447367282850) (lf 116011093688368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 1099005863165591656) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 878307490117713936) (lf 9002866885365735079978) (lf 11074084997)) (node (lf 3288670245) (lf 6715326495137909162008) (lf 3288670245) (lf 3288670245)) (node (lf 128107132035269) (lf 9150449846254446313516) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676909) (lf 6051198665889813790732) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957888523) (lf 1144003926154002462) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884109) (lf 819741997224149020) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912791167120) (lf 136347495530554) (lf 114912791167120) (lf 114912791167120)) (node (lf 991337) (lf 9002947933666353479692) (lf 991337) (lf 991337))) (node (node (lf 10134659219) (lf 109964249628744) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1117009263874179100) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 1004396184787566604) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 9002812830075578630164) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663780156267462668) (lf 756683908678221840) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216705591) (lf 774711499985092648) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676933) (lf 1099000917376532542) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 8781415881189735350308) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355786375) (lf 864780748853870616) (lf 1098982770468175920) (lf 13355786375)) (node (lf 1044928033423917192) (lf 7084324427007554584600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197963) (lf 9150539918246993887276) (lf 13893197963) (lf 13893197963)) (node (lf 1958095) (lf 882793497290637324) (lf 1958095) (lf 1958095))) (node (node (lf 94567664820362) (lf 878307491996762156) (lf 94567664820362) (lf 94567664820362)) (node (lf 104465014505614) (lf 1144006672784883740) (lf 104465014505614) (lf 104465014505614)) (node (lf 9002984002601856041108) (lf 105559559340096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816747) (lf 9002812826777043746830) (lf 17114816747) (lf 17114816747))) (node (node (lf 116558434312338) (lf 116559172075604) (lf 116558434312338) (lf 116558434312338)) (node (lf 4362526761) (lf 774706001218994206) (lf 4362526761) (lf 4362526761)) (node (lf 6510321741) (lf 122605479002132) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 1044925284241702948) (lf 3227941) (lf 3227941))) (node (node (lf 88521357598865) (lf 819734303461523472) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592305) (lf 1116985074618155048) (lf 4362592305) (lf 4362592305)) (node (lf 16040911047) (lf 738678308946083848) (lf 16040911047) (lf 16040911047)) (node (lf 3440993) (lf 8707664933691781955620) (lf 3440993) (lf 3440993)))) (node (node (node (lf 84122371432583) (lf 107214597963804) (lf 7231979464182001549372) (lf 84122371432583)) (node (lf 33538393350187) (lf 9371765728147973521432) (lf 33538393350187) (lf 33538393350187)) (node (lf 61028331806735) (lf 864791190456238134) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846348531) (lf 6936723446222775697420) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671480967) (lf 107214598144054) (lf 10671480967) (lf 10671480967)) (node (lf 133602945163411) (lf 954863182198259740) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728663) (lf 9150539933640156676168) (lf 1728663) (lf 1728663)) (node (lf 115457101795695841518534718) (lf 1062937482922655764) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671546503) (lf 684626312090026000) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399027) (lf 9371765731446508404766) (lf 34638710399027) (lf 34638710399027)) (node (lf 876645) (lf 1004407181514620964) (lf 876645) (lf 876645)) (node (lf 3309873) (lf 104464342564912) (lf 3309873) (lf 3309873))) (node (node (lf 1466531) (lf 9371810759746200797200) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1116985074618302504) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 6936723444023752441864) (lf 15638241481) (lf 15638241481)) (node (lf 3309933) (lf 8781713118765142343716) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 846767993437683750) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 9371846788543219826704) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 9150539916047970631720) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638012073) (lf 6936741458422261956616) (lf 15638012073) (lf 15638012073))) (node (node (lf 92918464454789) (lf 109964249595932) (lf 8560172059089269456956) (lf 92918464454789)) (node (lf 59926403964965) (lf 83569326637080) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 9371846809433940754486) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679253) (lf 7231889365801174908940) (lf 7852679253) (lf 7852679253))) (node (node (lf 26939175854093) (lf 107214598307894) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177395601554) (lf 5100748828) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1630359) (lf 116554675683404) (lf 1630359) (lf 1630359)) (node (lf 1148553160883421374) (lf 6936714443421567451156) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1677893641) (lf 9371630615761105649680) (lf 1677893641) (lf 1677893641)) (node (lf 67624059232307) (lf 1116979577060016158) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 1071979317867429924) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 134151156957232) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3342721) (lf 7010564482205951082538) (lf 872488965)) (node (lf 1384489) (lf 83566776254488) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 94563100737580) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 7674728314962298044424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 89620801339422) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238057828838834188) (lf 1143997876692156440) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412361) (lf 105558217064506) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 7010609501709550452748) (lf 16712130743) (lf 16712130743))) (node (node (lf 114908697059465) (lf 105564055633984) (lf 114908697059465) (lf 114908697059465)) (node (lf 958485) (lf 1144024264971190300) (lf 958485) (lf 958485)) (node (lf 14564368537) (lf 1004392885984198664) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 846758097833033748) (lf 3293449) (lf 3293449))) (node (node (lf 2080595987) (lf 7084261372214724771856) (lf 2080595987) (lf 2080595987)) (node (lf 4094009373) (lf 9150512888952648220702) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 134154579509296) (lf 7047258149) (lf 7047258149)) (node (lf 3457353) (lf 7674593222366639472676) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 954870333050617872) (lf 1062947375842476080) (lf 11074183301)) (node (lf 57727112224777) (lf 9371657641756916432920) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 900814489917128748) (lf 128107668906121) (lf 128107668906121)) (node (lf 1648378493627318350) (lf 7010429357724455305228) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 42334217805837) (lf 878307491728326696) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 1116979577059786780) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 1144030862041055290) (lf 1728659) (lf 1728659)) (node (lf 136905708437720) (lf 846764700405825550) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7748434236364146507923) (lf 1144024269602144328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 6346436652957855711262) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 950363984375562252) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 8707718968091217477652) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399822) (lf 7084324422609508073488) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 9371720700947792756776) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003074085041038983332) (lf 630578717843881992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424599) (lf 882795691481890852) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 954870333587488792) (lf 7231970451485188653106) (lf 1122313)) (node (lf 10994520700901422022666) (lf 774702705234247704) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928820162629) (lf 864791188308705334) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960209) (lf 1098966279404814348) (lf 16040960209) (lf 16040960209))) (node (node (lf 9961593089371192508422) (lf 954870334929666092) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416605737) (lf 94563100622876) (lf 35737416605737) (lf 35737416605737)) (node (lf 679959) (lf 9150512907644345892928) (lf 679959) (lf 679959)) (node (lf 16443613373) (lf 8707709957593427836942) (lf 16443613373) (lf 16443613373))) (node (node (lf 2080579607) (lf 136350381572192) (lf 2080579607) (lf 2080579607)) (node (lf 8120623129) (lf 7822194193255813709854) (lf 8120623129) (lf 8120623129)) (node (lf 1810645) (lf 129757338665068) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 846768000148668454) (lf 3227943) (lf 3227943))) (node (node (lf 105563922088088) (lf 79169937948688) (lf 105563922088088) (lf 105563922088088)) (node (lf 12953567420) (lf 7822284270745919422504) (lf 12953567420) (lf 12953567420)) (node (lf 66527500509225) (lf 6125057697579801018376) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162467) (lf 7674692301558441803812) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 7231970444888118886438) (lf 1335429)) (node (lf 1026913085091496068) (lf 1143993478645645328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026937276495052932) (lf 9372062974519473537064) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 1044909887320358920) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187435657) (lf 116559171977244) (lf 8707908141265799938108) (lf 110511187435657)) (node (lf 33538393350181) (lf 864774696439644184) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967751) (lf 1144014369366573110) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662549) (lf 801717702841729036) (lf 16443662549) (lf 16443662549))) (node (node (lf 44533509398543) (lf 1144021519950659638) (lf 44533509398543) (lf 44533509398543)) (node (lf 958515) (lf 139646432919580) (lf 958515) (lf 958515)) (node (lf 6510288981) (lf 139646433230924) (lf 6510288981) (lf 6510288981)) (node (lf 8120967233) (lf 8560027921910960783380) (lf 8120967233) (lf 8120967233))) (node (node (lf 88520954912905) (lf 819734300642738192) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 9150449838557864919070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 122606955397162) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 1062947379332612146) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 107212047613968) (lf 9002812842170206535722) (lf 2483134469)) (node (lf 57727112241189) (lf 927825091356753944) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 1116987273641410604) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429720636300764741676) (lf 9002947931467330224136) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624254603) (lf 900827138461597726) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 9150539907251877609496) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388905489) (lf 1116998268757737530) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783927) (lf 8707709956493916209164) (lf 17114783927) (lf 17114783927))) (node (node (lf 114909770817677) (lf 954870336271843392) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852040213) (lf 136347495530524) (lf 7852040213) (lf 7852040213)) (node (lf 1117012018828214424) (lf 666609716234977292) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3293453) (lf 1062930883168043028) (lf 3293453) (lf 3293453))) (node (node (lf 10671579275) (lf 6346436645261274316816) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 1116979577060327454) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852564549) (lf 1062965522482430002) (lf 7852564549) (lf 7852564549)) (node (lf 3457357) (lf 6567806592340562624548) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006706695) (lf 1144021517400522768) (lf 882808885621522480) (lf 1006706695)) (node (lf 7046766601) (lf 7084306412609045069848) (lf 7046766601) (lf 7046766601)) (node (lf 8560262138234951729288) (lf 954857684640301100) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943823) (lf 9002677717688710758412) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136196747268) (lf 1116999921246863400) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819193999) (lf 92362869375004) (lf 12819193999) (lf 12819193999)) (node (lf 102762089264516544363790356) (lf 900825483691229248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056315) (lf 6567779558648170446862) (lf 2056315) (lf 2056315))) (node (node (lf 5704458261) (lf 13087014988) (lf 5704458261) (lf 5704458261)) (node (lf 1107989974220161174) (lf 7379454321087469649950) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 122606285078542) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 9003074038853966594068) (lf 3408159) (lf 3408159))) (node (node (lf 105014166282383) (lf 774698307187736592) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819292319) (lf 819747497601056808) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 720654014831771656) (lf 7047274535) (lf 7047274535)) (node (lf 3391835) (lf 1071946878650023972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926082057) (lf 1144003925751349272) (lf 8707718984583891894322) (lf 40134926082057)) (node (lf 10994736881380117200906) (lf 7084369463003828371480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551661581) (lf 954863182198292534) (lf 59928551661581) (lf 59928551661581)) (node (lf 15973843176) (lf 6936714439023520940044) (lf 15973843176) (lf 15973843176))) (node (node (lf 87420906365063) (lf 1116999921515298860) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381414440) (lf 1116987273641295900) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1777875) (lf 9371900858127027437632) (lf 1777875) (lf 1777875)) (node (lf 137455329968316) (lf 747685509006147604) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 3691241495) (lf 1144050655733727352) (lf 3691241495) (lf 3691241495)) (node (lf 335897) (lf 819741997492781086) (lf 335897) (lf 335897)) (node (lf 778271) (lf 116009482977316) (lf 778271) (lf 778271)) (node (lf 3244331) (lf 855777398426681386) (lf 3244331) (lf 3244331))) (node (node (lf 303139) (lf 1143993478645497872) (lf 303139) (lf 303139)) (node (lf 12953551008) (lf 900812289551695912) (lf 12953551008) (lf 12953551008)) (node (lf 13282196222757367775272) (lf 6936714436824497684488) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3228009) (lf 9002857874867945439268) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 8781496947082539794470) (lf 1597575)) (node (lf 10847144904496058220550) (lf 9371900831738748370960) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 819749695282135084) (lf 13893181639) (lf 13893181639)) (node (lf 16846266603) (lf 9002812823478508863496) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379382255801213173892) (lf 136350381572124) (lf 9003074085033454960744) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 9371810764144247308312) (lf 59927477755949) (lf 59927477755949)) (node (lf 8191291231262545068174) (lf 9371873831031705026614) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443547861) (lf 936825693676109836) (lf 16443547861) (lf 16443547861))) (node (node (lf 44533509398537) (lf 13086851130) (lf 44533509398537) (lf 44533509398537)) (node (lf 3422855189) (lf 954868679756480540) (lf 3422855189) (lf 3422855189)) (node (lf 6510288969) (lf 1144027563506270286) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 6567788569145960087572) (lf 3187075) (lf 3187075))) (node (node (lf 7969714099905612644488) (lf 79169937702928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1548349) (lf 9150485867354883948574) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1099000916034355242) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 1044938478381236284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 89619861815312) (lf 8560136020396645777450) (lf 4630814725)) (node (lf 2751782921) (lf 1143997876691763224) (lf 2751782921) (lf 2751782921)) (node (lf 128107132035271) (lf 7600923344060025405484) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941739) (lf 6936615359831718608908) (lf 1941739) (lf 1941739))) (node (node (lf 11476885643) (lf 954870333990141982) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 9372062965723380514840) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858284177) (lf 1144024264971190330) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121131113) (lf 9002866868873060663308) (lf 8121131113) (lf 8121131113))) (node (node (lf 936836693155233932) (lf 1116999922857476160) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7986405427) (lf 1117005965339246620) (lf 7986405427) (lf 7986405427)) (node (lf 614427) (lf 122606285062156) (lf 614427) (lf 614427)) (node (lf 3522833) (lf 7010564470111323176980) (lf 3522833) (lf 3522833))) (node (node (lf 10478164980977407000588) (lf 756683907336044560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956087) (lf 774711498777133096) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241477) (lf 1044951124644003900) (lf 15638241477) (lf 15638241477)) (node (lf 3539279) (lf 7674611236765148987428) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 878296495538143256) (lf 1071960072789655600) (lf 9597689991)) (node (lf 128104447385737) (lf 9371702677753190219800) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 7822347323339725979692) (lf 5302231115) (lf 5302231115)) (node (lf 1958119) (lf 801728703997820940) (lf 1958119) (lf 1958119))) (node (node (lf 774698310208405636) (lf 878301994438541356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583335) (lf 954855485616750620) (lf 16040583335) (lf 16040583335)) (node (lf 9003002018649834406084) (lf 9150485886046581620800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056435) (lf 6936741461720796839950) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235077) (lf 113262784675918) (lf 117108257235077) (lf 117108257235077)) (node (lf 450601) (lf 9150341752166807830558) (lf 450601) (lf 450601)) (node (lf 9224371956932425629850) (lf 738671709124853780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 801730904363253796) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627843104910) (lf 7084369458605781860368) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1144019871287656606) (lf 900812289283145768) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16577798375) (lf 6051198663690790535176) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 7231925407792333471780) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869319544422404) (lf 94568939094044) (lf 8781713126461723738162) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 7822239225953552613400) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 7379562420672666271798) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990771) (lf 8707601870102859120652) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 864791194952532022) (lf 13892722831) (lf 13892722831)) (node (lf 11215908654132547092496) (lf 900819985864507420) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777815) (lf 109957605851208) (lf 1777815) (lf 1777815)) (node (lf 2089087) (lf 846764700808478740) (lf 2089087) (lf 2089087))) (node (node (lf 12282175639) (lf 6198790635077291409424) (lf 12282175639) (lf 12282175639)) (node (lf 8120705065) (lf 7822239229252087496734) (lf 8120705065) (lf 8120705065)) (node (lf 6510321745) (lf 950362886474530852) (lf 6510321745) (lf 6510321745)) (node (lf 3211569) (lf 1098971778305130538) (lf 3211569) (lf 3211569))) (node (node (lf 1351843) (lf 7822284257551779889168) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9150485872852442087464) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 8707601867903835865096) (lf 15638257833) (lf 15638257833)) (node (lf 3195245) (lf 9002893903664964468772) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 936842186350526506) (lf 1335443)) (node (lf 100616656707719) (lf 711652306021744664) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 9150404810258172526636) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 8560136001704948105224) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793767399556) (lf 774708756708950046) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 9371846792941266337816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1116992771199860790) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 6936777489418304241676) (lf 8523800631) (lf 8523800631))) (node (node (lf 79724190736521) (lf 136350381572154) (lf 79724190736521) (lf 79724190736521)) (node (lf 499733) (lf 109956263641116) (lf 499733) (lf 499733)) (node (lf 5973286937) (lf 9372062998708729348180) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 7010528441314304147476) (lf 3326211) (lf 3326211))) (node (node (lf 972865490711117960) (lf 1143993478645252112) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094124061) (lf 1116979577060163614) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 122608163455024) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 6272640672762163413028) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221568645) (lf 900827137522073616) (lf 9003056036550084984874) (lf 13221568645)) (node (lf 26940786647049) (lf 711652307900809240) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 9371810775139363586092) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941677) (lf 6272559594774731063308) (lf 1941677) (lf 1941677))) (node (node (lf 24740957921293) (lf 1144021518340046878) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 864777994168942620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 696403) (lf 139646433067066) (lf 696403) (lf 696403)) (node (lf 991321) (lf 9003056020057410568204) (lf 991321) (lf 991321))) (node (node (lf 10403094675) (lf 927851487487967304) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 1144030862041055260) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810635) (lf 116007872364556) (lf 1810635) (lf 1810635)) (node (lf 3522841) (lf 7010609506107596963860) (lf 3522841) (lf 3522841))) (node (node (lf 10478164998020038557708) (lf 9150341744470226436112) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 69823216705567) (lf 7600833269868454576168) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 1099009165928333422) (lf 15906676901) (lf 15906676901)) (node (lf 3473749) (lf 9002776810074652622884) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 936856480001851440) (lf 11208351879)) (node (lf 1044928033423917192) (lf 7379472332187444281368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 9371900847131911159852) (lf 15772246155) (lf 15772246155)) (node (lf 17114718443) (lf 936836692819181580) (lf 17114718443) (lf 17114718443))) (node (node (lf 94567463469188) (lf 900814494413422636) (lf 94567463469188) (lf 94567463469188)) (node (lf 130854635782310) (lf 819749693805658140) (lf 130854635782310) (lf 130854635782310)) (node (lf 9003002017000365523092) (lf 1116998268757835840) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332141) (lf 7010609502809062080526) (lf 16846332141) (lf 16846332141))) (node (node (lf 954846693886673028) (lf 116561319559252) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362526745) (lf 7084324430306089467934) (lf 4362526745) (lf 4362526745)) (node (lf 6510321693) (lf 116009483894820) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 1062939682751217700) (lf 3309861) (lf 3309861))) (node (node (lf 106113677910169) (lf 9150404794865009737744) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592305) (lf 1144006672785031208) (lf 4362592305) (lf 4362592305)) (node (lf 16040911015) (lf 765699906710355976) (lf 16040911015) (lf 16040911015)) (node (lf 3473761) (lf 8781451909986754379812) (lf 3473761) (lf 3473761)))) (node (node (node (lf 92918464454791) (lf 10939219996) (lf 7674701321951836094524) (lf 92918464454791)) (node (lf 26941055131661) (lf 864774695634288664) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556295) (lf 9150449851752004452406) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 765688905688498188) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892837519) (lf 927848737836482614) (lf 13892837519) (lf 13892837519)) (node (lf 100067571941522) (lf 100062001020956) (lf 100067571941522) (lf 100067571941522)) (node (lf 1827015) (lf 9371900862525073948744) (lf 1827015) (lf 1827015)) (node (lf 140204310388927) (lf 1098966279941685268) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282224791) (lf 7084234350616960499728) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399019) (lf 864777994169171998) (lf 34638710399019) (lf 34638710399019)) (node (lf 876647) (lf 1044957720103157796) (lf 876647) (lf 876647)) (node (lf 3326257) (lf 107762877497392) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 900799095412162576) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1144006672785178664) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241449) (lf 7674593206973476683784) (lf 15638241449) (lf 15638241449)) (node (lf 3342701) (lf 9003074047650059616292) (lf 3342701) (lf 3342701)))))))
set_option maxRecDepth 524288 in
private def p35588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc381406383f2178c03145978b26165c0a283049c57010406f475d8eba20343fc862c9c5307ec05682b104ed1cbe15e872e85db14a436342b58c3602b415a827684230bb4070c2110eb5037606e800b01c137ce296819a9bb701346f98323064a376c717879983fa1e62713c6131c4b029c135472f80821cba70ad0a301bd1e6e3eb879a9c1b1d8c3ac4e098bae16723b5c3f10996100a064c0a3020e0322366c5230a15018e03182248d8b1b1427a86cc8e2f1c5c3b54dff8ef21fbe40687ee8e5b204c39647178e2e1dd41774d2d8b72440a3b7c76f0ece43823b6c10705d91cfe29f86f28e5f037c395c6eb0dc6428a391d11105e91c660fb909e8deb1c8c39f46ef8dde150437a440f87ee103a30bc0630a15167e31682ef09ab08443fb42698b7219d2133c1f700860adc104421190261dda105c5c3019f07dc105404d83ee1db4026821104d209e4133820f001a135471780cf21ea0abc15c8e151c120e0c70e44d5842207dc133820f008e376c0218dcb004a09a413c871b1c4e0fc43b685af065a387415582b91c1238ac26a80a508de09ac87e872a84cf09a42e18e2f04ce372c15b861684cf09a413c82110b7e099c7048e2b09aa167c38d8e270eda02942378e24880b00540b04269842238340fb820b041216fc0218e2b0e5e1c62108c1f704d208442028e148fff07dc874471d83ee439a134cdff1c2a07dc1348e2b057234b2134c2691c1209e46ff8e150e3a387415b8dcb014a183c3b687fe9bff1db413c8269009a38241c18e1d056e372c05282b91bfe38aa712c62f0fea1c5c3b5826a9bff382430787ffa21609aa134c2ab1c3a1c741348e148e431c843ff471d9bfe050438e4dff83ee443a3b1c8110ec51db60fb81f303ea382470a876d055634b670e831f0642376c7178799828243d23b6c1f51c2a07dc202d0eb1bb6011c0a08d2c84cf033c38c84051c5d013670681f7009a099c13c820b041216fc0218e2b0e5f0a646e54267809a07dc13385bf0416083c15c80471c3a1c7618f8dda84cf01340678e2f0e3210147048e2b0b5242cc3fa87170ed6099a38dc1f700961714107463388de18ca38cc0cf1c5e07dc1048047064e376a26ac0cf1c5e38ac70681f70c1a183c7168e09080a43cc1048e270086372c169846f21c910161558616819f38ac0fb85c30416083c01280430096011c6e58e271bb6033c30784d4819f38ac2d5846f07e218bc3fc87fd0e361c743cc872f080a054c06780a509ab4434704404d9c1a089c0268e1506120c341878269042238746ed8e2f1c1209e410282b70572099c6e58e2b0ed61db430787170e321dd43fa876509aa0bbc31783550af6168410a8e2904a637fa6e9c7f50c5d1d9e38d8766842307dc186830f1bb6084471744d588de1354713426983ee0c24186830f1c3a376c71782ab0423011c2e18210809b07dc1348ddb008e05040268d2d8422161c182461786423872136c6170c32155a133c27904ce3832026d1151c1209e41348ddb028207dc87a8e2f0642387415b82b91b9638ac052860f04da1dac3b687170e321dd43b2814103ee0c14340859905fe011c1138e0d009a0cfc7128d2b87ba0bba026c3331a5634b46ff8213009a014c0118dd3016a02c42ab856702c144561348ddb028207dc1558e1d221f43d4887511385de44463b188110ee9443e1908e2e830306041a9426984d23824875910d85560c7c70e50eb83ee43aa134c269066644342e483271c5d17260fb85c30cf60844006830284d344342e4426784ce09a46e5860f057638aa886c279063e387415b82b91b9638ac052860f04da442e3b587170eea089c706910987c60bba2e4c3270b9238ba133c0a504fe099a2e4c2271c1a07dc2e1867b0422003400880250086012c1818dcb1c4e029413f82670ed61db438b87190eca172410c8dfe8b930fc410a857b0b92174c395859d1c5a11bc30a8e2aa20f1d94882c8130ed9440e0fb8210a2030fdc02585c5081943fe0fb85b9041543f6408876aa1f71f5c39750f98ace136a87bc80d0f3143d633d8304a1e707dc02585c5041943c63fc90ef901a1d72876c625017209da875c30d064e385471790e98b8619ec182800d04211cae3958795019e054c20250e785fe0c040068587042143966e58dd3026a041c4e550e388de337a870c1f300a6085a86fc8190e9943762de86eca1b719ec34c50d986ee0d841bc8a4aa1af01442e78216a1ab02e42ab50d38caa16723d3c8090f4d434611a82291be935262b890bc9a8f351c6a4850a860f19fc0fe8343060d19f628585570cfa167436e86b2a19f42c40ed8453835e008a226c45309e6113226ac3f709aa1704207461d8c3e18742ab50cd8a56066a865c52b033943263ed85f1902a1eea2f7c5f10af617ba863c563099e06dc862c7bd101e1d12861c55f036e15e4860c743102a1f6a239c45708e542fe22e849c84bf07dc0fc825ea17b105c24d50bb9bf608e470750b98a5a067285bc1a5073e0e3a0cfc6250aad06560cf84f7032942d605b8276a167183c31650b182f206b40ed46418ade068c85646398c7219042ce50af8126113a856c3b5214d42ae855836b06b231fa855ca9521530d5453d50a782de0712852c5690ad63452851c0ab015e155a850c5970b0a427e0238210a13b0504181509b83de080a84cc04101b1) (ReplayFast.packedGroup 6 0x3cc09c81d300fa02140d684528e9b030461a45e7902a1d0c8c344d7a31230f43dd8c3b184606942af8b5f0e1230fc36a85190ade236c46e874d138e135c6198bc3186e12ac8b485e6978715cc32c8417096a1c0424a845b177a17f4339474d8daa2d7c2b791c1186e179c3a688190fb215e42518c348bcf1b542b985e718261abc5e151c18ae61964380850501ee26ba8b0c575082e12dc8b05189987a462461f86d51c5a304c1b287ba9c5b15d41e98e2ca37f0f54382411b8236092408c50bd8aea03fc85e44cf897e133a8c4d189187946f606081baa377104c21951b98a4a43e28dbc563224146d629686c6a367054c89051b18d461b1a8d7c8e711ca45328d6c5b30b39136e260856709b546ae04784bb027146a633286eea34f030462a50a78ade0f0485351a58cb61c028d1cc3501ba03042588e5ea34312c461a45e78ade468226bc5190ade179c036917d09661f643ee8819101e1d343d2843309d207141d68bb909ad4686853919f875a2ee28b8c41722e14676295808f027604e405480df008a01042258507032d1cde3c987368f6320643d84bb98ae62ee2299c5390a6606e287cc4c121f1466e25f851302a61a242b184d0a3331c2c63151978e1a31928cac4f70a121b1a8c9c6a50be61b0a897c55f0ad21a4c61c84bf0a1e44bc8648578a32317ec31d866ea25f1a14349912f1871135e3848c3e880f101c26b50f98d2643e28c7c6a706a5463607981eaa31740542358e7ca177402c12790ba9a9312d46a451898e1230ea5e1c3d10e052ede0a681b88f772f0c3dd8bb6a30f06941cf9185829606e28c1c5070a0a0d3a8a7c68f0b390d360a985630d1244821a5c34b0a120d328a1c1770a4e06625e3c5430a7a450a5e2c08f21952ed6042807d00451eee5da87bb178a1c245e391298ae61b5435783c70e05427e40a87869f1b12fc1ff84cc9bb700e406d4bc18cbe2ef23e1c8190f8613b25dec6a90d5a167226dc52709b51ed640487b4976b2ed43dd835b17892eee1e685750daa2ee632d8704976f2f0c3dd8bc50e1e2ee25a3c2fb216d2b2e19381889493428c01149af8972126a461c6a70d8d1eee3dd8bc2918317ec8bd859c8f7726bc5a387bb0d8a2b2c2af8f8d1492453c5e3856d1182230c30185fb0be6376c5dd86c7213e14948bd8bc10b3a053436b86f1072e455c1df8bb6935f2ef489481e1135d460627481889bb71a843dd86c50bae3e3452488c11186180c2fd8bbb0b3a427c8bd49af935e1eec3628f8d1492230446186030bf617cc5dd809d00d612cc84f917b0b3a131435086d70dda1a0c3358dda977b2ef45e14bbf8e9a1d3c40c88150e821ee43e781b7177e133a8b6c06b03112ef67c68a490f76230446186c50c0617ec2f98bbb213e45ec2ce86a10dae1b1c37685250cd62f042048bbd22da45fe1ff8f9aa2f718dc36c86eca13f146c2b3909f178145ae2ba83c522d6015c0ec516b8aea0f148a28e2f035a008a7c6cacb1f1a2d1c0d187bb0a5a1b1c3538bb5229e2f1c1e086c5225215b4853874d10321f648bd81e3178626bc2af916b22fb145c2598578a2f7453c5e3856d15963e345a381a30f7614b436386a7176a0f04853874d10321d042849129033205245e1855f037245e61cb83ee9f1b1eec29686c70d4e1a8436285d70a1244a40ef8199176e2ed43dd86c51182230c30185fb1776167431b86d90dda159c84e8bc108122ef417d83ff1f1945de32182e28eaf1e4c3ab51299772453c8944783901e1e0a39ec80f0e7945d635291738d421672405c80d101545c632c8494a2df15cc1e681d50aaa1c0a8b6c4ad22d7180c5dd51698af2451e8a3874ca2cf1b7436d859ca2cb01040ac801901bd458e26286db0d05458607a84969efb130426d43e187c23df28afc4c109ad1f863f187e0a29f1eec351914f0d8d45760a082fea2b706941cd81b8a29f143429685250a52453a8acd10b0e75455e0d1816721d207128a7cbc317822eec524909f8ad2156c25f8acb177a053425683ff099e432484f409f8ae60f548a7409d813a002404f511b8bf6446a8a6c6a30ae645323ddc7bb178e1a8c2b988c11186453634686910daa45328aac14d224312fc890475585f61d5485b87e30f19454e35191518ae6453e36a8702a29b1c048a5c64d0ca616728a4c52d0331451e40c87d8a28b15d41e2914382fe075288cc52d223145060d780e903a51eee3dd8acaa27f1a9c89ec5290c061b2a5dfc4650a75205e40c88168f771a4c5e08563097e15b43428bc30a1e2efc0a98bbd09a21eec40a87db0af2127c2568bbb2277180c33a4bbf82a61a443468563097e15b434288c11186143c26887bb102a1f6c2bc849f0c6e44545de85f309462efc8698672a27315bc1d881ab038944de060806b1b8144d621a91338f7644c640a87a2a25f054c268512d85f60e3a88fc52d223d44ae0a981b88f7b203c3de5129978e1c345e15127902a206a892c7bb102a1cea891c7bb102a1d3a890c4d10f7a203c3a281b8a23f077c0b98198a23b1754380511b8d4615cc2f9859d0dba1934380511982ee066288bc5730daa1a8c38086530c9a1b1c88ac68d0d221672887c7e30ea9443686081b8a21720543a150eb83461904874c1b921cf1d3440c8740a1cb1494363509f8a3615e2717c1af03a9080e01b82028bc7178c2f0850a9c5b)) (q (ReplayFast.packedGroup 6 0x44d42675233877e46fa918c045081948be05480daa45b18143625125a24a13423d7c4750f5e1d1a915c01502b148a63818701075a190c0e48489244f1ed43a952258082035a8fbc3cf23ed488e85180da886713b43d38432a443167490fc45b0c9e125290ec7c70fd9486e00c8158886b10d4899d133099948665de8700892718742498460a42f464c8eed1a50de11f362f487cd0fd945860488607027604e42268045186f02a406f44d794ba127c26b8c3b186a12b42518c33186e024430391dd089a148c8b0813b008a103c2de8674a2c3297461d8c35095a30cc24f84d70122181c22684a3186e079c8b080f508ba04d402280dea42b059c0d181c2a4271b8c2ab521187fe133c238920f8f5e1efa077c56107fe03bc267515582f2008a86bd0d70d26159c8aa50d78d26435a906c3bf0389482e2e0840ca41317c43d2873d218f13440c4868509d2431a108c2112135481e29b8486828f05e40a35205a1de426a901c6290ddd0e1e1c38790a4031b5438251ff8be2466a8fec5b7081944968928188a3f704940438806a3f3086417251f784320d4a0c0c21f030147d605680dea3e7188413b51e78096171488151df8cb2472636a8700a3674764380517d88ae12128b8c25306a145ae36a91c0a2af157c8f751558a4a1b148af8f7d0c02308a86bc6090d89297652e8c3aa1a314143654c238092103252ecae321a229748f787db2216308a869c56722bd43462af8c3a9847461c61150cf84320d2a863d1e70865430e2948609089e14143644e25a34a1c024d7c6290cdd204e40986729183105c22444d789ae2b8a413c03b007e1362412c5f3118120662b591de902b149c8e448138c2a434a408c5632365203e0bf916a901b15bc8ab48098ac64552403c575219d201625f90c6900315a4861430780320c1a3fbc4b522e11fce2b889ae8fd315a48be42038b62080a3f3c1f11c491f8e11990d08f2708ec86b41c78ade071a109c1f10425085e0f88216842b07c410a426b83e609aa137c1f304dd10061f8840088070fc420144878ad6121a268c4bf09a1133625f84cc839715bc0e541c38ade070a0e4c56f03911bf62b686fc891715ac24544858ad61212244c56b09111e3e3c9878e8f931f8c3e4479f8fc61e7a3a4c7e30e911c9640687248f9b204c3e6479790261e5a3adc8130eb51f1e40987f68f5f20243d7477390121dca3d4c80f0f511e0640787808f8b20543e247ab902a1eaa3c8c8190f8d1e1640c878488b31e4422c44158f2210523ebc791104d1f563c888068fa71e443f9479d8f221e72399c7d70e651c9e3eb87268fa320144124581902216023e7c81110011cc640887308b031f9c2c047cd8fd2160229dc7d50a751f2e3e8853a8f931f4c29d47c78f9a14ea3e2c7cf0a7513b63e484ec8f531f1c276479f8f9613b238fc7c509d911663d48458882b1e7c20a40078e3e001a8f8c16f038b15bc0e251ef8a3615e62b48578a3db006418251eb82e60752856c56f2159101e2b38406a23b15cc88e51c38a5a470a85ec4b521792ee636a8bb89c5f15d4717515d83fa4572713c1f31c4d436e2e190daa1eb07f487a50bf8ae242fa107c1f7041d10261fb84088d07131434150b583f642d20a3c4c7028d08360fb820c841307dc104422583f2089226fc4c109bd136626084d889bb130426e446187f61182205c3f7081510361fb840c892f15c424b442187f2108213bc1fb04ed12662b88498892b15c424a449b8ae2126a24ec57109391c062b987008e0b15cc382430583fa0c12181c1fd06050bfe0fe82fe860307f4180509d83fa42728f4c177217107662ba81d883a715d40e941d58aea07520ebc57503ad1c0e2b987028e0f15cc38351638d52458a15ac1fb056943b60fd90eca16315d485851e78bca1b128f2c6c70d8a464c35088c083b715d40ed51e3875a46fa8f0c4190a15477e0e18537090d477620b84b708a1476e01c8094880f130434b8406a23b1ab488e51d98d2e1a3c8a551d78daa38b28eac17f0a15474e31b8bbca3a3175c30551cf8ae2105c28551cd9b9239f411d8eaca397427c3a7409f8d46027a8e4c199033a05545da51418aea45028e3c6850d8944c62098473085e44c43d551c582ee066a077d133085903a607480ef004546fe2b78167038946ee25391baa35305240cc51a58db21b5c2ce47a5901e1e928cfd1a90d891e1e36a86a30f0d46662ce91150d421b0a8b4c63b22d1465e26b83690f751d2e3c9874aa2d318dc2ce50bd8cba42f2893d127232e3182893c70f2331448636a919ea22f1b543c34c13894231425afc6d50ae6196c8df47878ae6469226bc7bb09ae0dbc52e474d8ac614448904743a24e1e1a26bc4d711b623743a6874318751d3629691168e87157c26b852d1846069461f8743138e45a45af8c131866180c25d808f08a214141cf874d0d861a143498c390a1e4482609c55f0a5a069428b875518261a9c36386850d2630e41cf874d22411d561df86d1034a1d5485347438abe14b461181a50e8630cc301839f0e9a06e43a088190f0a43e460991c38d4e1b2a87cc6d1077a2d1a3a6c14902a643e461c47438abe15a461181a522fa1f6c40a8743073e1d340dd51a3a346271a8c4c0c11cbd45a629688db11ba07740b9857501e6074c0d681af176a065c71581329787077403ec1730aea) (q (ReplayFast.packedGroup 6 0x1bc4118b62a54f1a9c0a68563254e0f140bf834f06de1eec30286c50d0a1ffc892806704c54a9e353913d029a158c91d868509a24b2c2f88b61247f1f6c2bc84ad16c548ee362860506de1eea034c06924130d6460e473b89620304400425f8e122742034c4d700d21c249604069829a158c91d81e100d205a491f92090e761a1426885f10fb615e42588c1680d305342b192a724121cec34284d1224a17c403380690fb61eec2bc8605093e12c412f86730cea09842ef861511c6445239dc6c50c0a180c39d87baa54f0d644e1523ba4761a14965929d86b22d6a91dc14d0d8a179430286030f760d8c60a806f182e208e25691348e73431c0a6920f0ac6135c39c88232252318c632923b03c2274c34484d10be24a663ed92a6a4772db434492ca9047208c60e836718c1208e411923b02d22d7c610523b8ac6053494c929d09a244943e085f10e961f6c95d8579079a044c91d83e6a53b4a6494e83cd25754a7696485630daa1c1432c83e7257a4a742bc529983c24afa411c1e5020648fc4118b6b06ce2d6a411d2cb10461a2460f48238ac6208c2bc81a3029a4aec5dc9299075a133c89181c4a533068c0a6856317720eb40e2874f221606dc1b3846918a5208e0d187d9257a437c94c473989ae431c907814d0ac61ad496992b722521a9c89e8c4b2412274c0f092d102ce4b2c388868510461b1439686050e724b3a969c8eb11d24ac463152b789ae4b4c95a92b6a5a7135c863920f0d6a05340f28103247e4b4496587110d0a208c362872d0c0a180c3dd8739031201bc39dc36318291ce60d185630e721cec39e90df221617c43ee81c3036e133c2bc80a3006211a406552d196da227c45092b0a59f4b3c3dd520980d61fa42599208a59f01bc0c452cd8a52180c22452cb834605342b184d110121ee41cb90df23c7478c1f352c98d123192963c7910e81480e3429202a423144490852c587964542961c1c522461342960c359183d4af63ed910b029a158c1cb81b9034a4af295fc9c306ce274295ecc2f06ce304295dcc6506ce308295cc5b30ddd4ade1ac8c20a56b0f348a952b381fe1272931d2270915431e26b8aed256644a457890c70e122bba863d2b315da2bac2ad8a23241e1a9c89e8ae5256a498c259806b0fd21f6c3ee85f10f4a1cf40a790c6a56b4acc8948af114462bac5768ae10d4e44f4572920f2466437c3ec9295095a2b9a959ca2306b22b7a958c6d5229a1a8c8a9870107ca467a956d2ad14d54abe1e183e6a4131f6c90487dca55b1c2453452ab8e123172954c70918614a9e94a92a589624a8e62a870918a54a86577870915e14a7e25884b318814a7625884ab18994a6e1fd8556a53307141d683e6a52f196462152958ab615e2949c65909294a462ad925b24714a3e1ff9084a51b17548b3528b8442008a944c7030e0e46c436586dd0db617542da859ca50f010c88152858432096a20ac06704b1001e20a8006a507086c12c52818b7618542ce527b84320982330c0e50cc2122293cc6090d9549960728118a46706ac9195263931a078455d523f82d2059c4e181e116b5483e9078a650a36316a907c5150a1e299a8b0c79d0ec120162888804987f3df48af86ed02ae49d2402c3ff02a6201261ec1a3214d30ee0d181c495c7108428549c7899a483c23b48dd8ac211cc90784cc91b748fc0e144d789ae236c46e8c3b138e159c9318c3d0e1230fc36a927909ae271c46e88db24f62b8c8cb8c3b24c630f43848c3f24fe055c36a85670a4e49948af91d324ea1c043339160a4ff1b542b385271efa47646198700a4f7271c61d84d711b623742b39263187a1c2461f86d524f2135c93d818f138e055c61d8ae3232e159c293926522be18ec93a871924fb181c131527b9876237446d84d7138e498c61e8709187e1b542b385271efa49e68ec870123a60eac37952778fb215e2764c0e51d9149d631d840ca4c7159c3499262a4e705dc0ce5271882e1252937d141102949b60bb90cca4d7068c0dc52698cb21c028e9c63b23a530e622b8790986b01142054c338a1206624e3c9c7186630ec61c855b0a1e30d425683ff0af21f6c2f884cf02a62b8a933c5f102a61342932c4d711b6237437686d5187e1c2461e92638a5a4792930c0e5038d45f6209917ca4bf14b492ec6050d9503f60ed80f981f203f40114dd38b02374a92dd1470af149660468194a4af1b54929c6a30e01493e046819c9d73030475c51a389e6141c0cd445988b2001a897c6010b39271e61d8c390ab6143c57191970c0e493c9298149225e30f461a9161093e12ec2bc89c701ba1f6c0608e610be21aec268516195c645848d1525389ae024c0ca524f95c6465c30384d7012630ec61c855b0a1e44bc61e924f24a630d492b89c7096215e48ffd1ff0fb5495e30384bb089a098c02492558b8a103a929c4d724a3024c866524f8a56141c0b98451097607a2897c60709ae024c29586c5227a1414897849f08a149362588578a49714043678556a49314240ce47df8f6a1f7a923c1730339490e92184d0a48b133c921c5f124831f6c2bc523f89d2121a91ec4a322f948ee1cb81bea4730eec0d591f0a46f1a8418046618a6e070a32fc6610cbe445252ec05b04b5135e61d84d714b948d636a91a18d5e0f4438143d387a6075226bc4d72342271a89ac3ff0ac2) (ReplayFast.packedGroup 6 0x37aa9b8cfd105363a729b7c00d01b1408681090371fd209ec8295021a04209f41478fb8a0433f2c14190209d333a647f48ead0522414a74cd36f1d320a3c73a536f85360a547e5536d8cb212f433a51518076026a5e0d1510daa2f029b5c22f046a3f0a9b4c01d0022037a4e2c9c515c203046135367831e02529b2c5bf0419490e2879242a6c7077c0ea41638a1e058a9b0c39f10214d7e9af80c7017e279a9afc99101862c1a4ecc0c7017e27629aec043041110c6218874ea6b72c3405f89eca6b318847145357820e045492d81c2a6ab428c91250dd8ace1a5c86e915ea6a741741c4904aa6a343040dd534fa21649027ffcfbf1ffe0a047e8534d9cf63ffc14c8fd0a69743b43109349a16a155a9a3c23b1f414d1658682fb16013d6e1858f5aa6834d049a2904704f63f729a2c281050e3f029a1c01902c14d06816901905263eba99fd0a32366035a99ed33d1fc20c9c782533d864a0c8c79e50758d7a1ae483a5339a67239b413d8e8ea677144c1a65339850a09fc7e053379d02406499ac2911f5d4cce2df80cea66301040b0532f8aca031c0de41bf985a02fc4f541b5836a14d40df532d8bae1aca995c5670c761a5c376532989124c9e2988578a64b3acc35b8eaca6470114990c0a901b14c7e05680d8a63b12f433a84910cdd4c6e02384dea633011c02584d888a747642298670a62f1bcc22986f0a0cf419c3ed53158bee195c3395313a2be3df40248158a6231174011530f89361264283855303b54c362918450a367010402284d881d34bdc07444538daa474c8d940e981d205f697b81d903ae05f422940f181d603c4011530b810e01fc0114a638086298a984c70317832f043825307896a196433947ad87fe104c2ad87aca60b181c3395303827204cc25d8c34a60313dc283844ea5ff0a4c7d952fd8e1228da97dc5930d314b2604892c8a5f3472c1c752f7835a05e40ea5161a2c2100297ac4bb0275051e0d68146a5e7143c2af874f21be442c2f887d9036e133c2348578a407143c2b184b1018215e440087db0a6e1eac2f8847524061342978c291053e3cba977c5eb00ea4bb639387f0a40b0bdc2d692050ef14bae3848cc2a5d306b42ab52e7815a4b9601c80d8a5c7115c24452e199324b7e3848c9ca5bb18fc379515582fa455296dc0f303ad4b660b4816715794b5e1e492d581e6076246ec65b0cdd1eb623988dd0f5a1e9435b842c886715ac2098432a5a7068c8df52d18c7e1bba967c4610aad498e93181ca938f15841ff89c6a5974ae474e828520494b2630384bb08994b0631f82c6a5774aec96492c120360a6c73f52c984f60a441478e82a5830a0c1428e90a5774aec7e18e6b05123eb295dd2bb1cd20a547d852bf84f60a4c1479038a57b0a0c1439054a57709fc13e8e6ea57309ec1488e8ca56f416474e828920494ac602392ab8b86440a221c51908854a9e6618709198d4a6631f82c0a523291c933c709148548fe53c870914f947fe024840e8a4305bc0b48a448887144c2908aac886f110c21b850a8bb317642eb850aa20b441424b51818ab613428b9caaf0a36346a882c2db0929431e71891a4a0cf1eac23a4e318b6a4ae26e7c63f01b5298e2df82bb2205298607a81d294bf0ffc26749cd9e6a132c8334979a20a1dda411ce311b9e044476247a78a32200223bc55f034649ac14a81b680d3135c863806914ca316c23b8b6703c227343d3912918be4aac2af86a7227a31143f487db2216461c61547a786b2306a23bcc5b14ca0d6460d912918be157c0a58c2b077e0e7c4064431a21606ea034d0c70ac612fc26b920f00d2299c2b4843114b244a45358477072e296c0d286d102a606e43a0874522161e443de87db099e15e42318a6088ef483c533843114b244a4535856308ee1a143d381e112f2054c26885f10fb61fa43848a5f227e29a23d3c4770d0a483c51d81a310220e7c52d4477a41e299c2188a59225229ac2b186ef0c5218ec31b8a610f4e1f6c3d58a6303c225e406e84b1018211dc23a83ff0a6e115c52f88231001298e2b1920f14ce10c452c912914d61bbc31d863714c21e9c3ed85f122161f642b484bf1476068c0a984cf036e11943c886d114b510c62b1843114d6298c1cb8a5b034a43e40a98c5383722efe3a4878c94c710c45358a630d0a2efc61e8a3b03c225e42b1815309a217c43ed8579096229825dfc6850ac6499c3a74a63886229ac2b186ef0c5218ec31b8a610f4e1f643ed90df22161eac61e8a3b03c225e406e84b1018211dc23a83ff0a6e115c52f81b71047298c26584b51d791e9e42b88550af21c242568a6914be1ce629482ed232645ca218c85510ae4ac453486d514c24b148e984310cb2298c25191ff252910c638283cd147619c452d849f2521058e8a3929480d3483c86384d70e7201a40b184310deb0dcc6304431829a483c2b186a7227a311c218868509a21f043a59187185910c636285e50c0a1eec0378c5107fe133c3df87c10f4e1bd48c0843082c7483c4118bbf03c21c2437b856313a230bc8c3910b253105760b1800d02b92efe41187090ada05342b184bf16d630bc62981a30da22efc9194823829a158c353913d254e05940b3882303c20f141a7836f0f7618140c086c521ea1ffc006809704c5208e5b088230d0a13442f8923e90471b142f286050f76)))) (q (q (ReplayFast.packedGroup 6 0x17f490c4a5d94ba098aa32d129142d518e1e383e694bb297404b536da6da19ba138c2e504e20b8aa30d1d30de542fe25a90bea8bf118c3c851ff8b7a47fa076c41701d9517602d8098a5f7161497d53cd876a0ec463a5309a79a4c245c4545b8bee17fc8b354599f9a4af4811545784ee1614881509787f2130c2854b21a12e128c5905097894212b459a4fff9ffe425c149827b2081425e8318287204940fe8309097050240faa2ace9d09963902a28c5850b16182aa27c4ef09fa0662619c4f5186501960ba8064a88f392c71e82931c814f160fe81f906a14df6047944f288d4c261d8937ca26712fc2b087c4885b223c448802280f721f443d802280f344cc216400180f2000403d50bf8cba49c207dc0fb217d228e45188a50045437636a8703261213d486e539982fe0f3c0ec4a5f8ac2297a9bec3af07662df29b3c235273127169af89c4a37b15948de40b58a7e02d289ac511226903be28880ee876f0edc9e2536380764d9a921c55b2485368e1938da2a57b09ec95e5173888645ca935c55f24d54c462b99450a5af05cc9b15245815a4df23fbc1e125ad0f4e0bf83d2840715cc3fb41ef83de080a366c14f0a36156c26887b921be46fa24dc50f0ab64912203c523080d107624d8499083a4c42249c4c10d9912162538413090902d605a8492a8a707740b9819d22822ed2a28c4c307f214b4351850a87c30f6c1f0544f8b1e16246fd860aa89b031c420544ba67a0c2c78a54498aaa1bcaa1ec86d286f1c244384dfb897650f23f1cdfb286e1f8c7d4823f1c01511e1fb83f90a56113aa22c60504c1510e1d483eea8831d2c0de50af8a560fdc1fc8607215d4b0e2b192c2a87f15cc26183f9285f1abca175261877e498249ec49f259a24f425184ad127d24f64a484a71279419e2ae84a308ae419c94a543d87ee0fe4225c08f0a56112aa1dc4b9252550e6a1c870f0e1a25c2a1cc9370e1224ea949c3fb07f24a4aa1bcdfb1c1e3f2c116900aa59b0fdc1fc92cca86b156c9a89294a86713d426c54318a5a130c1fc86a7285f05dc285542d82e64522a15c39f034a06e2a14d1572182461aa13c14f029622424e6c321061e27320b1c16303894b0e0a981a32585508e1d29422a84b0fdc9c3542382a6158c87554218a5a46c2835d06b06160c247f6506b9fbe0c74835541f87962ee222ec92907fe24ba076c0ed08ba125a460c4b5118144be32185e50cdd17e62fc912e90131454404541d87820efc60853f1831e4fc26bcd41d1af236541478d6c9af309f46bc541d9b3e35c41418d8e9b730ad41714da59b725074147829d1b4950766b882971b05506e02294198b7a103aa0bc4af19a9505603f9282a827195c328859ca82324ec4998709126d503e10c8350a81b33bc675870919d9502e4f783bb13c150266588cad280f1c2465754058a8e1bcaa01c2d704c15006313859ca72f014c9cb479383e21e4a9ffc05b01294ff60fd82770b2a008a6bcc27b1af14d96386895a9b7336e46cf82931af136ee02193649acf2adc3868ab29ac716e4021820c9a8f35846b382931ac513fe6be84ff0a02140c2788dbb1a8d4fe69fc8d411a8a0a3c69d53f9a7f235c414a8d78a7f7090414887baa7f30a4414d8d9ea7ef1c3460547ad835646fa28ec51d0f594fce2dc93f2a7eb063c0f353f384ae00f410653d984aa4f626ddc29f1b75029613f80a4a7e315d409581e4a7df2bf458483bd167d4fb62ef82249a534fb46b882431a514fb6124823d1a4d4fae2228098a7d31c2463853e795fe4f963848b02a7c70b241f353e18e122cc29efc99d27bb267c384899aa7b7151c2a286510c4d2c7658c8b1b0e122c72945c5db044909c6138928a9a9f03946a753cb8ae615d49e593db278a4efe9df8b90a7b74f2c2b9857516e232046c6c3bf18cd35a66b48d71045636326b4c231047a35a29ecc5db27af016c11253d58c1e09aa9e9c5470a7a4b729e8c04f00e94e8e0988672824b02cc09243878e122b62092c5710aea0b2c12c812527450e161c28386a79f145c66953cb8aea4f2c9e6c3b9076e0ecc5b753cb8ae615d49e58c7507622df29e5c5730aea0ebc1da8b88a7932b643868adca78f0efc5f653c587820ef45bf53c3936626f438689c0a78301449d953bf877632c29dec0a704d54eee2e585eaa773014c9d953b7877a0efc5a453b580a6085a9d9c5d3042d4ec602985cf042d4ebe2bd857f0b3d4eb60d1855f036d4eae3ec92958a1e4a529d4c70d16a94e9e5f48be509462f8a9d2c5eb0fa71f4c3b453a380ae04024dcc9b9094626da9d0c52d0d95368e18f83231fdd35fe6bf8da3048a35c26bfc23d049635fa9cdc02b21350296052939aa73f00bc84d539d887e44029cdc61305e225e4135539980a6173c9cbc2f12222085a9cac57b0afe18ba9c9c07527231e7439452db8792078496d538f8cf60c0a9c6c039023e4c829c5c323061a3f029c4c323061a3f729c3c5250ace1a4c8af53858caa106c24a5265894a49924e3c511138d02c609f80b10045451e27184e90af2451c0e253838a4e02140ab8196a7033a447e1829f20a94dfe01f85b7088210329bec2ad26f7010c06f5379855e4cca9bbc35706b229529bac567081d4dce007801b01bd4d1e2de85c10ddd1eb625687ac9bf737ec1208235049a379a6fdd347048e08bc6fd5347a68e) (ReplayFast.packedGroup 6 0x546220cc419089d036e00e801101b5561622d849ca88351043e05583827e06c2ac0c55b0aba157c595557f8946490aabec1fb03ee4a62abdc3cb07d94d3e28c855f269e49aaaafc1e328855576aae955ea72316942148001272210028b7c1df02e61a8c8b755798a5a55de0ce819900ae00ec0585575807a55ce2dc820eaae30f24ab7c1df07d955b692c808d0e320962ab5c3c907d955a626384c102c1484e3759212aacf3df4ab2c67b0601072e0d5816f0776072a8a7c5672656453c37655378b4a1e4c20087970ec94e068cd81530f821d2c0da5307a70254da470d30704ed188e311827691bf237c7f0831d20d9237e184830b1fdd170627a850511be180c46084b508a21b14207c03f0b821a4c20748df8d4e237c4708c152a5a18dc327866f0c0a558e1ab87baaa5b1a94350859d222a54b2ab0c65924ad032e155954d060a0064a2b40a388de028c065555f9eaa092c7ae4a6986de0dc45345381aabe4e0414782911d5d4e06aaf8e9b05364e02aafc29d053e0a4c7485537aabe54dc73582a1270154de14b9536aabf3f3473b82951fd5557611e82451f05178e2f18ae2aab70f641b690aaaab3504c33755578296203246dc7b121be236aaaac56b0aba30e2aa9c5670daa1bb2aa8c13f02b1141e28381d2aa9f12aca9e848b0a6b1f6429a554d801a002c15582770b260c12aa5c2af28dd55260a983a71c894d860d29360aa8f1a8c92f50cb8e1e135a407c1df02ee432c045880eaa8b0534406551b83560ec40e353cd91ee4ca60bb86a727891d4e30191c28a6b07240e384e52a35138e3d890df0a69122e3a993290f6a138c2455309a79a4c2205ac553016946062879180a64f143c99354ab897652aa52fc51114bd4cfe260933e987f159c61f44358a2210d2892c515224944c62509130a58b1a8c9625261843251e2243c3bf035603942559261228e121aaa0c51709660394aa055438a4a550a93dc3c3250a49ec0c0803d012d550e34988c2a1a313cc8685229985e48cc63244898e060eb407284ab0912139427192290a6e498aaa0c413090d54fe2fd86c8aa7b12ac903553b829e490aa9cc6030d89206625580e50a2e1fa420987d9090e1ec440c5537853239baa9ac5b90e3154ce10e8260aa63504c3384edb9c72044476d50c380ce430aa97c0f1026954b62fd86c4a40f1ec486f80e509d307240e384e9240d54a60499528896f0dcc1ad8a6e81db12dc07655278bfa549aa95c043299154a629593010335549e2fa859ca537130c94d5525831e0982a91c177281d548604091c4aa3f131434c53278ab61332032c21b00c919863cb87ec8a6b039433084e90915121e3a990df0f6a1f64993848689131c043818643075a4ca40e385350a6e15e43ef8488aa3b12ac2ae85790fb2437c3d89518a49b1574926551b8a6a15e21e3c6af078e1c1aa8cc45711b7039446d55178f621f648f753298ea6437c3da87d92651545609786748837106c3f95513882e5382a88c6d529694cbe1d3932ea3e3068c8f8550f872e49aa8ecc6d5265647648b1914aa49313d4924550d8742135aa85c14d09a153a605d94e8aa1332ac1dd8c7aaa0f003c00f8158aa0b0b6413055038742535aa80c7a90fb953fe7be84df0a464402a7ec643296953ee1b98371149d53e62c38304a9ef2fa43848beca9eb011c0b054f3853e3e12a78c26104b217fc88154ef843252723eac7d50ed153b626c920b1ef953ae023820890071f1c4015495a92a2a0aa74c1330276038c24f8486a9cf18fc1d553cd87724f32a72c23327810f6e1ed83dd1ef5538e86f913887c30f847c954e181ee19743f9442f8826128421754df80be0892a6ec5bd0b76457aa55c50509ea181ca5554db878e0fb2a6cc61b2169334e2568cd2a397472c1c854d78aca031c0dd54d583564982a69c0bf03751efe1ff87bf22fb12848be47b78c861edaa66c1492285123e247850aa5c712ec33a47b7a5c61d2c3db4d8d878236323dfc7bf299953461ff94cca99f0d6c4eb54cd8a26158426654cb8d624782913c0e508ae489aa64c2ad28d9531e413819aa98b16f4204525182ee4942a61c30f071d52f632e8498a44f072491394bca983189423054bfa10a11bc75554bd894a121aa5dc65d0839047639a811ca95b4694a5654b98d1e1a0aa5bc21904b152d63578700a967038c16e54b188ae44caa30c6d528c2445aa57c6971ef952b637986f10d1e18e2a55c09108a11efe3da87bea95352a465683b9199552a61d883bf19e5529e0219468a94b0dcc54954a38bc60892a50c58f0b321acc84b549f8592096aa4ec35306961aac182549b9e920c8c7fa52f5811e4bd2a4cc43f087a098c92ac04b24a9525e2058409220200fc2db8262a92b0ffc5425493a68e1022a48c047041d523e023946ea91b16cc131548b82820c12a44d23917a5521e8768556a90b186c13b548383ee07ec15f548189ea13dc1a851fd887a47f2246c48d0aad51fe2df820ea8fb13d427b834ea817502c1df83c113a951ee1b9837114a551e61a5835302f60c12a3bc5c1008a103aa3ad3891e220d0e1858f3886830d0c1a0850aa8e713c42ab54718b7616f426f546f8b7e440aa36c0ad01b551ae3de87caa8d3170c10752198cb24862a33c65d01ee1262249c571082e124a983c0b305c926be2f289aea433080c983855108b6)) (q (ReplayFast.packedGroup 6 0x3ddc94385b91ee61aec2f787ed0f2e00d477880291bbe0244ad94035806a1daa394cf691ea6171613c91e688071fb43cb802880033da47a9862904f256aca748043041209e47b48f530c5256aca74804325563ddc2d48ec31bbe089c00087190b7217147b98f71085200a43cd87f10d7617ba014c02d0852100c2648161003238aa000cf691ea63b0c6ef8ef1000244047b840018052089c13c8f691ea618a4ad594e9008634b43ce8729030e00042148f731ec716e49434d2d805209e47b48f530c5256aca74804325563ddc2d4876b085234b47b94ec39ed23d4c3148279007a4fcc7b985a12b5653a49558f772b7e089c1288f630b9e1aec2f487eb0ec64ed476195c1823e48baadfc2792b7b00f410454c385fa16727b4c293050e3da203bc5cf00a7014ca61400180ee00040278103245e3b0aaddc2790b864a1cadcd5ab29d13e762e794c29ccf00fc93a47d38fa617b2732c6b91cbf397c05f80c3165d398635c86bd1f39397613c95b32b6a56dcadd8e530b7e56e438c804b007a397413f8ef11ee2377c08886e71eee132cade88449cbf2834063899c9cbb56d4adb95bb2b6639743738e669cbb56d4adb8e532b7656e401e8dc10096397413c95b30b7e1c6471d84cb2666089cadf8845022e397c333866b1cca39842e586b70cc156fe34295bd8dd64b72729d5bd1ca609ec72855bd852209fc7a955bbab760a5413f8f6cab77396413e8e52ab7309e4a3795b2ab6f56d4ad98f691caa0a247bd86eb1caa0a147aa82891ef61b9c13c85bf0e323bcca378f8725ba012c7bf84cb108a02fc0618b2aab6b09e406e55b384f256ac06e94e8ab5756ac14c828d1ed156ae7ba827f1f0953a672a8e630502394a85cc08d2171343e3878d0e8f6703e440344e98f661d3c27453f7a7ee303a93cc5290d4e49e298dd5ab14bd4b76025931a9c5b0ea496e43d387a61554716539981e64e62239c41308ae53a423955b18152373aad7c14d099d56b63498525236156ae3dc87b122f9542e2b1950aaa330304a8c873524c956a600980d8836f158c0a681b6ab4f1824acb55a58a5246c2901c0c1036a0e5c90155a38ace155a7cdd0df187530d621183ff095e397c61a8f9a96cb1b148da85e516c956862969452ab3f054c8c0558982e607748a0958917694a261e5852d2511567614c8e20ab37187c23051cf8a52473aaccc1712291478e0d191e2ab2f14a422854918b865242ac9c50b08760672ac8c1fd03f20d2aabcc5d30c26564a3f3c76321fa43842bf87e6a987085c3e985e8a69312b494a529d81f20b3c97b50cba62224ea5b2cc3324920524033913496c32ef488b48a1a1da186c9a4489f9142227c94e84d721962dac3868b6d0d464724321914d05da477c5b18b6116ca45f425687b10fb2455a865d0cb253b157c28d929d06e60eb45b58b5d034a461c1cf87410f0a0d645ad91292a862db45b386d12986204294ec3d9030a4a74ab7c06907d94a76ab78b6b0d264a72ab7c70917722db294ec52511864a72a71c105031102ae05580d8876b0ed41d88c72a8cb0c2c83c542f9caa04146f040738f3a1ca403954218ae650ba95ed2bd1ea94b0e1468faca57b3da41428e5480bb10e402e8420891b07e40fd82e083a30744246527b8d4e497a3efd17d0a2e15743ef5263a4c64afc95e901aa4c73f0c7f582811f6144ae28a81672aae446e19092c29fa714942b39216942f090c11b8fa4942b0c3c1928fd2942712bc1ff84348953104c25480e524c5284627294e30e8128262b1912a94030e942af90ea8cc300a42d184290996100c33085ec93ef2f6c5ee870f17a927a6353834e93b744648f4803b02c126661e583e693030f0cab74847aaf20762422c84513ee211c4cc913f0786260435381770a5a46d492f89bb86a60d3c87a87990442003404c819a930321144fb898113b60dbc4dd49dba27e1a9c302927a93530ea41f34999908e2854509884513ee1c24a324847933226a44238a15142621144fb8bbb0e12285a423c847133226a40b9884513ee077c2969149033a00ec0b083c925ed26664ed89e9077605bc0d5884713320d6c0e28a150e9e508484f90f9142d211e4ed83591301211688d8a13108e2114386870f142e285435191c923be45343218a1105da28242518a010a2e45f43efc7df0af1446e509855f13311b6e88d86db24a55086a108847108a4532413c82729d946362d986c487c305fc0eac1d5231a076a1edc3db07c1543617787790ece4ee2a38c39b2a191dbe3b787e6a8031a8c38353bda8e2137c7be85232461153626184c50a961534a004f6f8c1e4ef268cc467084e100218dc31706363d821bec3831f260df41c48f6c9a2f3464674870f1a2d0e0e1be83831edd505e031822500c2142a220c4412b2141b6a0b89f88657004c005809886530abc9f943159ef608a47b34311862a0ca4836832b06223cf218ac3152b2e3fbc18d8fd2ab2f0c4c1968fe0862b3c1478383151e2941b61948f3506323d12194c32f06520c5c8365595948e1c245224f418026002c04a4033ab2a00cc01b8f40ab2b3c1c01a8fe49c4f029c713877181ce1ccc3b85593842e0014135555f8aaa076a712c659177a38928cec1e32abe4672ac8c5b70c15563e2ae84b123dd563632e8670ab1705cc0ce94532b13049cac3c1ad03a554663d890df0346) (q (ReplayFast.packedGroup 6 0x1e0e19e865f224e135c3a190e1072e157493887f107d21c2461781a5237a1d0488590df0f0a1f6c87c87e90af2304c62484e5101e483437a47438cbe449c26b83ef067a1e0c32f912709ae0fa40ef90e10dea1d0c3e9c1a3018230f43a7910b275a0c7c8de4783867a157432f912709ae0fa463285190f063ddc47481df0fa615e2474c65f224e0fbc26b47838cbe449c95784d68e874abc60947298d3e1b4487c87430df90cf619e8c6113021ca219ec65f18c6260460e88eb11d223b45768c5b1ee230b20e5c6d1077a1a7c5a3909f10361bf43c6910f0f121e0c17d816f03960cf41ab93b8939f497c302952d0c6e194433749818cbe0fa46088aed07d226045b483c302ee197c63181a3255e0e5c1f68c2d03c61b441df89cf18821e3440f90b707220be4132834f0d361bf432182e301c6071c3a7910b183d31060d18749183f46f46284c1189ae449c8e18605262d2dae078827505c129ae33d909c94cb0f0c1f6453581ca5504a9e853494b71a942f986ca94b31a94350885691af235c7e482311f4d235e115823d2011215e33a92810ce521562e0913c8fa7197c5b687d921be48e46184727a2b206221f4c65f07d2135c8938727241e1f4c62d8aed232e48b4342936118591f4e1f484d70cbe1c341b58a6a8e4f197c893938707ee1c9c38688f111d91c9e32f9127270e0fdc47488ec8deb197c6ef8b6a87d30f6437a806907d2197c13683591ea509b62b384c1270e1a4c8dc86c521ca0fdc2db80492a0e140435286a12aa216748d2826c8deb0fbc1cb83e90cbe1bd4535885710aa3d4c5118a5b11da069487c8f6914c91bd61ac83e884bf097c4e943e987d2235c46a865f1eee1bd44768c1b14b2146c56f8c11226a4d821f4c6f507d21c9c3e98aba8e4f0f641e287272add299e182834e8e4f0f1432f95431ea643844e88727188127460f083ec8e4f550c393489f93a612cc62547278abe4a8c7618e1513a11bd61f48c1d16d21c9c53395430de91c9e1e283d92add0fa63938c1d07b2227caa1806914ce316c32f8c63185a0efc1f48397188e2bb244fc6f514cd1c9e32f889f0e4e307c5358c5f2a860dcc6324c1f8e4e197c3848c1f1ea64abc1cb92a1185e157c1df9556983f550c5328c2b035648cc3a7910b255e0e5c575855f23090fa61e183e88e4f197c60f8f53255e156c1cb92a10e4e068c0dc88090e821ae486f9228983f4abc1cb8c1f0e4e315c8c091358d0a48ea62bc7b90f82437c3a5926b15e248cc5704c4d895a44d260fc50f14d6296c51186d103560efc50493610e820c3c3c290b6913f197c7bb88d511ae23b444f8c1a91db159c292869323c9227e52c8c21283a0f64264855b00d22b7c8bc95448fa7227c51d477183c60fba32fd4db0cb6197a393c4c90fa5197e32f870f24ae23bc8e488ed23a61b5438283ad296a307c3938b5f185e2dac0d5816f068a058a381c5b50e051c9e32f8771189a507c32f84d70e1e23b4477872721b9313662e870f29b51dc632f86a324ae190c8d790e5236a46c45328529188a477c6278c4d0ee2315a8d7c693235d197e32f8c61246a1ca232fc8eb11d2495c32f86a3236a299c1b584d722524822a6dd41f09ad493e0f1924ea803193431353d1811a07a29dac15909b14e9600b80210306425a9a3ca171bf94a5e0f183ec8387070c3ec84e50af14a360f194da8e071a8ca00928d0e054a263519288a2630ffc89847718aba1dc2626c79d252e12b46265317a32e2bb2954d2750dd9485e9c386930ace4d1c90b519d89764672938c8f30e1223ba870d2a115d93e1e88792388fe31fc44764f81803a00840d8929a9eff12d49384f77982630727b9c39f06993dc687c81a5073e3da63c6874914113d4e9568a669de316343054a138ac2284a762d33304161bba761d2ad0e12157c4e98c551862385625894289bbf2db43848b689a5b05943fb4c478ac65512620d2a9185d304e60f870918411fc6474870911e11fb62b386d5262d1f4e0a7814b15d51e763ce84a718251e7662384a318811e5e2ae85788ee3545c8be476b8aca555a136c26d0dd91ca61ad8c1c8e4f449c1e88355183d0d1624f86708053013c214807525da17ba000cf69000200a41a24661808a38522f6c5b7246109be053847d0ee209ba029c5cf0472014a014c02900020a042e28f7e805300041408f6900523d52039c04f005a16ac2138d19021a01ca014c02900020a047c18001051a18a4a7482791ec500a6000828d050209e40148429084a39546f08f81025a0372201c52722bd0d161408f54806b0c9c7b040298052000414682811ed200d47aa82671ca900d60008f69068a009401682270b560a3414082791eaa37849558251006a3e1c7b286bb0b9e1f4c870434580020a341408f6904f2100c2e78f551caa3d94021825125563e1c193830f250e3bcc7bc8587028242741a2816102b2149c0ce4403844e16ac000828d05023da413c87271eaa395401a80431bc24aac7c386bb0cc217b42018ef28e4f089c394800121c21dac3f88727044e00041408f691eaa3d94adb825102064f446f0476b844e16ac2f547298b564e9201ac2791eaa3954762803d2b8100a6000828105163dea000cf691ea618a413c80012b763ddc1048047064e3bc2000cf691ea61ca47b885ab0002108c113862904f256aca7480432556) (ReplayFast.packedGroup 6 0x3fec1488ebe93871af4830498d859e0f9a4c0c11505ed14ce1cf8b4702a614ca479c1071b8123c6a1288f08e3f09b40ae44ed8c0a19ba217c4a1082612fc2b083ff0e3e1f0c27687ab0f421ed421748f18a4a485a475c02102c123a63de84d091cf37bc1198fa491b315d407992db0fee23642a781af09ee1424a0b858b0bbe239613b82e291b303cc96d82dd05ca06bc8f948d782e642e246ac6050ce9227e40e87b522f921de4e991a715e1215625295188f3b3d6c7c546f582e603cc0e944739c1a4e6a217c42f00ce11ca32fc17f0d4e47da30bc6a724b9147e28f916c8bc74c6495545c183f207dc12d44358ac62eda218c5650182068c21890ac87d3185c2f140798a220ffc250841300f10cf60d1880884bf01248fe406d8cbe0fa412f852d086a46d48ca86a70b820cf4610806d249e558a036c43500da097c9169196867b097c1f48435236a1a9c362852d232a170419e870d09ae078c0ce8085249e1eec5e2806d07da0eb43ce86f5270e0fdc93a91fd11da19c446a88d90c861ca23cec3e90b820cf438684d703c60fb41d68771072e097c21a86c50bf646d4353852d232a06749ec93f3010a45240a4924f0f762f14352806d0992058400f802123ca54b48d2853f0dd61e7446b958b0cd2189c1328855184a2d9461348558a1e12fc2af85690da206941c887890f1a1ef43a487c9099e49ac0de846516c51e7621a83e904be14b48ca833d0e1a135c2e081e3229201b40ce80850992058400f8021236a54b45e286a70a0a127c3ce921f18523dc460c480f873e069462990f88b83097c1f48435236a1a9c91687bb0b820d5c4e145c1886a097c91687bb07d246d435385c110aa203c1fb938711cd215621a825f245a1eec1f491b50d4e0d5c46a480f91da1bd61ab8c1a8b83170419e806d04be10d4362865f02a6203c37a45c184be10d4362860307d246d419e84ab09661704621480f867a01b421a825f0d8a180c1f491b50d4e4a543ec8785101e305487c8c24901f0cf403692950fb21e140a9849b086a097c1f491b50d4e0ffc60b90f9184d1bd6301889f1896126c1ff8c54886b01b412f833d0cbe1a1434984350dea274c62f81532486227c25584b310aa316237ac33d00da097c34984350dea21146158693073e069440791bd189d203e2af874122161e143ed90f90fd2306c89f8c448deb0cf4036868502a6490c21a849f04be0cf41f4840f253e272c25689c8886b097c3498685067a0fa432f880f086a008400888f30dea239a407c25f0d261a1419e83e90cbe003c00f88f111ca1bd60b0870d0dea135c1cb81e3285a203a21ac25f07d214b421a8a5b222918660a99242886b097c349868500da0cf432f843508b6186426b870d18be316462a81532afd18661f486190c3f05cc3fb461984be1a4c342806d067a197c30c8c5f0e8630c230cc4350a7e1b6430c86f307d2078c1cb86250c3e15142a5858b04be1a4c342806d0a5a0cf41f686710cde0eb443b86c10c0a0524532941705c2049c0ce81650f06203c5b34783834649ac87381c4886b1b6412f833d07d210d438684d703c61bd437386e907da1e0c43b92b10db2097c1f489cf0ca21eec3138275059e0b24ac18d691c56155c09984c7176921de0f1858b0a5a49648a48c332232513c0ca850302e2505c0428bb50ca22daa407c3e9067a1c3426b81e300da054c8c087b90f821e143a5926b16ba43e45328b5a8f0715d4ad084c725d11d0e28793608deb0fa419e870d0ee2135a21ac25f0d261a14036833d0cbe317c0a991810be21f6c21a86e918aa01b412f833d07d2197c3b8919724be52ac9a48c4a886b197c19e806d0d0a097c3498c5f086a054c8c087c10e96143c36c86f50aae068431b86f3072e204237ac65f0db20cf403683e904be14b4263945316da49ac1cb86370de510d60a991810be21f6c287855f0ae231642bc84a318a901b612f87830d0a01b419e865f15e21c3426b83e903c621e443b88ed15d6156c5738743274244f492f85e515ca1eec25683ff086a019c8f486f48e8714b428486a7249e1d0a3c1c3e900da0cf432f8af10e1a135c0f1887904be21dc4768aeb236a1b1461992490bca180c0a4806715ca3134573406d87d2097c296806d245a230c3a1c7bb0deb0d5c56f406d8dea097c1f4852d14b621e443b91150c6e1a144768aeb131a2b843a1864f243e12d45738ae5139e1eec337806d0bca284a3a1c33d10f2097c43b88ed15d6156c287865f15e21c3426b898d07d22ba4243957115751bd612f83e910f221dc34288ed15d6263428293a1227a497c2f28ae50f7601b45098ae6881f14b489e86030a0a1b14224840f08a1097e19e87430e121bd432f912709ae0fa412f92a3233a12b462447438cbe449c26b83e904be078c32f8c650e86203a12fc6f50cbe0cf4952825e8e87197c8938a6509ad1bd632f912709ae0cf41f4874304be078c3b890e1072e1e0c6328c310a32069447486f506b64d3c1a68c130292450c62f48e98cbe449c26b83e9067a1d0c12f878318ca078c1f683c5101f0d6c7bb4783867a1c2432f912709ae1d0c12f83e9233a312428b90e10ee230bc0d2855f072e078c2bc87d90fb61e1488590f9037228246098149228631723a1c65f067a4a8c32f833d0aba1d0c1cb90e10f0631946188519034a1fc62bc90c12379))))) (q (q (q (ReplayFast.packedGroup 6 0x256440c88950956058c446481992ca14d446b80e502de256447588ff09562064aa781630c86250430189578c7e19ba47fd2390e9e427c87c896c91d7004400e80d700da02fc1d08e3691af21cc45f8f7108f5207ea0f84328f97007401081b1066e10cc3e588d7075a207a46bcbb911ad237e1f28bb891af1f2c00e8021036210cc08e83370a6a207a462cb691f8a3ecc13f8e70903f0fdc00883fb0986008400e8589270e1b9c37483a90dc2440c0b080d70aae140c8a483e509fe01b23e5c017066e0074080843300420474199852d07ee00442ca86c5232a4e1c1d4827702c245240cd83e527b20b723d0c5010d8d1e7e46f8321142914d61dd83bd117d10ce29986cd023a0cdc41e8433115a05cc865888507ee4e1c7b8892e886724cc255852d07ee0fe41dd8535124a180c2278929110a019c42a411d866e14b429986cd003a005c08e883d11f250c460b88ad020207a46a7411d866e047421983c3120e20d436684ab075a0044010801d002e42bc47d85350f4110ce08e83370d9a0044010801d002e1e7c48388350956551c8579571121e23ec45183bf0a69047619b859900421f2cab884330b1e005c4628225106a241c36680110042007400b8101114604741df92c5121d047607284ab1daa54f411b823102391f2e19b86cd0022008400e8017075a0f0c483883509561f2c2848173227a228c29a88fa8f970cdc1e18835120e0eb436680110042007400b9311121e1b4447e84e90f430f2445144e98aba115c255856b03560394274951d09c21f123cfc599004210ca19bc5330d9a255c4b2879f066e4a5c1d681e30022008400e80171bf6299447d807b0a2e129c3d0816502e6228c3d1d25b18751e860f183f7002245249c388ea886705dc3538a66866f1b34299895703c60fb4366853312ae0cdc60983cb06ae234a19bc337086637ec4a044338d9a14cc4ab89650f3e10cc19b86cd0a2e129c1e4847b24b630f223dc3f711fd10ce60987a0866f0cdc0d2895911ae1e8219bc79f075a1b34299895712ca0cdc368843300ce1324008802102c2143c25f81e30d9a452461981652742307c2f2847b13991e861ab8874886713240f18011004210ca19bc4c90d9a14cc4ab81e30022008419b843382c2065219bc6cd0a66255c3cf808f066e4b144a34337899210cc0f185e5075a0044010833702ca05848a4443383c6004401093a102c230ca19bc4a700ce143c25f81e3176e10cc3d087a30d3617c48da868507de46041cb8149229250b428183370d9e1ba47c043378f0a0cdc1c7479f8d9a14cc4ab81e31826299460a890688f71a7c209856b08661e7c3d4881f0f9611ec37e4c1586ae232a609c52d24be1424927496592ca22542b188b292830fdc9c38940939b078c0ca942d011e22ba4b2c55f0ab622324acc1ab034a21ca4abc95912660fdc9c3892f097e22140d289650f6224a4aaa895722f9259649984a7275624ba4adc5550dd925666fd892492af1b3c368864324a624ea299c95912ae14cc1b586cd10d2256c4b2878712d9259645986d108ae06ac2b5856122661d3c85694d5120e212c35391c31bf646d42f289430d0a01e24adc533129d2566299836b10d215d4a188355120d235e0ee88d692af14cc45c48ffa70e22da299c53311fe1c343c388be91ff255c1d881ab0e1a24f44ac878711fd25660b1816502de4c4448786a724be0da4469495786d614cc42981ab07620fdc49e93870e1a219c438816322a605bc1e888588a6715d41b5870d013e23fc44e8871127a50c494a890f0fb21f6c1d78785221614ca4aac173262124ae1fb9387183e21123cbc4a30f2d246625d92cc91ff0fdc9c3896491670fdc9c3895e911b0fdc0088021003a005c9c3842c90c7149435390968d9b2234366892b1166218c1fb89570e1e157c4ac9387127a25548f7814d0fb6442c8ad89189167255c366892b07ee22344e68959182623fc386895b26224e1c0b98955284622ca609c9cd12b214b4366892b09860fe4a109364939b1b34387892a9293149c26c493f8daa3e02366c957127e23fc366912912b61c244ac493f8d9a0d6c4ac4843a67a0c34a2546cda84a255460e88ff0d9a05dc8ca88630d0a145442189188d9b246460e88ff0d9a13c44618685284a25544ab850f10874d8444646cda84a255460e88ff12ae210c4598c13184a44a44ad83f70b320084a18886312320c140d583bf13d21b341f289cc9087307447f86a7284a255460a8c1b111a14a44ab884302a624fc259849b07fe2522609cc1d11fe16640108305182622cc1e28c2782fe27a2612d425002223aa610c2572ae930764ab8c1d06b2218a60ecc1d12b62464a12895522de4c44459816503560eec60fc93d02c53076a128955111a3dc448c4c1b83c24e6260cc1a325e630f260bc6a7182b15d40bf909698274b144ad83f7002200849c38955123222340b083bf1ee2054c47f83c31df130462b384d8976f145c8dd4b6d94c619c25b5c60d0b5a18b4878939a96d32da4148828520392da6749827b1d092d9e1d094d28c97150ca2446498c9215fc3254b6586e628da5b1cb4516bb08641b88adc96b7272c0dd4aeb8abe50a2574d0c70de52b9e1b8837314ad2b9698c95729577159c8bd915f07ee1672507c00b001a06c24e5c0c7017e283a4e4c12f01b9270e35c89c30d7a) (ReplayFast.packedGroup 6 0x1ec384941f1139046e03d811b068207041bd81e32af507061a0811b00f61b341a683810abe14646fd81c10e1222fc4a3890f2472129c92d43818236187c03d434da51a0d341e69296869b37ec1ad81a50a320044010801d002e228c47d84a7073e0d349a789030292149c2994341870601ec08d81c187864a5a08dc1c10236253a0e0c11b0d9a07043d38381075a2ee41a0438189561464444855f0af21f6490388b086f71c2444e43418e12254a0e0c84102371b340e0852b215e0d040d5811b0a321c24a8e8797109e1f64a1f8818823706ac22b88951096232c06084a501ca236c39a811a86830d043d3883086830d043d388b886830dec0e0852b0022007406c86cd08ae01ec037856b0b32130c01083f9002e14642ae87970fb21f6c885834110e615d41c08385034244cc3d2842c870b12a41e692d687031b445dd889c8683069406091bd1a6e34d41c287911cae0e0418183411cb50dee366845700f615ac0ef895910e622e428c87970fb61e9488588b7237a44cc1cb86d1133222fa0e0c07b0d9a007400b84bd0382077c4ac810106f621cc41888af1172030428e87a5116d0dee008801d01b2115c1fb837b094a039446d8e391dd61f6423680c1110e1fa444a437b88ae212c41f85190e121e5c42787d921be1ec491c8485106a190c1e341c1897a1b341fb801d002e0dec3d481c102021f14425883f094645fa3d4c37b099212f403d87a90f5e21cc45780c118691ebeab5807a8f5320c442587091776213a1bdc4bd0d9a1ea43d786cd003a005c0e081010f8a20bc425855f0a32128c3848579109e1f641bd8819a1be48e441a47c5894a3b223d7c6cd097a1e943d4c011003a03644af8891108a128c8c447a58d9a0fdc293856709b205243d38831094a1e923d3d57100f51e964ac8873117203043d344a9a28a12a21d0d035203e0a3c7db407b874201ea299c3f718210dd60ee81730a6504760ee8173178901ee08e807b00de1b344b48899034a0e6c3d2896306ea21342559435018225421bac3f71bf64b244368375119d1e964b4875106aa242c1bd94388ea3148c29ac3f7002200842b393b48a670f5496a451f83ba4e62254c1732941122631f806c890f115c250856529ae031c3d7437b89860fe42939420823b01ec037811d06f510ce2938c1086f701ec03786cd06f60e8603d870f0e1625b491a838386b6241a1bdc96911762514a1c8517035625443cb87d921be48d4856890a823b04744b48b5f28710476387870b16be25b203dc07b16be01bca08407b915a06ac03d883d00de24dc36689330a325474494407b926601bca1c806f00f61b3449b8b5f115a047449284130a321b5449487970fb2437c3d89239247a53f447c411d918e24dc9be837b10bd01ee03789370d9a0fdc03d883d126614649648925094e50e4494855d24ee24a436a83f72592249420990df0f6248f432194b5023901ee0379411126601bc49b86cd0956146403d85790fb2437c91a811d91f248e45af88ac80f7157c442406f80f61a8c2b9806f023a14cc366915324ae0eb43218383126621a489492b5120e22e49d28169035614a42548942870701ec03785330d9a495c32186d50d46507c244809f115905960d2855f22ae02fc1d0935082bf3e4c1c18f8a80f700842cc8305023a00442c4807b10d222cc2648515029e057c44a81a506b20e7c8db89070d0a1a9c23f91950d8a45c4107407b8d9a047403784330d9a01bc255811d07ee4e1c03d88670ab621440d28153073e1d4203dc6cd00de12ac299896500f650a4442407b89560fdc9c385350042166418284ab0a36121c0088021003a005ca1494272a7621cc28f816502d201ec1e489e88a3f1a148f787dd0e7a146c1fb836f0a3e2b2c43a90c3110d14d60088021003a005ca14842c886721c44b684ab15d62272037c11d0d9a01bc4b2843310e2213c4b6889d2852129c48c89468867507c219447f90860c3c99e44338a6620f408e853310be24cc366888508662464492443387ee129c9c3843280df047429983f700de24cc42f883d110a24f448c93870866249222ec7d90f2d10ce497814d08ba126a037c53508fe01bc21986cd12ca0044010801d002e1e943d483c90786228a3d4c0110042007400b89d110e6228c89f88af094e50a23d2c835106220bc1e1817f227e15d40d283e710c620fc1cb8845094e05343a8d10d252914d61ac843288ff01bc42587cb117101be21986cd00de1e9429a89650d3e059c1df81ab0da215ac45984bf0a2a48cc3a787510eae1f143d4882108fe1bf229ac3bf035614d23d2c3bf0356241c29ac51b237e437c4b287d90a6901be0378a648a6b24f42bc406f88660f0c0e0811d03ca48cc3a887a50e9e427c88586a7077e06ac36883e7072e0e441c7826505f20d3c1a584f7232a1b2c03782e302521b9c338406f8bca08644b286cd0022005c16c8669227e026c09a80bb0376225443a888700de2eda219c11d1056047421988590a6a214c3e5c1e12ad514d61de811d10d206ac0b783f7127a4e1c0b188668867047443486cd07ee0f0c60d8853035644fc1f38861072e145c253885112ca15e43ed910b270e06e40a98866823b10cc08e81df184a50b219bd38702c1047608e881f0a6a0cdc3e58959002e007408086cd11ae05bc40c892b1095206646b816f0a6a)) (q (ReplayFast.packedGroup 6 0x55ca4a3c2bf128b4aec03649438582498c036486d8b7e16ec4364941a60e01b249fcf870f1908ee705823b20a5147629688c28817102c28e8408927b073c09481e889fb13ec27e834e926f17dc48c492b87c62b42491c5ab0c652476157806c8c671834319491983f613142618918923735dc1208db69233186c8d64917846a4ec2155c2ab00d9245612d82450f75244e05d88ea8b47172c2d1824b0d7617a2483c0650045085611883350ba60852426c46f1099238e4718d6b120e356c485830d1b21242e26284c70609241e26084c729e900fe01f941891ff169c11785cf0bd523f609682c291f7345c68884a31a41213e214884e91df013c0858074857b0af44e448eb858601b2471c3230616356c6c884c52915236e020956891af13bca3948cf8ba64ee4465c7d50c8d22fe2138469136e181c4ff48bb84fa3aba45cc27905021c6471f42a191720a8473f828b1d210a86150828d203522e674d902305124152458c8b105220a6413f8fba916322bc73b827b1d1522be14082931cd1228e14882991b012236192946490e721cc67045118a223e3243ac4af095a2862439cd0f1a2121b64368da31e0e0c947a2486d9b460c741908f148df307bc37c908890c3184c9e0910704d5216e3558e0890b3515474a48559ca64af2429c5632255213e0169536909b00b49c845b1806e16c203cc56100f11ca61de87288dbb1b74a00406581020192425c5152b5d210e2d58d1890830a047b7483f82464c8a418c5152a1502d62a580b485670acca6c482f857636ea415c0b92981207e949806e903350ec0374271891a09c23fbc527187d1f96a4c94968fbf0db4a7d47cd877236323e2c04702b11ec687391bc8f5f0f0c9ec47a98d4a176c9d047a38abe1e8a3d3c16f0f051e9601c922e858f4c1c1634751853e0a1481142c7858e01b239bc039015a04b406b45b18b6245840f74735808a506c98692748df316b484d46cd828a43d22cbc5970c39187e14982991ca1179e8228fd505223a8211cc2392176092c1248e00847308c411c82371c1d0916122822b046208e47e542458bce08f4122900a8bcf3e841258fa88a6b3c0c71e8f11053201b2299c0cf041214762c284e3801609da254ce4f061e390a245c5ad27350c5e77e8f8f062e3d7a242ce971ce60a4c75d447b82fe5272236c2ef2222085222ecef322ba3de2227c90112061c343878c9d1936453492b86a31912190c32c82ed1922128c3ef8c82885f058401181751029046605f944c80df01bc48e806f085e244c3878118885f0464037891d0e12507c491442d8022005c04b801d01b2217c4948885107a44dc49243cd82b2137a0e0d211135e03ba08dc1a3038d046608c806f1239046608d8119079a070403786cd124610b448c8914885b128c3ef864324ad0706366811b023207041e6806f0ad60fdc3868913123207849c389151236145c1a086f91a5a10ba1e6c06f122d0e0604790cc838301bc45486cd00de046c08c838112261e1c0e043819232245428b89170f2e1f643ed90df22160f3442d838111010f3694b83c3075a23d48f88880870b15e43ec87db21be442c1c0c14b2a1e478a1a0c51722fa1ec422e411982360e0400b801d02020d0403786cd07ee0fe41c284bd0a52180c227806702320394454411989560f34458847b0aba143c439857901821f9439b8118879b0fdc9c384ab085a4a541e687d90fca222427187370c86046405f895711c510b6446885512990f3642a84ab252a1f643f284e30e6e190c93280c312ae21e21c2c3f7270e12ac966838501ca3bac48b891b07fe24521c2c3f700220074458847b115e0ffc06c8eb910e50e061c0811a870716943e64381813e01bc1fb93871236245c2ae86cd068212ac1c0885b23de1f6c885814f240622021c0c06f124655c43868912869b14a4227434180de20e20e1c605238d0706386892282cb0eb461d411b80de248203dc55f034612ac072848b09c6070a037c11b00f601bc3668165038221b41a089712466437c3ec89690a361e5c4a84341838221b44a8834d12d107064b483410382242c894897111320efc368834103560e044b184bf252a1f64aaa89508703157c1fb85670a4e13641cf814924d61e0c88584e5248107064b481ab077605bc91c81630e9e258c84f85671132070487c897082cb01ec08d806f117655c408d806f00f62eec4b886d10d9a15ac008802110da22640d2835912160f140b28bc7228a05642aa814b1c5a23bc9b4895108ae159499780c70e8234bc3c84165878a22640f08969109a12ac0b289a911dd0d3628d87970fb2437c91a923912150d0625584a7109a37ec4a241c18ae60d0208dc1c1129e07041c0884b112a069408d886900f61b342b58011003a115c2b280c1094a03641c1834d0ea225b44af86d1097e4b1c0db4383909621a40088017012e12f44a1806b1b950e0603d811b038221a44a7834d12da0e0445c8383077a306c483438383c221a444a801100420e0c0ad895f029a0f2477c43838a6a13dc3fb4381838201ec08d8869069a25b444a856524660dee2f3874e869b44a41b389068383046c03d86cd0a3207041bd8381177244a41d6834d0f5a437c3ec879706ce23f21c0c37b0abe1c244a984a328510deea0f9436869b0044010801d002e2eec894836711450d065dd893e8383) (q (ReplayFast.packedGroup 6 0x3ec59f856722be479c62282e9219e2b72242c17b11be2c3c242948b22ba03ec34086ab167e159caa186ed168a0dcc51b81df03c6062c0c8815716862b244cf915f0356146493a8b310926353a242c17b11be2d9459f8485168a2d8c51b814f1a1e14a45a18b271662345e1ff84ad0935343e46192370d8d2d8e28e8c4c890b237c1d48af102f62d9459f82f9161e144c3448b6303be078c6878ac9133e06ac68b8b31090a353ea8e8b3896cb46e42b38b451efa149c5b2454786020bfc2c9801904ed14f629e85470dd905ee46f8b0f07522bc41f286e90dc21b9c0bd820115ba353c149827b1b0234bc6b58d689a5f43b448595650d9a19ec6974d8183fe0c8c1858d190f324d026a7caf104022b7458783e51a9e356c6b4d0cf1605353e1f2890b2aca1e64366867b16ba43b4697c5570a0249825aec3231e360a1c797417b91be34bc5a286e70dc21ba41d48af11ad21e643ff90f5003200340bd8d4f1f9a43b41b98fad146e0a340f180d71cd505ee1d483e511be1b9c6978b451a6a1ba43708d6921ea05ec00680190d9a1ffc4858af116ba0d4c280855721da22c406b81e316c52d765a28b5d1a6935a61f28b451a6a2d741a54d3586b62c0a697c6e711be2c3c1d48af107ca1a4c3488b3f1a5e2c0cab282fb1ad6356c14c82931ad21c649438e431d42053c69a4d5b85f6356c8224d6b85f6356c8374d6985f63f546adc3591a6b0eec51b81df159134be46f8693167e1b843748b0f07522bc41f280fb1a5e2b7410582011a6a43b46a782e9133e078c1b78a369a9f35bc7818d71271634de36685569a6b237c1d48af107ca1ba437086e70d262cfc58780fb1a5e2b74100820b0d1a1a4469a8d371ade3c0c6b88fcd06de4e2c1468a3721ea39ac0f1800d244534de44e889b05d222c44cf812f2a6134d67d6824905d222c46f4812b133d34be34686a724c134667908f1b05263c02242c8df16ca237c3448103161e0ea457881df16862b241dd8b0301f605dc32e80dd1662030c25892950fb617c499394d107fa2c9c29590cd1efe12d446093f321da12143738ebc9a2f237c1f283a901ba2cc40618e931d6e1b9c3ff8c569a1f237c0f193dd0d120e5c5a18c650da21a740d583bf071e1e243c6909f0f7a443c40d94d5038e1bf459a80e30c86352459194d116592d8e46f8373146e23963848a3281f7237c1f284c9075205740c5819103be03ec0a08799293a230c5b1806d1a320efc47240fb899205740f1818b02920f9446f89e901f62d0c4cf8b450d12490c2588b3081f713240ae818b07ca27a40ef80fb11cb3194298c709158d03ee1d4806d0da215b4264815d03c6063c0a484bf03560efc2988d0f01f6156ca35918081f70ea403684c902ba078c1df853103560f948c1899b1a2e071ca6a80e3166a197407d958511c9345e368856d0e9e44cc59645318a620efc0d581e30da20f9426483970316063c68c8d170f72437c3c28817038e0714696c39101c613ac13291770df934660a0948b02c2164c0058041008e09dc4624d17829206ac1f283971a1e460426884e50a2607145a0874f13d2427c8968afe9a1f06ac1f283970d0a1a24187838f208a384c3c68325221e3f540e381f70e3253ac850810b0b0e16242fc899c99ef078c1d4806d0da215b446f84bf072e054c2b181a51ee23174a1587410e8a442c86f87850f221e043de87db19ee0efc0e2838f09ca0c3c9b04cf783be0ea403683e5072e343c5bc8baf19ee05dc35389e90f3246d2687c1df0a1e15e48c084cf08c61a145cf81df0a5a230c5ba4cf796f22ebc0bb86a713d214b48e18353236a0be40cd8685066209541008b548197032caa68587220531960ef8ac498bb1a242898c5d26c227ac631c70913dd317e77f86e71df9317605f938098b7316c14982991b85316e6fb82911b99316608b810b1db5315e75a82931ce130560b3851b0f450dfe00c936e86fb0df47ac83231ded0df618e831f1dd9057e0af837d182a0dfc7b54c559fc63154192832321061e6479f4c559fc60c2c8324c5383c602140ca4c518b52374a3d8c7b11879211e0ef8173108e47aa627c1e3011a55b412c85b904c1313618095650cfe46d2625d14d2b493126258929502a61f6c8859202988f066c0ca817303d10a164588fcd20460a1474d4c0387d20d421ccc3a507322c321dac3b516f60ebc5c34bfda16a521a3a8cacd06ee2c02242c8b1090a1d447e44bf7a14638aa243cc0315b62fdc2438bfc988b3114825830b1fa13116192830f1f81310e747830f1d3931062b394ae81fb05fc1e780fc987f13ec30e91748bf317e43624c35874a054c617ca091853431452f4bd1993e2c0453d8aeb18e50d7e1af8a4f21b229521afc35f17960d9c5f5435f86be43645e84c1f999e33dc3868cf8983b1a3434142b98b7e0ae438c49798502042c420897905e1110e8b984430a1e14545594c1b8296054c5e38a40982f1e141c94c1586fa3e22609c359193530463a084e51f352f1e49f8a76978b3a9475b83891d192ede7a48f2307123cf25b4c00924552b2e0d2933a920b4ca44824a678f1a1d248de4a1594b616724ffc15302962a424e8c00b243527365a0837115b126be0a78b1692cb537433785b78b6e16d48af493f877624fc5a3495986463f524abc1a51ee5254e006809892a3157c3f4494f808e) (ReplayFast.packedGroup 6 0x15dc1cb81e303c2349c1b78a3b0402301a693cab9034a28e2613c6cd290d301e1df85770dce1bec6038c27061a4d049ac8fde984f3c14789838926b2346260bc37106de0ba460b81df130a309c4bd4c1792ea26ac4d18b5382ee27a251cc685147220241b98b530d262d5a603c6e70dc21ba41f283a903fa242c366867b21ea0064006802101ae078c0f0812b025e048460385571ab234a469381871471301e87682e30cea16d4a094ad386e20dbc1258249148a37d4440c5f3222915de36883a9072e11fc17c888100da2b4c2bb8aef01762d560d28325064e3c0c78881b50502305c3a04aef864a0c9c29a457791022b4c1d4806d08fe242c37586e30aee273619283271e06356471e88a104fe3c022bbc6e30dd6220456983a907ca069423f890b0da215b41cb80bb057a0c941938d531e1235640da8f0d077e1cac3a089cd06de301c2ab845501ba1e440f0857716a927364408ad307ca0ea403689cd0dd64ef419283271e060e5c05d81b50e9611fc4858d590e56354c37181a50da215b457785630a7611542ab8c07828a06c40f080dc95df2bbc12482e9180e375a569c3a907ca2734036847f15be3fd478a86fb02a6052c8008ad31b163f4448583a90dd61b8c4508fbf04fe39ec9de8aef04920ba46fc8c0782562112577cc0716c6294256fc3231e660a44149827b1c9e3d3c15a8f22939b273435c949a939b0dc43dd86fb0d721af44e690011ff61994569cfff26b24d324e6c3231e9a3d44799866505263d3a440c3e50752102403688810e122732440cadb1ad608041df8f09064e3fd243ecb3d0e122cea43dc5850b0e102e8f6827688130ea42fc86a707ca46541a98409059a0b2c0bd8d0f09e643b424e852916c6550c916840b10fa0ea41ec806901f60f945188a33145628845168a2f04020ffc1a086fb1fe110262fc817b1a1e14a41d483d916c6550c034887b060a161c916840910fa28c45198a2b144228b41008d1707fe0c9c7fb487d86de2b4c56b8ad915aa053c68b487b8bf21a9c1f2919506a605ec0fe802105fa1b142ed88250bf645a429f85410b3a504c31345f982f655948ae85f916c6343c8dc852910f6289457e8aff15ee053c68b8af890f70d641ab922d144117e60bd82ff001a00641d485470e3a03ec1f285f906b60d645868aef146a0ef446281e301ad17e60bd82ff001a00641d485470e3a03ec1f28af315be2c0406f88c5077e0dcc55e81df144905ee07d88df075205ec44085f90dce36841df83bd157a21ec43e8adf03be07844c78aff1b760ba456684fd1bf536ee1de8a2510fa21ec37d870916021a4c346869128264fbc0ae814f1e6136862fc86e70dc21ba41f283a900da37dc6c8cda11b224ac46dd4df787520f942fc86e70dc21ba46fb8e15052638e66bd8d909c2b0f941d485f90dce37dc2f3830b1fe5384e14882991fe537de9588d8d1bee383e837830d1e8d37de14c8ea1061a391a2fcc0fb110205ec1f283a91bee17e41de8e009c1306ac8e592388bcf3f542f3829304f641bc15a90269c030f9417d907100da0c941938fd51e6e428415c906f05320a047508e29204d17e61d483e501f605ec4408df71c020f9443e887b1c1241c419283270d723f5479b8b0121421c64a7585870bf1382643e887b07ca0c3c185830d1fea3d24850871929d6161c2dc85f921261af45804e0195be0efc55e81e1131e2bfc1748acd245a37ee3848b009bef37dc6228aff0e122c04362922d21fd37de1de82fb208922060bd8af306b60d5c5868acf161648b407d86e710fe22043848b0d09fb1a3434886052ab105ee1d4817b07ca13f46efd0cf041537361868ea09b773ca4186904489fb0ea46dd8ae111020f9427e817b0dce1b84374834b2b2203ec6c88dcd2716374c18586fb1b3641249a593409ba70ea47e68d710df63c0c7e7934b0bbe3eb41468e6b21464d546e581e30c3a453c0ae4dcd9b82433c5674dc186de0ba451381e3132136464ac8dc11f8a35f47f982991b22315c87680ad1b96155a6ddc3e502f61b9c37086e901f60ea48678da31b76370410584fd1f8a35f47f982991b22315c87680ad0aae25646e5d35503c2560a6e0cdc1061641126e0c293061641ba6ddc3bf1b8236ec6b54dc193d205dc0bf8ab906de287a6b5cadb158e077c6b54dbb877e36de1b883731572077c5104da3875201b26c8c28125fd36362e192869ab7002c85192ab1161256657889591e6d2bc6185830d1e1105ee1f28af102f62c3407d8d5b077e2b1c86781df15b635ae1b78a349ad3417418790449ab70f941d48d5b20e20c2c1868ff51a9e3d226adc3e507520c3c19283271e6e3f546a7d0cf29d505ee1d4806d02f603ec5dbc709161505ee1f2834b075205ec1f2834b01f62edc35c90710df60b3483d4bb781f60f941d4830b061e0d2c5b28ff50df60b348004b65a19e14ca0bdc17b16ca1ae49a94b6584f60a0413f8b65061e0e2484a8bc514c63fd25b2d0750d723f84242c25321fd05ee0bd86b9205d05ee185830f061a3efc5db8719291e1af42dc903e81f7237c1f2817b090a03ec51b835916062bc41b98b4495e346544f440fb890a05ec46f8b0f07522bc41f281e3133e2d94581834b02ee0d3c27a80fb08fe066c10c95bc96cb078c4cf8d5b06b60ba45a2922d15b903ee242817b11be2c3c1d48af107ca)))) (q (q (ReplayFast.packedGroup 6 0x1ac1d4806d08ee4d7c569447787520e2e0f180dc855301ac46f83a9161e30c415481e313de0ba443b42a991be01ac1d48c31161e2d8c6b9886e80d70aa41c580fb034a237c1d4839711a2291c3dd88d314ae052c03581e1181a2d6457383590abe2bac28d816708ee303c5e9874504da1a9c39e87bd18120624404884b0d0a109c1768bf880d7295c0a589c115ce0d646078bd304da44fc6048bf9013a202403583251bad234e0d281df03c630345ac89c111a6157c0dd87412216437c3ed92390fd22f4c5fc913f181e14642bc8bff89622ffa523c8d105520e2c07d81a511be0f941cb8a4703be078c6d182e90402286c4d68d5b108a054c99d850f1e1228749b0940b0a5a1a144614d5b85d2078c46f91b906e2287260bc5d90c15291e46882a907160ea4036886f81f6237c1b7886f02a62ac48dc89d290df237c07d820106de0ba44c381e1148e2ad4438886f0752355423b824b0492274c3a28f0f1bae09b43de85f30bf604ac5589181234a14d437589cc91a30aa41c588df07ca0ea44688d6f027a05042638015047a0dc411882491ae6078c0c781911a52379c6ad8c17294535ce0ae826d13a535be468813d02820e2c07d88df07ca0e5c6b7815504da35fa6b7c1a51812057499d8a0903be303c3a08b5913d2437ca4448d18716237c46881e302ba09b46bf815d04da237c4e9c36f06e22ada468c2a9071603ec46f83a911a2234c6ad89cb13a5356e174806c91a7270405f87ba91a325d4154838b01f6069446f8d5b1ade27045ff8d7311a230246248c0c91a30e2c46f88d111a623b40ab8d7f95ce303a6b9c8d111a605240b088ed181e303428c84b1100135be11e82491b85356e1d480dc85530e2c07d88df07520e5c1544d4d864a3cca62bcc5706460c2c7924c57a7163c0a613c019001a035a60bc9e914392d8e1008ae706de2adc1368ab102ba2d260a98f02855321dc0f181a5169201b4a6b80c70e8e2b4c3b9812f22ca2d8c154836f15692d8e52b814b06e63c0c607832504da202460442a984023f241548ae706de12b43148ab722762a7a5a4caa706de2ffa43bc0dd15a6272c43b4ad39cd60c2c19283231d1e3a743cc8e40947b43043cb4a3b87ca35f46bd83a91ce2231451d8e12890f1bac46d84869473315c74944ffa68213fc37d85e78bce411227fc4ff052636c483b8daf269513fe6cd8d99269641221c5c6d1072e13fc0a48da307161b9c3cc817b14720c2c9a08265034a0e4c3c68749036a0a4414f904694730ea41f28da307161ba437086e709fe1e6471c83bf077a28f40bd81a5072e1bec5a4934111620e2446d8d6d1f7a356c9aa8dcb03c60784095861d2536541c5698a38969343b41f28a3d077e1bec5a48d871b0a3ff42ab8299016e372c5294b498c420b3413b834b13a2077c0f18c17169128f66b88fc51ade3f0437d83891f9e4d2c7d6438b9b4613fc51e8c27188a3f44a4586b90d022d8c1c586ec96c70ea42b3815d1a6e078c5b18e2b1cbe39aa613ca3d09fe368c1f283a9184e1bac2b3815d03c60374458934d061e34dc13b85930c42522c7ef86fb1fa934de0059342984f28f427f8da307161bb436b86d92916309c1878fdd26820a647148e6c984f3ffc714934c947b13fc6d183e5064a08046138a3d1a6e0a4c1488d731a4e236c6a64d7387521bac7ff8ec11ad702b47154d37947a0ea46228da7291605042c98d270dd6159c7ff84e302c1349e69386ec947b1b5c51e948b05263112693c3a90dc6228424392ca984f15d428185011b7a36a49db827b0df60d4c6cb82cd1b7d0e2e1f28b51071613c42ba85011afa362c36383bf0d721bec5ab8c079b0e19946bf4b519b12242c534c30f1ae50e2e3718da309fe0f941d488a1090e23141df84ff090e1b8c1d488a11b460e5c37d838b1f9e39ac7e886b90cca1b146b58e5f018e07845cf438b871609fc7df8fbd0d7219943628fb91ad6397c12580c703c22d42243c6e307522fda1c5c6291cd239ec73c838926720e2c35c915d0282301c534815d2a864c4c291865d090d301e12586651ce929a60ef8b6316ad28f636b86e32916223251dc6eb0dc622824bac18f0aef00ec0ac44ff875201b451d85770dce1b8437483e5075213fc51d85770dce1b8437483a915e225d497885349343242c69b4975875215dc37486e10dce28ec57883bf077a0e5c51e8975134217e46db8a691ad62884aa1814f15ad26860a580bf12ee077c4d04af1a88e2bc41918d3a95e30c8c529c6fb14a525d61d483e50dd21b8437384ff06e20dbc10085350df625d45788d3b14a52bc60ef8a6902a602fc4228693135529a60ef898901862b024bac2010dce1b8437483e5075225d42ba8a5314d205ec2fc8d6b12e61b3433d817f0d4e0ba40ed947905b23f3a534c153017e25ec4c295431089294e73b8d391cd639e49a588ae92eb25d450f80bf05d239aa51ec1e303c2349c1b8836f0402291451e8a1f0a6a550c0a98a4089ff256446284ff1216309a51dc5770da20f941d483d9072e02ec51d895915e243d400c800d01ae078c0f0812b14d2301c69381ab071e1e343a4910f24662884529855f0375301e1008fc5049237c2534c7bb00d21a4c5344a3b875201b451d83a90aee1b9c603830b0646368468c80ad26b2035c00690f50df63cea6d0c26504f62d7251dc3bf0752) (q (ReplayFast.packedGroup 6 0x34bc8678ca30a3215e4a09834482d701ac46f83e51a3a32842b38527219e08640bb94ef04b200340a0809329d9054605e81e3038a062403588df07520e5c0a88a1b1a3a02fc2b38527036a05247be86e10dce209c437415183c6069446f83970abe2d6a05ec1e303be09940c481c5034a01ac1f283a9072e15b43688cf707160efc70483910f1a427c3c787e10e92443c40d81c71876038c27284e709d605ac0b686fd0c8647e42a385e703ea02f44ee80bf061a06d205ed4d70abe49ac2bc81bb0a76054423e80bd07ea184422c438b834a0e2c17c82fb219e2de44d1855f017e06ec88587db12a21c245b98b7b01261824131438b8da209940d283930f1a1d24a6b838b0a8e179c1de8b791346157ca69438ba1da07ec867821902ee242c43d8353293a14043588021028a46942ab85671735071603583e501f617e41c581df038a31940bb821906a61a9c29841c5872e062407d817b05f217e4368806b07ca06ac1df838f0f1a427c887881b038e071407184eb0e3e1bf21c5c5f900d608641cb818901f605ec17c880105fa0e2c1f284090a6a2b1a204c5f902f60f9435384090cf651e2400c38b0bf205ec03583e5146a1a9c204867b24c11c7e32191f887170e2c47280fa871703ec38485f900d60f941c5853583c24a1410c860704b211ec00a800d012d0e2e1cb818901f605ec17c8ac505fb1b440d583bf25f248ca0c4c18907160bf4586853516150bf60c48a2707522b8407d826d161205740a782fc8a6b062438480fa871706242fc80fb00d62c2c384927b1619062603588df072e0e2c6d1871f100214d40c481e3114e442c3ed883713de254465b88a9812649f241bc709106d229e93581b5017e269241bc837114e22a44768b86906f49ac3a0910b21be1f6c86b8c3d13da31cc4a88cb5043210560498258831314d4400855f0e3e0e2c03588df072e09b441b88c310722e1c28d926b02ce555c1e0874518e61cf40c482190829230e46f8801071609b4384883795160dcc666453590020e2c46f8149029646e429a81e3106d14d61c581492372200438f8da30ace01ac46f83a903ca149c7be86e10dce209c29a886f87ca2b4c4588d2f27120a4c1868e6c904f05247be8c27267e46cc87a80d718ae4e240568281052635b2400cda30716159c46f83e5075220040a4814b19962a1c0f18527037e3df437086e701ba2bc451c48018e3e0e2c03588df07520e5c400856719962a1c5c281e30a4e06fc0da874121be30f4638821904b2024c0c78826907309b4544480187160614136837319911c7e1c581df04da1c7c6648373150d1c7e1c581df04da078446f83970e3e20040a58836900306d488587db100220de5458709151120061b989ed2b1e32f238fc38b03be09b40f08da311be14d605f8c6326b50e2e1d4806d00d6237c1cb871f0716054c6638a8503be078c6618b83108a157c0d180bf03761d0488590df0fb630f4384895118de331493c8cb2871701ac46f8397071605740c781df03c6098c29a88011013331c9758cc4900331746648b8726b627b428781a3100212cc3038cb48a6b01ac1c5815d031e13fe30282628717237c1c588090a6a0bf46658cc70a1e13fa404c38b11be4a9c28984fe8a6b0e2c66284ff0a1e33221c5c71f00d6237c1f283a9072e3c241c58535101202ec78986fb198e20e49c08ccc871735541d486eb0dce1b8c78a86b9139a0e2c46f8a8b05fa2a2238fc06b11be0ea40c2814b02ba20dc663851509fe0dcc666871f1073202427644ff87520e5c27f8da11a3243b441c8d5d18ae353437486e1134120e62b18291036a1d1419288e8906f20dc27f8da11a320aa46a68293064a3d3a27fc3a90dd61b9c371847f12163534148827b09fe0ad469988a0906f0bf403583e507523c241ac83730df631cc78988090cca4a12404c8371e050bf61f283a905fa3c0c78486fb1e26202441bc5351e224d641408f00901301ac38fc6e724590bf61d482fd0dd61b9c371847f1216343c27888a109fe09ec6a644ff864a3c8a17ec06b07ca0ea46d08d19055211fc8ca8d0f0a8e53bc27a82fd24c10aa603583e507521ba43708d2f061613fa035c2a900d60e5c56783a90f76237c5ef871f101209b45ee870917b5202603582a9159e0e5c1d487bb11be2f7c38f8a4d02962f6441b8bc910120dcc5ee4837855201ac1cb8acf07521eec46f8bdf0e3e0d6452648098a2a158c40489b103c22f6c5a5816724d61d14885913f0e7a1ef43ed8bd70312212c2139156901302fc0da874522161ef43ed88310d0a230c2948bdb12a22f5a38fc1df03c62f6c5a589b10abe068c05f81bb0e82442c86f87db187a1c244a88bc917ba44fc5eb42a980d60ea440482a900da08041b78371144e2a24136815d16922a12154c80900d60ea441b82a9047a01b41b7837104923704544826d02ba2a140a98dd7025638f2154c23d01760aa41d4806d04fe0a6451d86fb0e3e08c443782848e3f0aa437d880900d60ea437586e70dc60dc45a8871f180e228238fcb511f7e0dbc4e6871f151120de404806b075201b4174836f12f92026154806b07520e5c0ef81e31012234403682e91322269441c883713d6068c2af81bb0e821d1486f87bd187a1c244ea89ed0a5a23b446188450d0a567a468c1e300d60ea44e2486f9f560b347fe480983c6) (ReplayFast.packedGroup 6 0x159c154c527054f178c8af429f8abe1c240dd87412216437c40b87db053e2ddc9c38b7a853f157c0e38c3b09ca13ac2bc86fd093e043c3218b6d1d2507160e28a6d03be31c45b7855f034606ec3a0910b21be1f6c61d84e50af212c463541c5829606d488587db18e2563c63541818bf20e5c0c089d503c607845368c71038a2dba0c0c181053e0a9c0ef81e112f50a9e2fc83a900ae479c1cb82a703c633dc4ee88450e124e1c4ef42a7834a1b4453c855f0e1206ec53d87410e8a4e1c3c287bd14ee306c152d0b7061e460214fc5f903020ea402b871d23ce07dc1cb8185029606d43a090df24660a944528b790e120a7c5bd42a58752015c38e91e703ee078441a89dd0e12277c14fd387016205741058267095106062fc83a900ae1c741f28397031206040ef81e113aa25ec4ee86d1034a157c1c88bbf230d06062fc839703022dbc4ea81e314da31c40e2c55f2aad06061f283a900ae1c740c485f923ce0e5c36881a507221e2c3c687730e9228240e28299050a0a1c375948f09be2ddc422818103c629da143d06f061e4252142c05707ca0ea437392b11c1d071602b81ff07ca0ea41cb82a51ad218a437486e11b21062613f828d1ad21b9c82d4181834a1b440a592330e9e427c1c8827f1e524ac46b440bd830212141a587ff0179060635386c50d961ffc27b89e8817b1a9c8ca8352816348b437384fc80e70a14039829f258501ce73582871cfd01ae332826280af0ea4036807300ae02c40358325064e0e2c781407380ae01cc37186e70dd602c44858fd11b52349c56f405780e61b9c02b80bd04f606046cb8adf090e4ae20c0c325017b01cc37386eb0c5202c448582f903fa06240e281a500d6089c1f283a907b20e5c05e839301760af40da87410e8a1d1c3c0877306620a9c1fa8d591aae354c78493bd1e1a1cac1c6941b05523c2c17f83050b5e166435581810046009401c8dd7022e109c17a877921ee10042b2945e87eb02c41c5806a872701cc37186e70dd602c4485805700d60ea40a289cd071705048ae8975296d02f603986e30dce1bac058890b00ae0ea40a480bd139a051673d827f1f7d02f619380730dce02c448581fd00d60f941d48d8b0e560aa417f83050b321aac0c08023007252da039c0b100ae0ea403988b1017a05140fa83271ffe43d41a1c0190553003406f41458f3205120facd1905023c420a2d48b02821a0499885670dd902f613d8293064a360482040738162015c0398b5d064a1e647ff407381620be402b81c503120f941cb8fc51f9a3eb4146838d15a611dc05e80730dc21b5c7ff948b16a902f605882f900ae07140c483a9072e1ba48b28b551ffd01ce6b88fcd0162242c0e283a90dda1e6487a8f03184e19840a5812b024204bc7e38deb1d9a01cc7e440b180ae06241f283a91b4602c405e814503ea1ba4370830b1c720e244718d6d061a2fdc68c41f5861e3ffa0a2c3e50312015c6d180b1017a01ac37386e308fe121c280857127e21a0c037825904c607e42ed9168817b2314185830f07123eb47df86e7116102c66d1805726821b9c23f8c450162121c99c93351d0102c66c9827b1ae9015e1d490ed00d602f40a2854702a21ba437086e700ae02b405b89d118ae01b40fa88a30162155a0fac86f288d015e1d480bd028a151c0a886e70dc21ba40fd81c5031201ac46f83e504ee1654310805718ae01b40fa829327120d0a0fac06d1c7207d47828f1305f61bec53e84fd06e6328a0fac15302960c347ef86fb156229f4136816b86b62ada02bc3a904ee165405e81450a8e054437386e10dd243b403583e502920574260805702d607d42ab95831b96078403683a9059602f40a2854702a21b9c0fd81c511be0e2c15489cb10ee0a4c1858ea287171b9c37086e9038a062446f83e5075238e41c9838b1cee3f7417d89d887271b9c37086e9038a237c1d48dd310ed0e2e14c8c5b1cda38cc52982fb021627820fac54700da02c40fa91651a7507d60fa8293061636c20fac30b1b3505ae2a390ed12ea04fc2ab93f100da04960588ad31a760a4c6a540b18162360c14c8d7081630c2c14f8db080af18842ca81fb04b20b9401d812500ae02c42ab415188fe05744e88567290a188c3764145817a01ac1f283a9219e4a1410c8da3028a05ac0a886eb0ace05741c585931c5207d21c5c15d219e0c1400c800d01be07d65778adf269905ae36b91ed0c450546376861b0cca23820a2c3a90dd21b8469740bd875201b40f181df031207140d2806b11be0e5c05e8145176226b42af80bf0376442c3ed895111522e620a2c0bd03c606240e281a500d6237c1f2839702a23174504874121be48e40a28ca11a4208640bb918e828b06240e281a5072e0544504874121be48e43a287bd0f0a078c46f8c5d02a602f40fd806b07ca0ea48c0816b219e05dc0a294ef0dd605046138aee82d7243c4e78ca2828b43b41328397219e08640bb82f9121653bc1a98393028a492a0a8c0bd03c607140c4806b11be05443a0910b21be1f6c91c816b0716159c0fa438b908a32744a88219082a33fa0fac0bd075243b40fd806b11be130429381f5031e05540ab825904c64a0c10e82190b6e4ff44878547016e09d48d285570b3a1404a5c41f58a4e07142af80bd03f601ac46f83e5075246e426c8c411efa0fdc37086e70d1e))) (q (ReplayFast.packedGroup 6 0x363414282991c8d05ee05e83330bf203ec1d480570e3a0f64034815d02d60d645428153078228fc0f0897d017e061414f416b91be02f419985f901f6015c0fb835706620d6452b8ab710e202c207dc0bd0752015c8f388df270e035c29380fb06b205aa07dc3a900ae035c29391e7270e02f419985f9072e01b407d90f9034a0d643c6835b0e92535c55240fb81f60d6454340fb8e120d6454440d78ace479c15340bd875201b41d4805723ce237c1cb80d701f602f463a81a502f64ac4a9a86c519464cec64e81ff21a505ee0d2817b050e327499d8a0919461d143de82a90d0a460465042a98d8a43fc3048c8714be323a143d1e70ace4e1c0e285e3194607fe293837314f905ee8f381530296327453e85670a4e178c0e240bd81f60ea402b91e702f61ffc15181c50726078c05e8153108a02fc0ff82a9071502f61d4805702f60e4c0f1818923ce1ffc15181c5019603ec46f8397017a31746638d1d108a069428c873b1a1502f61d483e500ae02f407d88df143a02fc1438e3e87270ea402b91e702f61ffc15181c507ca02f407d88df13a60cc46078ccd156e347c6908d11034a2bac0638805096234149648a1c86630dcc558851305732ac44ab8a8a838b159c26f417b81f6015c46f83e507520d2c0bd82b906620714a3e84010dd21b9c6c685e3072609a2200c0fb0752015c8f388df09ba0e4c0c2827f07eb3c941878f328727054c0a58ab0838b05dc0e2819a866300f4128820885730ea41f28d4f00ad071627a834e82f70ea41f2805716ca05ec6c6818101ba078c8b2417b87520f9402b8b65069612140e2825102f6052495882b907ea0b74187902d057b0a6480c417b8752015c0e2822723ce05ec0c086e70662052c186902b205a3a04814884d1c0906060c08f23061a40ba0e2c20b29d64ccc16e8181864e0c3c78e40d780ae0f941d480d703021ffc6ef41818302040c0ff81c482f705ec05f8e3f061a3a020e2c1c50302040c1d483e500ae0e2c0bd80bf057a2d941c943f59a9e12a21c9ce81071b0c3c16e438b81960a8c0c482dd064e0cc67908f1b053238fa16ed0251d1a0a6482041c58302015c1d481c505ba02fc13f828d02f61ffc198832720c50cc60c0810303fd0b760e28181020607fc154c10300ae0ea415487ff03120c9c74e82811d810aa61f2805705520af6867826685530c3475182811d1d07160c0810300ae0ea4154817b017e061495882b901ba310c1408ea3061e3b020c2c0570752071414082bd1e72392c1878d8d03090af63738a6309510aa608183a900ae0a8c0c4828783fe09a6134827f051a3cba134ce410502392a0ffc05707ca0ea4999946f0432003423d949d02ee07920c4d287184e53e20c2cf331c9e0a045318f4e8303015c1f283a9030206140c481ff0ffe032c193903c83ff06248678533061a409a0c4c189219e53ac2998f1e8313032c1518f1e830b015c1f283a9030a09a419882a3050d061602b83e5075206243ff81ff07ca0c9c0c2418980ae0f94867818904ce3732151c7190b0e522a134c27f051a3ca415c905a83ff09fc193905c830b417475b828114c642520c0c18107520f9402b80bd072e07fc0c281e304d233245448b87161a052c1b7926b17ba1d04867821921be032ca59921484d30dcc3848a86830b0ea41f28057017a479c1cb8991030a27b40d1933b108a159c15481e483ff0f9405e81e113da1c244f5418187520f9402b80bd11be0e5c1df818103fe07840bf91e704d20dcc1b8897312ee31748678219108a1ffc1a9856709ea457a134ca19130a2674575836f093e26fc10c847b001a51bc134910283ff0e5c1d488df00ae0f9405e83bf0302479c0c281ff175e29145638aeb06de2d5c867821901960b7407b92c9174e129c5cb41ff877e0dcc9334185872e0ea446f805707ca02f40f28181a3ce077c0f189ab1312317415e884481af060406b805703ee0ea40c281e1106a277438481ff13bd06160c283bf00ae07dc1d488a516f21c245bd81ff8162082c87f86c4830b015c0fb88f513aa078c536837306de31cc0588bc881af06042fc83a900ae479c0c280d7054631c40ff938718de0e266248c6a854717e41d4805723ce0efc1518a790e1229ec9c38a77189229ca151c5f90752015c8f381df19ee10cc5bb40d78bf202fc08181810752015c38e83e5256254d436281ff077e035c0ef8b790e122dea0ffd3e918e5061602b83a9030a0a8c95895350d8a07fa151c18511ea17e40a580bf0752015c38e81f7038a0ba45e480b103ff0dcc63941c59e4a39041878d8d1e6506162fc80bf072e052c0da87470ee6061408181810752015c38e81ff07ca035c0e28f2507120a8a0e2c3a907ca015c38e81030bf202fc0c280d70296060414f8389038a298c721429f87520a7c69984a91a6238fc37d86e90dc24d2c726429f820603720e2c38905023ce206bd2b1008e0ae44e880d728ae2f141878c431d020a0475141818bf20ea402b871d07ca0e5c0c080bf038a1b440d2829f029606d43a0878507220cc4143d2b1057235a4140828686633ca4723828114c63d1a14fc5f9072e060405f81c5034a0ea402b91e7053e077c53c855f0e1206ec53d910b270e1f6c53b8951252a29c425590bd14e90a7e2fc8397038a069436881030752015c8f383e503ca33dc14f8c99057b) (q (ReplayFast.packedGroup 6 0x52f433993f311ca4cb418388a50cf2056c23f48e5a7e618dc0fd88e5013624dc2fb916908422294034852f27f2142a472d3f32a4e111c21d84c5114a142c471d3f900d113be2669485016600740058013056a18dc31d81fb22ea44f4277866b0c0a026c09a44ef8d961b1427784f111bf1b7c37288a091773a9c749828f1ce11f2e68487091a150e163e5855f0a3622ec02b88d1093e0e12468c67105a64d6409b48bb8f9622ec2af851b070920c698380688f971f2c2b388d10dda1a3c99584cd10620e5c876855f0a3607ec4268671093e15e43ed910b11be06848c248df8ace1bb402b84c125b6155c0ff8d4700d9234e00580b713a2235ca7648d1899a20c402b85670db2188c3708e2913a253fc462c1bf00d920c62b386ef0de61a5c311800b015a440c4a047cb8f961bbc02b88310cde20de16883ec90631f2c377815d00ae13343b9816b1186053477e8ef300da0a641498e3b1ec63bb23e5c55f0a361dcc34288370c4219c424f85790fb617c441887cb11870d645bb4837899a230ca0f81fb216a4b6c41b48c38d0a0534921849f0ce20b4c46180571c5204da461c685029a490c45dc49f0ce220e616883e6906f2eb45cd88b70e122eac44086750cde4b8c25c85618c862e4c1a08ba282cb059c41887b907ce437c0b245118ac21442409d5810af21f6486f88bb106e490a3d6c1fb109914363848b88899b0ea431f86ef03f61dcc1f383ef075a0784a0f82d104e619c4337849f025e12ec25c8e31258201bc44084cd0ace22942ce85f715ca14344098bd1118651ec2ae85790fb2437c91f87ad157a2bac5b747ad8f5a3054579482786b62aca409c35b26ed20265458709107113360fd83a90c7e1bbc13983e705a219bc03788810bca19c424f941f075a1a1429084431162202440995810af2490c3ec87db21be17c42668837104e0d9ca4a8a80906f48e4aca8367029a2b1a409c8c510262aac03c8aa2902720dc40948c597ea0d8c54d48099012110c45d8aad06c6301245dd5810af21f6486f923910d122c645d88c31162326496f8c9a91872be45ba8c8b182a29ca458c079116122ee57b8c8514e230545b948b19926325c3848c948a4301bc1d48e310bca507c31f86ef0d0a13f42fb91a51c5a1564458416982de05a49488520916322c445d835b088620d42bc87d921be48e41ac8a4491770d6c6648a89161a30545c348b197a222c46368c6918de01e463548b188864f9c9b092e0915319c42ea8674914f04bca8a85d50ce122962b386d70d1e1bc2451cf9f1f4209f47d2489f913e401413d9006913f0a3c141900290f70fe426e806e90ef274400c800b0ace4c4c0e2852324e90ae615c8d1f199a4d845a242b986e60ae2438c709155d21be97e8a3490d32eb43848baa90cf09e41d381532a923c1c9fd8f26909b19740379412906f20c43dc90df25a62e945ce8079172920d668a881b1a3601e468048139616204c59d481b954a3424597881b173d209e6628b0d10622a2240dc83122464b4a409cb35158a2d0c0d592330da21d3c59688058ad652c2400c4ad0f451f8625c88128faf50f4434478ba56e1e2c759827f20751e2e14a827d1d191e062fb91a48ee7299419980bd255d0ae615c8a368ed304c461086748d031da418f86808ed33c9c1848f248e8f04d416986708e57406c1968f1a8e3f09fc13e8e45064e3aca38cc551270a4692189c71f0e32406c80c83131e351c7e747830d1c811c661448f270d030c3482146618c3e367c6a082891b1d187e30f8d95052a34f230fc27f04fa3512150c2a10c3e198413f88ba8cc3187c81c82951d15187e14b829905023a0a29aca630a6a51ba0facd191b4207d478145f996b21c245ab447b8dc611ea22cc15d2a0e116223dc07304f211fc2fc890b139a11ea2fcc32515bd179e26095a28b5f01cc0364535807a04ca26ec4b9092d121ea0f83d907da55ac1d683c3090e2a1c1ac8c70890f121c55a83591941121e0e58aff06b228ca0e5c1cb06b2322c3b58b788397290c53c81cb06b61c543eb8768890b003c00f816088f705147e84477913e1bf222cd1a5229d10ce2968a5b222a54b48da4415802a00240b04409800202b40df440182a6158ca20919a82fb054c0a58a8481f303e40be43938082010c23f438b8a4e035a198c177219e0864a4e8353028230ca154c557050b34dcac14209841253ac629400180020a1c1428f84854f00e406f428780023dd2142c27b1ebd07fe1d480d709e2130437092ab141e155a0dfc1bf0c3e3d7c1488e62837f3d54a798e54830b015c1f6416b80ae55aa039c8b100e503ee1e4884680af0ea403681ff02d6078c0ef80fb017a0ccc2fc83a911be0e5c02b8287037e061461e81a30e9e442c50481bb0abe330a0dfc0bf037e21144d281530f4d015e0ff83a900ae02f4199871d07ca0bec8228e011b1a0a1414c8ea083ff05ac0f181df01f602f419985f911be07fc14383bb175a2ec44d6829f98922e82143ccc713de332c6248cbe83ff02f4199816b03be17e40f180fb077a0f040c2cb83134a2e146248b8082f700f49f992ab0d8905ae0b580fb075202f419985f900ae1c740fb83e506b205ec7b883bd05f6219c1ad9045155e380437384fd041505ee1d483e500ae02f4199871d0bf20f6407d806902ba0d64542815302f63ca479b830f1e92) (ReplayFast.packedGroup 6 0x1c40c38f0083ff0e8413e8fc8839740d413d905083933d647b6827b1ef507061fc83fb092a01ba0a8c151034f04bc1f7415ba4c6056c0d3827d052e3eea0d3cfcd05163eb20add263257e0a74a2c41518cd6001c02ac2a100d9001e0ad805702a204e402a800682c70d9c0b1405582a2056c26689c9121e19c2003c15b00ae179426683d900aa01a40a886ef0d0a07840038773260e4fcc3a384bb0972069c1ac8162834f2ab45518aab00f22a6a0adc00707de0e5c2434151899a1dcc31b815b07de09dc373800b2a96151c0a8415b899a507c003877307b2015c0f083e7075a13bc0ad4165955a2a8c5598aab0f7e2a6a0b1caff193205945bc40c587f20fec03784b9018901562668055283e07ec47880070ee60f641f383ad0792056e0ad8163073e0e745764163985a0e9c585415b82b62a1c5858cbb0ed62e120adc15b15fe072c650415b86b2209a02ac007072e015c2434007800e015426687730a8e015c41b83ed059e14d40a8400780aa015c41b84cd00aa015c37388d109761ba437090ed0cde16d4003858b0392234c13b400780aa1b9c33784cd00ae1ba4876800702b655ac0ff415b80aa1b8402b86e711a212ec33780070d2607ec25c806f229e514402a84cd00ae1b9c46883ed0592096439b88c4800f179402a80570dce234425c84bb093e1a1400381630ee605ac1f683ad02b61a34a0f81a682b7015426680570b6a1b9c468815d02d612e403786e90dc21dcc2a390ed03f61a642ce8605041609d40368c57037e037c00681b1062e351c1498d5f0aad015626683d900aa159c0ad86ef038220e43378e3107de01a409793071d8a25043028698839316342f98698838313341ec867105a6243c09a81370ed220c20d3c4430abe15e43ec90df1162069c4098a3e82b701542b384cd0ee618ec3729485001600640ad854722060c4202ac0550de60ad402a86f307de0784266863b0de2001c0b181fb0ee60f6487694850026002c00c801d016e060c46b81c1097612e43358131039254cc10689d111a601a49fc85571d320e9c4338d9d123629420e0c4cd21da1bcca4280b711ae0fbc0f080130ee600640c180b3003a002c37881fb07b254bca5e81c101224c540e4c6370c7645a488a8421098a229488188e30cf90706379863b041a026c0d49169098a229447185568353195c2fa867280ab13340fd86d70db2188c009800b00320074056805522d206a433595270bee026ca9741a980aa0fbc26686230dae18ec3d686df0ee60064181867302620f9c16482610a661e7a0d3d239187a2a2a02ac4cd0c4602b400e86d90dae1b540b18055027320e433740558dde07ec2718881260e4ab2003c163000e18dc09c86210cde28b42ae80550ace45ec349941f10dd015651684b9145e115c25d8a2b0826179424f8a3103820c9c03c4007899a1dcc0d3863b000e0fbc13b86e70016151c8818150800f069c31d86290ee6058c51284cd283e28dc34f8a2d10a2288c0fd805703c2287c0b783c10e1228d44788a310a1e0154003868d1102128c3f08a2e834f058c2668a2d10a2288c09c84bb097228ac51788f5034e015c1a086ef260e190c337894109c5069e266813911ea058c25d941f10a207ec13b8013001602cc099809b07de02c44374139899a19c416981a7026e04e405682a6834f015c43c416383f61dcc28d838511ca23a40f092d9134618ec31b941f139a1a144e281a711124f84597917505da129c59484b902c5069e3b984cd070a239447481e1134627344e28685283e4b6428d83d90aba21dc0348363034e06a42bc87d921be48e458741a9895a128c59395131671069e314851b07821a7c38481a7167a001c25684a3164a544c59b41a78e12146c02a89a10d89015634f83c10c6e18ec31481fb000e127c25680552a26221c8ba81638e321bc429f80c509e61b1a062c65d0929015603787391641001e25f855d0ad215e40b187d90fb614dc29c81a70352437c40b87c30f5611d40e486fd08220fcc23880c501c6015432185d109060ffc3f9888b000d0d8e342941f15921c245638363245a2ae243bc4cd13462734342887729092716a0f851b03f62be45818abd13a61c244e28b0111e22bf24e9d41f16061f6486f923315e52736a0f88e5070a146c0fd877306b22be49f28b0111e22bf44e287db0be2053c8c049c5a6921e5c57b951315f526c6346884c894f15a45978b1f166223c425384130d3e56045958579097e54024d1c8e911ca0e1426687730dde1a1443c849f097612e4097806d00de4c1c41c866f0bca250427186d90de6159c4ab83672a76268659e83630c0a2b5a4abcaf915ee2bec03c8afc89c71bbc2e181fb0b3a17dc271820c9283164c27192aa90f313340fd83d90ce219d4454862105a638c4487813527e64c1c0348879126f22942ce490f8c4223d6056827691d30fbc472c057099a0fb416788e505a214d629a866f27e6491409948e5899a0e143b9854702a21b9c1b9835906de2c0456686050cde17e6166825a870b13341c286370bf2015c71494850026002c059946f026604dc25d866b0136527c1f645f9870a1334a4280b725b6507c1f383ef075a0b2427788e5093e19ac0988c15047209842fc48e5870a13bc26683e705a20fbca42801900261dcc05b92db030602cc00e800b056a43b4a0f83d9026a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec0f1820907da065416b812d00e62452092c00703c6299400383a9027643fc0b284b900de012c6d182a702c611fc15c81fb1b46078c1d4813b21fe1b843748195289e04945fe827528a256645da42b983c604b40ca4163800e0ea409d90ff1b46058c153c547045e01ca0fac5871de10596003813b0096078c33a88a911a205943058587075243fc1f6819518661ebc0fa817706a20c141a185ae83eb0ea487f806d0602058a0b2c3a921fe4464626806d02c707d49a0413b83c64962025d19d000f001c025863f07520b1494c86ef01aa51a40258007075218fc16280d525321bbc2e181f70276229c090828b234a38b49ba85670ab254544d483ad025e19c432185e503c21a1413c87730206089c46a86072aca110c34c8679054e197429082b9062220d40b1816486231c2440d84ad094633ea153c44302ba0f6437b92690d020bdc3bd87d10e261c44153831106e60c4c1ff8d17095a0c7c842431395024d84515431186e62a0c9b08a2c854f0a9c14e8b2b19722a845cd839f2aad0a9e1ad8c82853b0d042568aa919822bac599413ba886012e025806c80d34ce499b404b809601a4003877302761b9cab28073268245940fac30d03e904ee09d8069000e1dcc14e916522ba4ce40a2c14518890a8631d938722ea01241769274853b012c03480070ee60a74117847e853b01cc375847a8277012c034800700ae04ec42a414586160c3c0a2413b809604ec37380070ee645941a182ff03010a5e7d7902f065e3c7209dc069000e1dcc039813b268208be1a182fe827701a4003807322ca0c3468c40698096001c034813b266608ba09dc04b00d2015c00383ed052e00f409d8133045e19ac16a8260852f012c034800728de08be02b95b900d901a602580570086099c9438a630b7219bc33a812d07da0b5ca78404b809601a40a8c043014f51bc95586ee80d3054414e8773014e012c034822f054e19cc15082970fc50a9e0978f54845f012c0d3829d02a2029c025806900da0a846f5800702b618ec3149021017619cc117936926e61974a0988a5283611345f78bf517e2419c5f942a182563d5214ec151014e001c025806d20420f640818313053a04ac096811f07d619cc76582d7114608d4153429d8626001c053806d204205441ec81031bd20c4405380070ee6012c034806d20420c4c0a88de9049a056c31d829d1146018c0d386730e6a0b5c2268bb911b20a847d94313800e029c025877300d201b4810815b0c76054414e83d9020609f40b48def049a0c444518313062f04bc7ac431380c619cc16b8735177223647f1844d05432fe41508bcc862309343918792854f1c8c9d8429d884648c414e827d1fca10942148fe7025a37ba14ecfb5084a10a41d0812d1bd1054600380a7009601b40ad863b20420544147827b053a108c9189033084a10a41d0812d1c0d0a763b980a7009601a4036815104f60a3c003902102b60a7425d8673054e227c03182d707d604ac39a844c854f09042d3810311fe1fac3b193b11dae047c703802b03890a7605380070ee6012c034806d20420544120827b051e169c0ad863b020648c48198037053a19cc153889f038a23fc70387eb023e1d8c9d88ed6854f2f3416b8bb911b240c45fc82a187822d3a14ec12f1ed9054602581a7000e1dcc053804b00d201b40b480b5005640840a885a702b618ec0818673045e071444f82978bbe0894137c0090026037a117c423085610a4918905e838b01442e792ee82d304ac1f74151845e091c44f80b5025604b41f582d70ce502d670582831c0501a605383ef00d20f9a025c00700962512034c25b04c60b5c9d1404b800e01541f780a70096170c881800b007a18dc05a86e50dbe003400381e1036201a205ac54508c212e433980b5026901a62e19103002207dc1ec88d70bc601a40a884c50cc2155a0a8ca150d31012e76280a70dde0544025927509760244982950502690546377948f02a100a6016802882a31dcc76281c507ce0a5c14e8251000e0f641f780690f16029c362844303c21bbc31d822703ee040ca0f821d05ae46948b486730cee127c25c871d0d061a6c34086c504de0bd40a8857b0ef21dec5e890a510161f440b4868b0e2a12fc94a81810fb209fc13e87c30b9a3ab214ec3f907f601bc25c9104852f1bbc76280a704c2021ca37428b87f621ea137c28b04fe0a5481b8e0704de40ca145c28b04fa3a246e2826f1d0d0a2e6e48ea91d5a09be21485a5049a17ac0c1cdff05e9054635b815104fe0a5481b4151a64a09f474440e79b923ac4a728e7c819f094c07340a782a2029c1f7806d03c24fcc0fb8e31000e1dcc0679103250e479c2fb86050c0e00240068011008e0a840c19169114a14bc137878b05161cac14b82891c8221646e381870d722aba14bc3271e4d0a2e38f871d030109be2628135271e19e4189861f0a1603dc21040a7800e029c4a240e78bb6537a053c151000e0f6408183ef024204ac0368e3102b61994137828b1f863fb47d88fe71bde3b44124804f014e11f417a80e70e661df2145c1cb051609ec19191651e4d0a2e80d8e071dae08f4027802b05ea1de439280750846109c918903284df0c740ff828b1f5a3f3c7668deb0c26013c1ce826e851709f47de8de91d960924027847d05ea1de43ba87250e62039c05080031c56) (ReplayFast.packedGroup 6 0x128407743af993e0ebc66444e98e763232271c65b0ce113763ed879687a707ac1e944cd8a7e189a24cc7070e0a1424aaf44958b4a01da160c2c106ce0b120b8c01502e22b8a243c2c1294e0b12241c07311d511ee1f18f7a88eb2a1c54d8aa3034a30d222dc65900dd106e21b83e88823068c5048c1110210fce331806f22950fae28e86850346158c0dc8a11236d0f462b991c3265250c41e887030a390de68b58ce28377001c0dd83790376001ca0641bb96be001c0dd940d06f30de438580f51a390de668d870d1a3d06ee00381bb108a0fac91a83f306f2346c5d583b500d612c460a43f388362ab21f5c1bb108a001c5488ceb171601ac2589121182906ee0dd923507d62abc4b08d1b17560ed4035849918290fae3878379155906ee0038a9119d62e2c035923522d6542467184a3182905f60d2839b037503ee2088c98800f001c0be8891111e0fac56180fb02fa0fca1f5c06b02fa001c59d804b108a12c42ae888f11222c240d583eb167a10cc36c86370ee62bf424393ef02de48e417d8b3f228e1d3c3ab86d10d3e489c84f88210dfa0e54599864304ca101622d862687d705f459d870909050c6601d8405013106760ba819c82fb05f4ab8800682fb01ac025884502fa2e0c661941f198e1f4c18c417d8096211403580c102fa15941f58ba9283e21a41cf81bb0e82442c23d87db16ee254489f8b9287d701ac0258845000e507c1f5877302fa11d426684952471133602588450182159464e890112061b441df8433073e13a42c285930c6e06ec6489531221612d43ed87e9190511d6025884502fa11d424ac74f22160e7c8de43eb8ee6012c422817d19320fac68e448d8972519a1f5c39f0f610f0631e85fd0ce90dee00495a886331dcc637417d834606945c14007800e28c43b9835915f9001e035837b07822a141f58007108a0304ac787db221605f41ac81b518de0e9c1e2831887d70dec1e08a850a3601ac5c181a302fa1cec26643c180d606941f5848d1776001c422877314ee0f041cf8a66891b2904a0f8ab10da21dcc5e343eb86f601ac003884509622baa1bdc3eb155a330c2468aad00d615945d4877319320dec91c44438a7e154437843eb87d60fce43e848287d7110c0358773092a0fac5dd8bb9075a13741f98a7689bb230c0b387a3096213360258844892b1dcc24a8aac894f0694a81449992c612b42518cfd2432344a24ac359193112361ac836f1932197c6024487911e22449444483a83e2cfa23dd0df0f0a48e487c8bac88eb21a423a923925bd11d664d9239175511c601c8096889f06945b3444d87920f9a20dcaaf0e1e2a42208c44f18f50fce1ad8aae87d70fac609835925bd0fae4388ab0878343e455843638e1a2cfa199c41709b90c664d48c2a8623022412c42a78e1a2eb20e6c49d00dd03d60e6870d01e90736676870919dd03d6677870f1a3d02f605f81b480d703d40e68b9b00d60a9c64483c501790a9e0e68b9b00d6077c1ac8aa080d701ac68387cb039a2e6c4a6894b054e2a8442383c51912447c0a48d072b022cac65c806b101e342a153c1cd17360d646448239878a0fb20e6c06b1a1632e436881cd1656015c49f92af19110736595806b1a1632e4368893f14ca322207ac0f519b502f619980bd07cd01ae03581cc81eb03d468341e1817e38ea0e6d41f19b503d6035870d1a1501ae683870f0f0e3422031c34706920fa2000c4b901ea0a2c0008319050607841b1806307e6073411c930b00d603d425c813501760e84314828b093235243f9841d0a7e154422d84f30a0a011426c886d0b3a477c3788685222a19ec34083e304ea5294678423983f60f0400784b9026a18fc06f41cd83ee298c985813480c70d8c1418319054e197425c80f503c24c3c3f981cd00c60fac11c831087d712e407a828b0fe61414279849908b6152c6a485750b66305c1f586c687e705644ba804102690fae2468880857f4aec15f87ba878304ac4a343a18caa106a153c0f509720f3c1534239848a08e41c2c03d28fd0d9e021957286c712e4ac6432f93fe26bc514431ba22a1bba18cc1dd05050c4e88a91e486230c441b5835514950c465e58359149d0a9e32e930e800300041d5865d054d0ae63ef836b06d22952116c22d27ed0a9e31f84b90ce10a5e386870f12dd0a0e32e80f5097212643f985530a0d09d6141870919be335c13a8cec850733646778ce104eb12b44e3422fa9ee2faa116c70f0e163032104c343266102d644f8229045a02d20ffc1ff04120a3c1488eb284134dc482c41ff9fde3f4414a8e7a83c7145c3d141cb8742078c14181ca83c707fc7f3413b8cf21aca092d29900d9012e0038771000304941d4800703c6012c09d806d000235ac0df416382c60594149888c82c70c2c187934c8277001c0f183ed009604941d49535041219bc16b8c4e80970ea4036800703c604941d4948f0c6e1b9c02586e30fee34dc13b8e2b10a9049600381e314ca049431b83a90dce001c0b18e29045e368c1d4813b03c64ccc13a813b2666078c14b82a704f63c94197904a854f4ccc7ab4163824a0ea4373800702764ccc0b1847e84eb0c6c77683191dfd058e6d181250752001c09d81e32666151c42a4125800e04ec1d481e3024a19bc0b193590a6623120b2ce6d1f820a647ee4163824a19bc0b280070752)) (q (ReplayFast.packedGroup 6 0x247c49084990a7103c62af83d100920f6416183750a8a147c91a839b034a15ac1d8870d12e225bc2d3814902ae05540dc878301e2442c27287db0af2127ca5d88fa8b4f149c2d3856f86d2303a2b5c0490e1a2eca2a2c049058648d429cc70d19990dd6161804902361c3491a8d1e8587012438684a706ea01242b383d10a4e0f6440c865b222e259428286ad0d520d54484946123a62ef455d84530756237425d827323a20b0c36e94ed08be05542a244e986aa2dea253c35519450dd61e8804902360f644b1896100d603ec1ba8bab0e1a190468f90df0cb6445c8b587d923a6344c33887970976145c67e437586ea03d2246c17324dd11560248cc90736069450c811b1a360f442748baf0ade14e491a8d210da234342b284a70e821d2c86f85af22723454273848d08aa14ea253c04907a2046c68d8d0d0aca3324253915b18c205242b545afa1be103c27391388ad718fc4b489670ace149c62084d91efa1a3caac937f238914e60248355193d13a60d2852712ce25a40b9851f1786077407986f506ea327c25d95891a1a4e0c2a18d2129da04cc2b28149017606f40bec17d0e810b0e8d9931905850f461e8804906d6359a264c5890b3214e21e8d23507a1126635791c90ca6193436a87ed29ce453a1e8c04906d642a21dcc3d50cb603cc24c42a787f20fec0e6429d8d264aa49c3407d8d261472024c07d053a14942b3869323724e1c8bd919307ee012415386a70a3a14bc176927508b10a9e8dc8149054e0ee4ad6870d140224341d243b9854e56b41d2870d11790e969c383f711d90a9e349922d09910a7603e811b07721c34274829d07a21a9c92f836918110a7615383b9053a1c341b58ab0853b01ac2af91532ac20e941d6806f2aae0a72153c2a7077313a43538ba9246a34741dc856b155a497c1b48c048ad70e94aab85618aca01aa274c56b0e1a1e1c27442a780d60a9c45a88b724ae558462585608ad70d5464c455580de12e40e0455180de15c4431452f8a4a1a54a9f417d8f0a43e203ec07d023605f438688b306aa14bc48288ed0a5e0f641aa855101f514be136836b15590fa61f490f4892f1a444d8417d80fa046c0be8693270e0fdcad6826d06aa147424b44eda70e0fdc8dc86930ace45ec15084ec82fb211404f806b1a3a331c2b280c102fa442c1b587db15621fa467f8603238613a61aa8c9c80fb01f408d84e90d2609b40ee80f30dea46ac2aa87f689d30f641aa80fb06d61c344af895d023a2ab203ec5750236027c03e84c10ace1a4c8dc826d03ba03cc37a85550fee1bc4376808f0e5e04ca24bc6930ace149448691e480fb0dac03e8ab088eb05cc0ee926e88974ca4a188814853b558492b8643053a21946258a988827125c037441183ba1bd2207c56b1871046e207870d0236103c66484bf0ada0694368856302a6456c3a0879108aa1d143de84111a2a42fc20944118236103c66484bf0ada0694368856302a6456c3a0879108ae3432207c11b073213a42b183d91a4233342878153034a456c3a2910b0f7a1f6c267857907fa127c2078a1d06d62adc43988fb1a2e112c682440f8a0e34421a7c1a3034a2e1a0cbc2c9069d046e2078475032e13a4386852f0772068c1ec83a52846104450486850e82147486f8785102e0f5c6388c3b02361b44696452f8a5e0f642d78369275116be353852d0c0a548c364867b2916446429ad3d1238914be3868b851ee22de2228c0bf1d21103e23a819709d2103c29a850f0a5e068c2d7942326c2323c3428c3508a116bea118c748a5f0d545be440f8d4e147489e8685081e068c2d7850f074a14bc28e45af9a06054c1d2874c881f2ec40a98ba11a2e31245cc89ad0976103a2d3c08d2389152e35286a10c7115160788906832f13a40cb8474836b03040da43838b960fc41c14197832e040c2a285510a961c3426445518a8a05cc29686a7079e147489e89ba8a97158c2a5850f02a6312465f936128561a1488586c50fb6180c3f48cf88a970d5465044c986aa0da45e741978992065c0b9852d0aea152c35383cf0a3a44f41a7835321ea242c1f4c3e901fe42c22a5c70d13ba3dc44f545458c0a497c91685c10a0a1a8434889cf0a7321341fd92b300dd14de0638a0a832f065c28783a5099227bc0d288110d0a14741aa89e08993132403ec1dd01e60a2c03e41b5985206d223ac4e90a6e1c341b585390d4e44f423a453986d614dc5438f7114f114de1b58a8b156a06941cd850f0a5e0694a9c85368a5f1a144084451aa72321a1f5c6030a520bb422886730d1a177442b411d82e615d429681dd28a604740d68a60832f286c0a983a51996065c5d883eb0a69065e4b6896b0a5a13240b981dd01e6074c8a081ad176a065c998852e8a6f2a9c61a8a9e8a6b2ec4a118ca080fb05cc2969149090a562c03e411d82e614b4353911913b60474263814118050f861e783e089d31b543c38b5f0a6a054c29b850f0a72068ca1191a109d2277a29cc50f02a62e1c4d581a50e762e7a29ac78716be14dc1d286d52382054c2878563246a14d4a11926b192a28f46464535970e2e9c29a8b9e8897105c22545378f0e2d7c36a8baf2846468464f4535947a50aa297c17303ba45040e981ad176a04ca290c60725c5141e25880c12869116e22d920089df1f1c31644139a1a297c68040ef8826) (q (ReplayFast.packedGroup 6 0x15616280548ee356746e4476b8216044471b40ab8cde02ac6108242815719bc0558243248a090c0218671024655cc12982e08157090c02194c901561da606c80a905c11d96126823320251d761188dfc8e9b12d4037952684e3381c7118dfd05de1de43ba876721fa55e210ace231bfa085470840ab8486010c3a680dd01b202ac0098019003a02a43ac8227048607dc94580fd04e20f0c12481e91bc51d6e0858de28eb3092c1248e1e8e9b090c02194c901b2004c054874d0cde0b8c94583c312551d3612182530cdd1cde7038e211082374218bd0371c3e423c4bc8ee48487090c39b82c70e620b1c38882438e6e3f0c18b82431c151cde18b82c70e6e1d3411e82311f491d36337868b0ce11ce639c8def049a3fa239cc241047e387a39bc3170e6e09246f74737847a0c5a399c8e7047e08a46fe473182563dea18bc671058e0c5c3988e0b0072250c05687328e631cc4338471180721c4239acd2b20191cc618b8943058e02b43988e2300721cce09680d88e630c5c1638731025e04b46f14731862e250c16380ad0e6209e406c8025007201146f78e210df218342d6875c8e6301b4a3680390e5f37bc1498e208e3f172c2e990128e3b172c35e83e30bd237fc1774719a01e07bc3ad877722111c4e306875c839b0fe40e6469588521a5218bc66f058e0c5c3384705a11a3fac08b802b00ea108c21385ed21111c0e08b810b1dc51bfe0908f6689df04841f7407187aa03840384317862e13bc038872a8deb174c46593c080e31cbc036829300e11966306865e89df01441ea827901c23f0c82b802b0df21d643b193b281c309e437a84ef0dfe3ba47f686590056038437c46ffa9ca1d943b1875b0eea122c32c8ed08deb42447f594e50056383437c44ef84f21bd47f28fed0b561834a7284ef0ec91bd613c894300561be43ac875b0ec61ddca728d2b059e420218bc31707aa1c74395804f928602b438f8fe51da200b402746b78e323e9218bc279062e1bc41ea8943015a1c0c1ea80ad0d6e413c37f80d90d9301041918f268d6f1b2437a82c90e250c5e4a1831705963e9218bc27907aa250c01586f90eb61ddc35b8705200d01c618b80dc809f013c08583e305ea1de43928071030e38ac783472f81ba04bc7cc472b93923dea38fc06d05260c8c7158f428e3b048c06e4719a00e0a4c80a46f1a00e3e9480a8ed30de2122a389cee11db23b7c0f780e11a551c4698f89428e0f09e44a182cb200e3e9480a848b0eb61ddc382cd2b059e4032381cfc31fca3b44085802d0cb2013c3bc872500e2061c7838f59008204bc06c46ff825e3b1c37a8f7a8d9300ac844904f1dc216b41f186c88deb07bc378c75b0eee1962364c10b04211ade16589428d67041c9b344d58b862132178c10f272e0bc426a93948d17016c12a868a8d5716fc0fb893686ef2cbc1bb8b128d3710f48804695805a169447792ed27751a2e01c812d27d516c623385b08cfb00b49c984528cc3048c98e465fa9ca1f542a2465982160bc2323c763042916f62de92308c8b337467583ff19a9190672c82911eb118f601c8a5c8c3f050499845fd809202fc06389f28beb55dc0ec45eba1d248522f1cc2f151d1746237908689271a4c0ae41b5829a06d214bc4b5052e124a2e6c081032914d62938535228517067059051084e413a103c20700d916be70581051db101261b680488b4f184c028856f8ba6085c3ea86448a6f02fc29b45618ac615822b5c299130115162e986468a730db4a67441d8382107215cc3d90571147e14c88ae89930fe426444e9856235aa253c6a11839126608f87a488ab158c4254453805a210a218c007162d0f5602291fc87a3495c32686532ac201bc88a43b38a56564a1d8c6931fa507462b881d0875f207c229439b91b61cba1ccc2b701b90e3e0fd929c86eb208ca17810b11e50a5e28286ab2441046e0a4942a81e31aa488b40e587aa2f02024c04901ca1154664839b034a046c69086d1052e03c43c68749237a343214bc0e5009234341f1804901ca33241cd811b1a420ecc36881a508aa46f43a08785071e0be41c8881721be0f440bb810307b20da46058219219e0d441e7869b175e07a437e951b29aa3d9430988ce82370124072811b1a3633241cd845512d2259c1ec8499193e2d7c5d784311a1903c602480e51992327c1d78b4681cb012408d83d90abe03c40728cc5108a01ac1cd81a5096246f407a87412216437c3ed857909ca44e45af8baa81cb1c3414b8049094e2d7c072429781ca01248eb8539034a0a5c02480e523ae1c341e883751a0a49442b74375809203c43868a1d0732157c3f487db221646f46884297809203948eb829707b20f44a1c82c382e6055c0aa83cf0f660884a4e40e580920f6407881e90abe0f441cc82c301ca247c4908b8718e61c348758ccd029249fa072c3d107b203c40f485270762445c28491a907620f641619117009203c40f483b50ae6159c36a8f810d520c041ba86ff26560d3c2af915b0e82437c2748505215a546c48489df01c603945de958519290dd686e83751f150ec602482c3076a0f441cc856707b203c40f485270abe0f5c3868ca317660bec8758f8b0292559a161c04907b20b0c91a804907321c34024834f07b203c40f483d117662874a6683b100921e0c272873b1a210dd617d89088587) (ReplayFast.packedGroup 6 0x211e01592048ec308ac11d8943058e012c98f8025008a141c06e86c985a20386163804501c1141e6f7872f1c3616b484d87610e4218d431684670c1a38743348e228477250c39980750092231c1168e310fda1b545e08be317ce4474305823b136612ec433423b80922fa428381a513ed08d64a182c7046a0f9c1f78fc30d924c7c0978866846b4154399807500922fa4463822d0dde38c43f686d517c62f9ca3b911d209e182c23390510976211a119c23b046a08cc70f4871a00e09246fe486785a219c2115c22b10ce21c46fe900704963084809487190ce092480348678456219c436486f80ea012482a8e0b20a23a44089846b13e521b611882371c1508ae1159007047a3e92115c22b04623f0a013c051004d21a62e186ee90cf00f4a3486ee90cb39f411b8dc8887f10fc19548639c4211ac6e44861a00a08dc703485999c233743848cde8cab195418d485793f627f438489f890971fcc0248be717d22f8c423cc491365210e8e48e3123a120de222832a8d971ea43658529013920d69a38831942e08ac6f7442ba1a2569a212c4250855014e35e8052885710ac70d4425884a109c70f482786160c8c79a47819c621e02117c7df05720dbc54a422d845a08ba40dc819211a206c7574823893a12f21a6c49d069a12f240dc46921112066a5f846b08ce3aa23b7c043248a037406c901b04f202a4307876f1db1169e1688bc080eb169c39980751017195c32e8651101520560f38f7a901701bc18d47bb8baa18143dd87c2900700a470545a78b4e01d440188151016196c377804b27be1f0ca3494a705a600f42d7c5af1d21205640185a700ea202c32e92af0dde1f8c34284d50bca181c12988a50cf6255c8038813866a410a405c8030fc201d2401c0750cb61f4a3fbc10d1db1169e377873300ea125c2d347f3a7922b423e1c7c30ddd1fa6163812d04b918ce44e870d1109169e03a865b0c661bbc03a87d300964f7c3f1838705d201b424382cd05a61b4c15685a68fc719740258675097a0f9c1f783c90b02024c0f247e18f4a0f9a3eac01d01b1064e0c9818d0a1518ce71886ef0e6601d432d884d0d1a18cc02587d3963a1ec63d8870f0e1a2d123d8cb410cb31c2c5a146338e6638c403a884d0dde1a3432d93df0c6619641c3473383ee07ec4a146598f621cca319c0750cd2196441c894304ae18cc1f3465980ea196c32c47cb8baa0d9cab9805500221eea3e1c943090e3b123ddc1fb0c420c6a1c3cadb070e2b723adc75b01b11ece009800b01351eae2148b108d8f07dc32e806f0ca20f9c1688055294e1b143d586c68f6319a41b38c210ab91eae2fd91748e67250c16382cd015a4b9439947a585a2250a2aec3f10ab91d7609186748eb700e412c46d38da608a411a8fe88da73e94120901289ab07dc26a46bf9f2e3d9c9b38ec68d37421c7709367201d18f675481071dc118ce16d83c68c571af487145a78c56041c2d3462b9d5a08d473e45a79dca08d47694581a8060f9a1f8c11702223aaa1e3c7031c3a043c6e843778eb63b1a121c63d04c507c601e93fe819b11bc235904f0d36414203ac24300ea033433786050dde5244ab98681001a43d2068c01d0aaa0362066c1f100ea090c338866f0d36413c066905501a23a442378ad5165e0d9457c946327c22cb20f8c0cd00ea0ddc337867120aa090c0688e9103e211bc21e904e86ef0ddc56a41f18b7244048e8904f239211bc58e88730e162cba068c0cd0cde0d9c12140cd848619bc338807520aa415c30682270c0e095c12991011c16401c82781f10ba60fc42d580cd07de0f9c1d680d11d2201542378265165e2cb43848b310c560f1c5dd87f515f22c1c56085810da63822068c12f0141033603a82430cde181c129900704ae382c113867120ae033482a40a18086491406e80d9203609e40508860819b4404827860d019a3a442378b2f16261c3c59640cda48a406c2d386f70dea2c7423c847b025e12f2055d43912da24cc38589688007033400180d080eb02ac3374027804e01d2055c243184202aa02cc059012a06341f740ab8156012c0558671097612e431985e50d7e1bbc349868507c6151235fc2430b7247448e4865987c62c72319c6070156012c1f186710bee02ac25c8555048616e42f281f70dde469437986850ace15165898b11162a01e421842c58cb237247108e230ee2386c6fe860d0b5615144018632815702ac02a82c50d7e0f9c3be82c9131609243ae47a3937e270438489bc8d7f1e8c301824322020b1405580550f5644043bd82cb0f4a1afa3d5c7ab1b92388470d83e308de27ca3d1c2c5048602ac02a87a30ce11ebe3bd82cb00de1eca3d1c5b903ee1e8c03787af087a1ec43bd82cb0d7e1ece0888e7d04660f8c1678bc1045d1ec61f189928f5f16e4880860b0bb61afc3d287ab84920f8c4d947a5822239f4119892a8f4716e423c84b52202182c2ed86bf0cb209244c546bf9b9238846fe8e1b04620f8c2378be2858b1814162455d9b92045402642c58156015433882c507ce127c3be8997133a266c35f855d0e1215e44cf87d922522eec86f8991131e48e44c4477d859e1dea32cc1111d623abc32c8e7c8ef71dac6e481071ba10b1605582430c0e44041f185f70b7217940fb8b13162222144c98b1b0d724694379856708620ffc50981111d51)))) (q (q (ReplayFast.packedGroup 6 0x1de487790f70e4a0114028870509163f9c2298fe4806708ac06280250a4217b44a180d501a609e4081807500921ccc113828b00e20234096812b0ce2188439882f70ef243bc2fb82270f02453c0ae80330df23d62038c5210bda040c03a8049044e01c4334815105ee1de48778725008a0144382848b1da23f9c7f2846705e101160228dee82a341547e18e0b20a2413c21385b080e319c40a880711c4207bc6f741519f8611cc70540c582a208ac01280c506871fa433a40c58456250c06280ad0e6600941a1890f261601b4113818700e21cac338422b80ea0124012822704560ddc2838279055a17549c6805380a60bbc3bc87750ece43f430c87e71dce3b949ea85cf000a085a30cd037122e3b5a2eac04300ea0124990856f808609c42b7833986720c5a2b7d0550ede173c8294507845605441bb446d84c200921bbc25b004908ae03a8049004a089c11582570086037413c82ad04e24c8401280dd055a181c30285ff0bee0b8433480430bca01d402487330dde1f5434291a501b21bcc00c856702c2436c34c8679222e2164340865d0e0627d44f88079108909c61388e0a845708d4115435f8fee4142115c259004907be2d6866907aa388c70d871303dd07161bb8f7a830f1cbc70540e19be614249d0404583de386a012c02501c219d40c3835f030e03843378045004a141c04e8f410a524b9436382c6830f0384337804504561ccc03a8049118e061c32686530635061e3378643030d03860228025045611b40e280e08a0f0f9c29686c70f4911b6022802504561ccc03a80490ce20714015435f82620fba0f1c16f03c507160258c21046900ae30185e5005501160e2866f0cb6011211dc03d28d101160e2866f045601141164053a0aa401c8298ed90b42014a11ac711058d0716012822b038a196c116804b18421f0c97382c6838b0094338844510860094338822b045a012c41b8c2100964b94163404590721f0a012c045004a1ccc40541878dde1a4c33a804910962f9c97184b902a62f845f1931b17c9042e82a8e0b20a6413c016c5a1085200b40e24025804a19d4022864304561ccc03a80490dde1a1408592e3009612e45f088c7045a2fac5f18be50fda1efc5f3410b808a009411581871bfa404c11a810b0d7a26fa085d007021604447698e7d0152010c06c4235a00e01d40248943046a042c1698ed2830f009446e835f0456009411d80750e66061c3d186ef07ce529c3be805486bf01d4399822b008a1f840c34339a2261e4a11dd0551c16414c2d080510d7a3e720c3c04917d2231c4d9822d0fda2f8c6248be6808b19bc012c187045601140128669202201d40248dfd200e045c3e58234830f08ac0128dfd200e01143349011022e061a11ad007202a1adc4238fa4830f175433487330dde38c43058187009608eca53856e830f26f441987a3243226e2022c025200e37f41158045046a061c0258338830f01140258186846b1adc03687070de1061e01290170ce240548038dfd045601d402486ef046a524478c818706be1e8c4bb91c910861424866435f8c1a042c0888ed31cfa20fc6b1900f04f216ac2cf4235a02a1adc5b58fa4808b19c42f2822b0e6601d402480450c0600ae11a84b900550116115823b045a028437788430a121abca4890cd06bd00961158045004a1f2c4a1883901c301d402488c70f75009602286030bca08ac03a80490ce2009425c804b00550096012804504560384115807500921ccc11a83398ce2127c30180750dde1a4c34294a70e36001c25e8479058a18644de40e180ea0124399823500ea1bbc3499491000e054c79340258ce2011430185e5045601d402482c7004a12e409783ef00572f845f18be50dde1a4c342807917cd0096115802b0ce20b1c1ea894301ba4c7c01280e10a0e3882015c2c7128602b43388e0b1f8600ac23980d50e5500ae7e1894300560b1a11ac8c70db61bbc349884a808b011411a85b904560ce42368669009615be03a80490d921c6c40c8be288db08ac33884bb23a2012c050d1c9045901160228235045601d402480a10cd20ce42ae89b313321e8a19cc367046902860508045046a16e4115873300ea012419c805508da0f9c167876b07961e8a236c8c7045a26cc42192190f5d0ce611a8d63055a010c3b440a1808a08d41158075009238840508669009a0ce402a87710aba218c4d982f107ce0b3c6e8433980ea01240218d6304f20ab4138c2ef0eea43f499087368143388c2e980a100aa1dc4a86846d1ba20ce41678e188143358c13c82ad04e101160228235014219a41b380cd8e8e0152050d055045601d4024867101423a44066804b17c50286091924505c1011670582350456011405083e70cd2414470582db1db2043432d87a2814319a41b3886e808b014482a90570c1a011482680a100aa3a441678ed9020a1e8c37b856e80e30b1c038867088e741542d690570ce2048c06f8ed904f211cc9dc40458c1a1bec2b7402b8056415405680dd01b209e402286f916d6413c3af90570f3619a42299050846b08ac3b0823500961b26399807500922fa4463822d1c621b545f1911d0c16486425d8be50946423211ac22b046a1d84710887707ce0b1c4a180dd0d924c7a43bc2c7128602b403a80491366045c06c80dd211a19a40704761845608d411d876107cd) (ReplayFast.packedGroup 6 0x1c638489fa806f2ba48d284cd0635009e8e187a904490096012822700ea01240139015200e01c435a8037015e404c12d80d500aa39f44c682991da603343b640d5a026168412d826107ce0fbc803822701a900de03886b5004e40548038075009200941138037058e39f414c80af202603342b5876d20223b4c7b3893d0e6903362d080cc815f01c4302802480e3009c80a900700ea01240128227015e01c402a82c71cfa0a6408590130b42263435e8ed30eda03363bc87770fde1f1c2f785e9084603349ca410ba02a401c73e8299058e01d4024822704ae37f408882f70eee1f1c028918b08de0334808843d201d0356095952b200a042c14082db0e3a405a038c0af004e405403a8049004a089c06a80710cea19bc096825b2a560f9c16d810ba00e40141408ed30e2e2102038c027200e009411382571f4a1adc1f3807107aa1c6206ac0271bfa02bc80a9007004a089c12c83ef07ce035409781210ce23b4c4bc82d1200903560128043004e405480382272a5640144bc93211da502be0139007202a01d40248025015e00dc02a82c71cfa095c809866f05a61af4769810713f614840668cde806f009c80a900700ea01240128227006e404c2d08377248a4014140860f0b3d00de0578039004e405480380750092009411382570bfe181c7d286b70b5a03540818211081a00dc80740d5804a02bc12b8234815f009413080271bfa405480380750092009411380af058e39f408882990c0e0bdc3bb87c700a203362379101201d02be01280271bfa096402180af01521bfc06c40af804e40548038025044e3b4c4bc9245200901de098867480a318c42be8634805b4dd43794027804e012c0138025005a0b1c02a805104ae04e2028c025288a0144337802d00aa20e401340538ef616ba028c02d00aa01444c6802680a300943038027005a0b1c1f3825700aa01d40248227220201443bd805305ee1de43b3806d005a0094163802707ce015403a80490e66219c33482a704ae1e0439f81ee80a71dec17a87790ece0b441564051a0aa382c7488ed900a204140298669097a054482b403384f205ea016c025044e01d4024803300ee095c01383ef025600b203bc033004e009403b825a8147054c7834033804a5114019407784ae250c1f780ad02564b92019c027006605a4013803300ee19bc3f1802480ef009412b871080e3219c4a14053a0aa414482785c10cf900ce03a8049004a089c019867504ba491402981030a42048c880810b05ea0c5c3bc87750ece43f43c9873680a7491402180dd01b209e4054856e809b145c4004045a8b61c02019c0250c0e17b4013807500921ccc11386ef0c96012c06e827927a60964021924501b21f5413883ef07ce02a4057878100a2179c1e490db1a6e07948d180330cd2208a019c071078e0bdc3bc876701a900b606e9245271a09e4029402780ea0094113803300aa0b1c02281030a4200b435a860511aa19bc88080270262049c7bd8077009a423c77384952111013614c86be804f040c08582d3004d00c62d285e8805b01140818033058e01d40248025044e00b412b86750262049c9ce821700ee1afc0248299018e0b14847402d804a01341304027805a0124066869b05ee00c43bc87770e4a1cb410a80270852423c0518ee4842b387c3598dd0819b1dc414c80c7211e213c844402d9d5a3abc6e4802d1d51031639180c4809b009401980450a420b1c88080cd0cd215540268055097220ac081807500921ccc11382f50ef21d9c156806d03df089c377864b0f024f4c2f390db042a0144a7281ef21210ab606287710532539484840c59b925394758404d858e01d4024873320aa3a44827846f10b21bbc3c087ed296a436c4098c78808b00cc0128045009a0312115c04913f225fc422814d248501361638227045648b42e1866f00aa0b4c310807500921ccc03b804d22ea20f40608928809b44f492f804c845719bc02a867505a608aa03bcead1d5e38dc35e85a100ed08ae163807500924e7410b822b0c7a0ab408380c11dca0b1635e8cde855b3ab471b86bd092908ae4f989fb0d7a423c2e88eac842f41548298e910c56413a062c04508d901360f580550cde188433a807500921ccc25e842d0ca9011601980250c0a181c1638257009a0814022866900ea01243998227220212f423c80c5058a20f44fc89fb0e121e044fe94b50a71031682a8e0b018a415a022c2c700ea0124437855d0dde482c022404d804a00cc16382570c0e01d4113806d009a19a42fe84bd1d5e3724758815188f2031630686f4809b0b1c12b8075009221bc2ae91e7008b206c4f9403380ea012401282270456040c29080c504f200cc1569101008a19d4330812d02160c5c19c93671ba10116012822b0a4203140199101055a09e408180750092089c12b80450cd205440908f7b05ee1de43bb87670f8e01347cc805103df4ebc10b404d9c42381c70d804d0c1e16ac233862e82a308ac0628033055a009430280450cd2095c290910104f2040c03a80490e66089c14586ef0f021bcc2b390db00e20bdc3bc87750ece43f439b805101ab085c109857b0afe0cd42cf906880e341547058ed92036414482787e70f2a114a022c67102460b82019c22b004a0d0c11580c504f20094290810300ea012411385ed0066047c091815105ee)) (q (ReplayFast.packedGroup 6 0x335a1afc025068718fc8fa422583f600940559169114a18fc03680ad0fa6085c0248eab1d52216442b84b10c890546012863f00da08cc116822502a2085c114ce911cfa08a473743399a920e843054225845a009431f80b5044a02b60568dda866b35dc6ce82911a8508ce012863f016a08cc41a80250cd6186c06882b5026a02cc13b40d180da02d401280d107b219ac30280dd062e0966062898b018e26da068c603004a19ac30281fb11e2057c5f180d1298a2f9c9478be0846709641194317862e0cd482883f11c390cd608981151c1508ce01288350cd608cc025863f0f4601b418a8387017e0c5e74883f11b910c560258138849f186c15a82770166014a119c83504b208b2073c63f01ba093a018ce911d6239f40188e9f0c8e1faa05ac0b5004a08cc01280b501ce511412b42f18c0a180c04c4233807a029a07fc23301fe401a163c0c7018909c601282578c7e4cca0e9d04f08d2414207fc2330eca37f2073c0ff03a603fc02580e68457391475484cb1d650406436887081cf02d4073803d004a029e31f80a680633ac47548ead0e3e1af401840e781ce098408040e78202089c11580ff07b2009405a82570c0e19ac15d863f220201b413882f50ef21d9c9ef80e7055b272c72f87090a6d09c67058e9120a222fc8274101855a009405a82e1045603fc2df863f00da0834004800b007a09c43d1838705be0f2405f81011d2211e41634271846647341389004858f3ac473e8e831b92184c32f42bb8aba382c748811320a10ab6012866b016a08ac31f806d27e60ab43d183870aba1142156c2ad00d908ae01280b5024f0aec06e40ff804a02d40fb812701fe15540e240ff804a02d409382e103ee18fc8e4806d23a601bc07f81e91cb9049e05a802505c208ac08182bf044e010c1628257024e19ca162c63f00da1f4c10b8049018b3a440628e7c808718fc0218c36857f009431f806d0b7e20bc106822d007a085c43242ad90da2184432827184fe401a115c025016a0b84115863f00da0b7c1388257055a19ca138c2df004a02d4170863f00da09c4156c93d1cb909c60128235049f18fc03687d3042e01247488dc907e2215a11ac0432b6108ae012882f045a089631f806d0fa6085c0248e9105d2215a10bc7d30092031c42c421590ae01243e94169825a19ca05ac169128e02d4170811f04b107be66a84a119c9075e09081c883a70f2c16f4045977a01120b4c0b5128e0b84054875a816b05a44a380b509de0b820e2d1d32391061e31f802482d305a4012417b8b7646320b4c139128d054609583151eb10346116815f0c062fa45f184ad17c102d601282e1016a0afc0a8855501ee048c33985b30c6e18fc03681cb274e057c92b80d116c1057e02487f282a302d415f8025027318fc06e410b8be622048ee40d58da6401c9b59052816b0094170863f00da4aec05480b5023e376a05ac831016a3e92068c8c90e1e2332066d11523b900fe06688c917f623c425784a517ea300420b95970a5200fc46040cd8e1a2ffa03ad21d0c5901c609781d2805b1d64829824f1c1500ae39c8fc31c16091c8294025804a00b401582d707cd00b6015804b0059013e16a83e6805b009401593e3005600b4337802504a6015402192af019900b6012894327c600ae015865b005900a67058ed9209e414c35e8028805b00ac01282d7059a015432e806f03f2013c33a802d025e01c410c807500921bbc27e94092aca057a057d175274100b6012807100560b344a180550086094432e806f05b2013c33a85df00ea01240fc86ef09fa170c26a885701b2469401688a5038a12f469b952903d501c6012802b00e2009401582cd128621a4021820e809f0094015804f04a60b344a1404f805600940278071859a0152027c02b004a0b341b38942806f0f1c1af8e0a8057009433786710056015416385b905960344153804f0976009416382530bb616e4305805503f200da027c02500aa0b1c12982cb0bb601d402481f900e2014c027407184a6111401e945c809f215c01bc0d51d8900ae012866f03f200dc0388555009e00ac2ff80ae809f00dc3388071024604bc25d84b90aaa0094337868b07aa176c2f28075009207e4718802b0c0a2164377864b15d21a142b3810b248a02b40fc82c903ae013c139859d0cf641ac37d8c54821733a466c807919dd013e113806d1c56061c92c804f102900ae01281f90cde01d402486711c62176c03884bb0c1600ac01b9245025e1a2c085939923d220547ac823f1bc5042e01b802503f219bc3388e310bb601c425d860b0aaa4a2c13780d584e60c6a038c071006e00943378e3101a30b2c15381f9015f0b245e04071806e02b4012866f0ce21a2c24f85db00ea07e403886050c0e02ac3778ae901b21a1429f8567097a0104165849d234607ac0e2822a80e319bc7188037004a01d4024866f0ce20b2c15380ad0d16176c0fc80dd06f60364139928b0082216c2ce84c500e207140f581e902ee15d421b8df30c1501c64fc89fd0dde1a340384037804a19bc33885db03f2250c12985b9015e155425d80370c1502be33780251286094c02185b9015e03442ed81f922ce52d41bd928a815f250c02193210cde00944a182530b72010c338868b0bb601d402481f9054e0b8c05781c503d20f3c066d5a9251502be4fc89fd006e) (q (ReplayFast.packedGroup 6 0x110a05ac0cd00320b3432d80250cca00a40a8882f0c7e012c03680b50459033600c82d7059a009433285df0c2a0a2c0148151105e07e431d863f00964664066806d09ee14b42a181db02bd02d605a802a82a30544153801903f200940e28186818b1fcc0248be317c20ffc5f340458056031402281c907be060a0c3c04b0052061c1148233128e01b474c93f9066a093c11682170449093e01288df0d8908ce9998024845718dc01f4229830e01b40258151054e00a400c81f9004a176c3358135026e4fcc9ec8947066a4fe42d9861b10b608a4305808f088e10ec8ea81e6845316cc30d885b086644f43d99484844b3a441208e6e82d3251c036820d21e6002401e928b005a02920a8c029003200943338135059a0e144a340c590063b62022d0811dbe1a5470c4029818a0064014804504aa05a2022c025005201145318262808b00a40c380c50516089c081801903f200942ed82530b661814303866b009617b4098861b008a167416488a501a205448458ee1210a413c83e847d05ea1bec3ba87cf0c9104c603680190bb617b4098808a83df07bc25684a319a104c600c81f9004a07148b488a502a2034602487b08123381c13d8dee81173f94068904e8053061c062828b00320094025802904a2095404886730262399c23d802500da4aec30d8019011608740eac0250c7600640fc859d007e22941124029804a03140c3804b00da0a2c1138103026a19ac25d8263220200a4052808b03a908960a882171d510756012861b220200640fc821d05921aac01f83e302a2422c843907d0d7a073637d8cf4814b00a40e680a50d7a0f8c0c181c882a319140a881d399b21c2466b41c98b4a17bc2f484290b96388a052cea9211602948194179a34a0bfc25340c580320b34012866502f203141314179804a006433382cd0c7e01b453192bb04a204d20afc1e7039100fe88a86c4803300fc32d8018820f00c4222805281ff041c44940d58cc601bc0fd85a6815b050c17f40838a52106201fc0250c7e00fa018c031010602b201fc025007e057c07f403f804a006403681792576199406a80ff007e096c02580250c76199c16980c703f601b4332861503a645d49d0809d0cae445417641d38f460e1c05f8030839b40dc13f8eac81ff03fc01280190cca098412b40ff80320094332825d01fe01b401f86670c2a18ec025817925763a6418b81fb10661e8c4db88f122ea21141f59493136a10949474179807e03ae02580dc815f2f845fc870d17e900fe012863f003202bc1698025007e057c24c8946807f01b400c865d00de195c0128615007e03ac087c1f702f103ae012806d007e006433280ff015e0b6c333810f020603ac04b91e726f607340e983df05ea085c3bc8e7d1d5a37243b3879283a7074c74841cda0fe3a9c234907c82a3025c1ff80f50c8900fe01280190cca03fc32e80af05a6199c4a381cb04ba08b49d3803f03ae4f0a057c0250c7e02bc01280190c2a199c063865703ee05440bcd115233d0546057802502a2057e01e946e82a302bc0128019057e1994130410f804a085409382ba815f009400c866504b602ba083c049126104060bc958681a309ec81940c787f20fec2094031806238da062c0250c7e01b44a380dd016b04ac0e440af8032009433280d5015e197403780250c7618540fd822d22ea199c33282d10cba195c88a80cd0d86150c27b852d0fe607540f38049274e3e52057c0250032199406a863f00da199c0e5865d02be4e9a00cc025016a022c00c40ad9db20424828408b83f6071490083fb059e0732018ce91021e3aaa00cc031016a00940458019055e16fc130803d2205025e42c88730e161c34686408b816a00949bc80318032096c01840598c822052018c01901aa009431f806d0c7602d430d81fb0116012c018805904ee00740578f4080b3009418a804b07b218fc12782588063022c025801901aa19cc012863f00da0c549fc8335012e009405a861b04ee10fc3d1806d0032009405a861b11c209dc0058f410656016421c852b0a160c1c1c380bf0061025e00c80d50f46009412780b48117006406a8673004a18fc03680b503f608b4478808b020612e425d82b50fe601242b0809717c62fa45f08be717ca019c06385172261025e02482c717c5022e00c80d5016a08b40fd88f11095006605a802500320ca40458103009649149bc82270c0a0b12045c025003202d4157832901160404068408b804a02d400c82af0cd654ac04583d906520c5c0368097044e031415693de812f04043d1408b865219ac18b93790c0a085200cc0250c7e0062041c115020e3b8a00cc0250cd607040a88233016a186c0fd80830bee181c4c682770026002c00c841d0842012c012861b04ee002c009806d056a4fe40fd85b30b3a24641f78097032619e433f879e8107009433581c102a208cc05a861b03f60894219802500da186c02580ad066a4fe49bf81fb04ea10ec22395270116020c45280590a1619e40ff8229000e0e1c3d180bf04564d8c72c42299cca08a213ac04b065609da112c04b0c363d0413b415182a208cc05a80250cd607043018605004a18fc30d81fb08661ecc13b41518466009405a81fb0c5202ac335863f26fe01b40a885f70c0e45a44528225011a021c1af87d3042e01240dd8ea910b219141ff82750d72) (ReplayFast.packedGroup 6 0x5e60bb844a823b4ca408e4171898e05c20b4c501187d057e45c851e82a3159c14e41399216165a053c049014d04c695d9485260d04b6304842a824f05dc9e2410f8abe03140878579249a047e25689f0821f27cc4a88cce821733a43848ce6820f2d7ca0440f982e617d48f540f7912a012449940e798fa012457f40df881e3392067cac900922e42066c27910aa52140df40c7971a012456240c58a1e4f3a05accd300d502be0248a8f06b231e2054c27907b20eaa053c75106ba0d8456d40a5834617aa051c0dd03c201b2050c44f013b439c61e4091a4f22f8a045c14923720cba041c17708360d42030c6a702ee0d4202fc1ab160900a6984802880b71a143499361108901660d181670a2a10d40a6872680a72e2c0248ac2809f278c0248990808b269c0248988808727c40248994807f12dc855403986e62e3a01bc1a316fd00c66f08f83048e3d52016cb4d278e2f52014c029277e3202014c7cd005100ae97b80f880530edc5b84027822638d2012c1bb086100660148019004e00941658031128e00e4054811f1b9d00a600c802700520b640159511004a00dc41782cb005a00fc116863f00da08047e182e903ae085201fc019005600940148037105e009c165802d0c7e01b406e812101e647a40af402b804a00a401b882f0032009c16a82cb005a0b6402f81f929be4a2c2c1858f0bc200ac5e080a111e218fca0d806d0116020c0574037804e00641658947006309c4014c027003200941658029006209444a380392b6100c6013801905b20b5401680310052087416581f9004a00dc13185b30cd607045e080e6806f089c00c8253004a16fc013801903f2480431f8637046a02ac10a809700da167435580c30cee49547418ead1d523ac435e81f30c260e0a018c4ff004a00640fc821d04a608ac00880a6805b006402780268053006401382cb005a03dc03782d503f200940148bc10b7e5232014c019004e0b2c016804f01ee01bc10e82d505b2009431f863700da00a413186730086479c25d812907b60752014c019004e013c165802901ee01bc012863f04320b6406786070262251a016c11f04a2251a014c019004e03dc037821d03f20094302822a804f00940228025003207e40148027005a00dc018863f007e01b4116809705d2030c7484037807e0852016c029004a04e400c802d006200da016c025008a00c401380590052014ca0f802d0f4500de06f8385004900c600c802700b200a40fc8025006e094431f803f00da016c1f38215012e030c06e83e700623a6445d8e910cce1af417581cd1d61016e31f82c901ba251a01bc019004e016401481f9004a18fc01b803f042a0374029403f8cb60a9c0e24037806e049c13140378c6e18fc029806d043a089c131858107ce0a9c33982c90d561f940524027803200a402c8061006e016c01f802723b500fe0128019005201640308037070a024415389470c3607e40bd803f22ea1b2a048c05b059a4fb48e191db03e2251a045c091204210a40454037804a00dc022c029027100de0298059006e19cc24f82a700c21ad4014801903f2009431d863f0c6e095c478806d22ea00ac4a388451d324e844de82c9008a25dc0a7849a806f018402c8029003200942ef82d70cce196c063803707ce4f0c0158615021d018602c8029003207e4012806104a2027415380a3016a152c06e40b5a4be44f412140a3804a00640fc802900b2018404e82a7043a09444a3861b007d02763628251043607e433382cd018e29644a3925f227a11c2030c025003207e40148059043a018433982a70c7618dc27680cd233213cc29494c50699018600c821d043200a40fc80250cce0b3406386150c7618fc8b4810f02f2309c4a34059805200640fc80250bb616cc05186650cd60a9c06280590c1602d40838037105e0ad49ec844708760b8c1a383490c7e45a403684c51af2142a02cc0250cca0a9c05185b30032176c01481f90c06016402d809d27b20bc428e803d0072251c30d82c90b3a19ec5a94059804a19ac01b80c5004a199415380a30b66006401481f90c7e18dc0c3806d1102042c2a180610a3a4ccc0f583e100b1018600c81f9004a199415385b30c6e042c2a1863f00da028c0c380c500524a2c004806102d210cc05382c903d6076c02c40dfa7c6251a062c02501460064014863f01ba1dcc2d9863f25160024009820d290a251a051c029003207e40128255014619943358605054e00dc05ac1c50429028e00c825504a600a401283e705920f2c4a3866b0c0a181c01b863f0b7a01b404581cb014602442138a070e12280a048c0911c15028e5028875141900a605a828b004a00a40a8882f003207e406280a30ce604b401581c50305028e05a828b02a200a400c81f9004a176c2d980a3246a459c94587010012004c354863901bd028e06280250b6600a405a83390cd600642ed828b02a220bc0fc8183009618fc8b4806d114a08047e18fed1da23f9c173847d0fa608240518ce2818b02d41458025003207e40e280b5004a00a40a8882f003207e40e48673097604b42de802b034e18fc478806d0fe60314024908b01162fb437d82c920f9069e0a880b5034e19ca0e4c0b50516009401481510032061e2d985db03f218fc31b911522d246948ba868304de4a2c19f8db88307012c11640cda22a))))) (q (q (q (ReplayFast.packedGroup 6 0x30644f34085a27e279404289e681bb012c06e40c58056012c4d2405b800e016ca0f804b034a0e7c99d8a1d1ee21dcc05e405b81da14b4003850f00960e7c02d80c5003246d4916805724920c646194107a692432428840ed82ba001c287802b00960794025944302a6016c9b0922d0d8a0c9487f8eec816b524411d8194809f0e9c0364043864a3bb2015c04301da0124083802b009e010c076804912220754658404f809200ac07680430e12013c65789110169013e08d804f008603b40248c491955046e02180ed0092329a027c02b01da010c37b804e813f0d04085404f80922444027408582a6345a027c049281202140274043808603b4024809f126a1c245af8938813f027c0158049008603b49e682fb073e066413c81a50abe24e436890f90e521e243c6878f0c7e1ef43a4817d023646e20bec049105207b40fc81fd0abe15a44968485097e143c0a99181099e14ec78b8f39037a1a1c23286110ba63142021cb5f0085043e037881f03a20a9a021c02b0086149c26080ed034a05cc2ba855f009202d4a1c839f021e08540be81d3080e025c25891bd0e82442c3c287db0af2138428c8cf50da243e420781db0216532c14b417d873e06944a887db221646f404b410f805603b402180b5287211d205ac5670d264e1c8bd83f70865010e5af804301da02d407a8c49012d02d602180ed034a00ac024852d016a1d4c1cf80c518f601ac677817d237903161cf8603034a157c287936102a62824342874522160bb43de87db0a0a133c94a83fd093e112205ac043020603b40d2855f009203141cf80b50092282488587db021d02d605a87f100d5010e5af804283ab14b41e891b0808703b40cc863f034a00ac2af8049008603d410a839f02a6077414180970216128c07781d325ea12ec8d580bb0ce2038c3db81bc81df4c6c89780ee808703b40cc863f034a00ac2af85690092010c301875303c221144fe89d7097e1b4439490f90c861e3433687c913e612d422b89f4808703b40158049018a021442289fd0086054c0ea89d721f21e243de8a5f13e5075602d851c83330eaca388018810b14b40ee8173248e0664042817928a606b4208417980420fdc19b411d82e607748a0857502f250c408e40edaae200aa06ecc6313d902f64ef870913c102be1cf801881231a948f0402b8056024405e803e812303b401580bd015e024435180ed0056037205ec09101da00ac1e94091817a052c28d809101da012401582152812069439d8096817b0244024802b03ad024601580ed012202f4057c1d503e212c405741f180920d644eb40bd81220124015855f152e29bc045880f14fd0246076802b03d605fc353820d0c7e03740f880910a4a154429785670d2602f48dc40918092022c353815d1aa2024465581f324861a14916836f17a907ce25984ab194a473c65440918a3601240d28aeb06de1cec2598091199d07c628d8049009e016c0e6d22d06de26ca06ec0490116157c4bf8a7f28561d1488587bd0fb6254454682ed0d0a1a4c8c08a90817b464c8bd845880572eec0e6802b01ba02f41ac83a90c7e1bbc00c839f18ea1c2463986930712001a05ec0dd0056052c0e680ed00da0e9c05e80192216015c3ed83592b1e07c41368c8d0e12323a0f8c15d014503760e6802b01da03741d48019073e0d644ea40dd80560d6403683a70032015c015814b039a03b44f0870913be09b40ae80dd13b238ea0e6c3c5135201b41d3801900ae08e205ec3a7017900ae5dd81f1101207c4076855f073e006401581cd130e0ea4136806d156e113c28c8200839b0e7c00c80ed0abe1b4438483a900da09b44c281cd14f6113c5df8b4680570e7c00c81f101da157c015898703e62adc1d4851900da113c100d10b0fb64934553402b82fe0f141cf801903e203b42af870903e61f5c43589850ace0ea402b806d1c5e113c88587db12a22a74015852323664c6406641f382fe0f1426085750a4a1a9c4f4913f06a60fa487241f181da001c0f8897d18922a0a0f8c39f0032001c0a9815d01da0ea402b82390146261c7b8897a81db0ee402580ed03e2012410681f306b2076a0f9c63f03c209b40f941d580922bac0ea41f382960d640248c6718ee03ec0d2839f185e31e20f8c0490096075c04580ed14de2a5c42e8a7f041a07cc87c87290c7e13d435286a10f12190c0f0866f151e1ef48c88a8d0d822aec52f8a9083ab0d6463340ed8402012c02481d5281250e41068aeb0c7e127c33888a903e2042c3278097095a074c07683c10002116400f94c3028d07c6251809683ab012c10086a703e2083431f81e103a9083602484d7075608261d3801883e346e4a8381f083ab01240ea8cab016a2baa0eac14b009207540a5851b0092082468b8ca726c21a14916836f17c5082625f855f0ad201246528c1f034a1b448c38aeb0e821d143c887bd08c611520f8c8f103e20eaa100c04b0092075c35381f38092012c0eb808b14fe06941cf8019075618fc0f08a8d03e2178c54841f18c7e07848dc93870a5e308a0f0c60325c5076e640870918fd075e54a8709152d07566708d1719b1073655b83bd14f5072e113822e82bf0a640af403faab600fa0e4c31d104d071614c892280a7001c02941c18b3613220ddc6d7094d069e217815880ff01fc8fd4187854246e2089c113117d) (ReplayFast.packedGroup 6 0x69e00881a6843b00444e7421b8022455210bc011071d08360088b60840700441d84201802255620fec011229d07e60088e2483e70044a9341f1802247620f6c01128c1077e008921883ab0044a2940e9802203a20e7c01123490706008882482f300445da416f80222ef20afc01122cd056e0088806828b00442ce40238022008a098d28b0cdd02161ab837118fd010e0f4803580860c8c01a405b810a0c8c02d404380863bfa093c7df05722faa08cc11915a20d5c57a411986d20d54566410f847a09246f340ff81fe29a46c440ff86160c946d940f786160c9475240eda1ca46d40ae40db89e21e82066c325061640ba055c09d05020a34621407380e60274186815f1e35027615e8e8080e709a4140828d061a3a3a037c073061a01ba034c069064e0c3483c409180e60c3c8318ec104fe4102039d0471d4609fc816406f84d23c82034cf4f061e3ce2026c165208e0a44751402182c6311200fcfd9061e3fe200ec14500d1005e00880912229003e0268017015623dc0398935003a220c01588ab02de003c496850f02a6007c49c9153075a446c3c1401f9106054c01588ab1832249a007c00f002e0134441801d005622ac05588f700e624d40fb81fd0d2656b4037809d1271003e00b804d1106007401588ab015623dc0398935003e003c0fc81fd02b2022c0f380211dea0cec77740ab802e01340398935003a07dc00f800f03fa4ca44418159011600ac0f380859dea0c2c7764073802e01cc026837310b901ce00b804d003a1c2449c812706b623da037c4db029249ac1cb879e809b0074387870d0092226c3c388968043005c42e802106e624d2010c0171106007c007815910ba214c8dc892c803b005c07f401b83f607dca418944802f005c02b80af00da07dc00d93730199005e057806d03f607dc007801b00964aec6e7815a8023013403785710b32130c2cd85890ace004405586d507e6116c0878f80802301bc00b865d054e02bc02580db00da0134008813107160fbc1f381cf03c90046026856700de15c41fb801107f6130c37392130806554426f4017815e012c06d80110042007400b93fd00e5013603783fb0b32166c2c480ed04060fcc36a9201296a0eb4a0f80f7010a012401588f912522494456816f0099021604288990e1e2212076c0850156075407688990e122252076c0ab015e001c025806d009e04640428969015e03b403640ab815602161fc806f29c2070407b8085038201bcab0893b00922272042c70d010a0704456802b110902160bc851b03820fdc386883d270e24bc494924d010a22120bcc1c102f2217c0248850838302bc00e806d02f216540e081e504ee3972098c01d026101ce057806d00221624881807282fb02bc03686ef1b1a056a0bcc17d0022005c0bc8c33032a0bc49d0417d82fa25540ef80f7005618ca0bec1e9015e01bc2b8943100221664010858900ae0c0c881817902fa0062093c6af024d078e66e80491659074e1b88be883930e9c1ce83a3160906ee5a680491571023e11181c90a4e05dc358858d03760d4c1a8948b0336450c1f281d30aea07a42938567011e53b20e9c6b102ee16341a8948b0a4e159c26081bb299653b20e4c6b10b1a162c0dd81770a4e13040e4838b04460d440e994cb0bb2142c48a841f081616442c785270ace130495d815b0b7a100c26c86df02aa29220e9c06d27f2369415a8d78839318fc2b394050c7e149c26081770d62176428585dd0cdd06ee0bb856701b9027e04f81d2836f0f0c19840dd8a4e03720d5d2dd079903760ab94c6815f012c1d4844d015e0ea431f86ef0d1a0f9ca2180dd03c905f60e4831f06123c120a6c99d009e2862057c3a903da0f9c1d692af079206ac31f817d036e02bc00c941f009e159c45286970de6213436c866f0ce21d3424f839f18e605340f18cb4836f0ea495781ab003206dc1cf81ba836f0ea400c941f255e1c241cf835b18e906ae1d483e707924abca0f83ad003207b4342819903e218fc0be81ab036e2c045a08899168a4d1434f90a70da21d3c3ab909f0be220841ca86fd04ca0c7c3219299090e460433785c3000e17dc2b394ac836f34d438481b6815f02bc66441f1959214c456241ed87524b420eac89d009e25b20e8c5270e364c64a348402833b02040ce41bb98e20d6c66440918a5202420dbc35b15fd06665878bb7161905f600d800f01b2520a051c35913b900c601880a31bba09347ae411b981600ac56d40a38062090411f8de481431e6487a80c50335016e1868f56809f001c02d941f01420ea400c804f0e1231241cf8cbe809f02841d48019009e016c0038c49073e32f2050c0a100da016c08d8006814301b4a0f804f00b6001c6248d11000e016c027941f0146157c65e80a10ee63232051c02b014505362868b868147028c384829e823702fc076c3a72701028e0158c49173d013e0768773189a06ec05183e701ba013a051c0ed0ee631340dd852d14b6001c0a9805b0206015c1d480a300da34dc2428c25244a10cc8b490a1037d03b600381530056016c08181e502ba510c051c10301450376abe863f0dde1a44426866f0c0a0b041678273054e10ca062c01512a5013e0278018810b1f7439e87db22161f6486f81a3029a059c90a94e3036d016ea0f805b01ba001c02d80c5009627bc0a9808513aa)) (q (ReplayFast.packedGroup 6 0x3dc0bd80cd188a11fc01784891fba01b40028369049237b403a82f30206014203ac77521fa21049c68ece800b1e7c0bd80cd188a3f842448fdd0b5200147d184891fba01d43fa872121fa1dfc42082ef1d9e0f7416a8fd4800b12247ee860f00ea1fd4390876321fa1dfc13582ef000a0d541094075891242cc7ee4051855a3d5a001c489122600bc2448fdd00da3f8423f8c4500063f7c0288fdb00ea0324390877f05e6040c0888f57055a37b2064c60d1fc216a423f862f038a11ac7eb825f003d01d61f18c4480a312247ee860d0b5201d42d14003805e000c7f08fdb0d763114125806d0d8a0f8c2fc8bea8007311401784891fba01b47f0847f07c61ae4334801f08d6045402887fb0ffa1c843e890fb0efe1c5400182f7005609247ab93f51bd900be0c580f7021e1224446830b064a11fc825802f0b5a01b411e939f0ebe43ec094823b0422083c02480c91db908ee0888f91055a385a107c5ad047a4e7c3af90fb005e01b4108804907ba000c7c8907108d624f483941298b5a08f49cf875f21f600bc08182110092000c0648f9108d63b74094907283170c94185810f0f3e12244468c4502f6033411e818b0c1e16b4316418b8b5a1fd43fc90fd21de21049cd8edd271a385a087c30b064a043c1c98c45052609ec83c8343205d043e1858325021e412a0bac175064a0c2c6da41759b160c3c6ba40f781ee0b1a087c29101ed03860d18049072e30f43a7910b213e282487c80e1029201b465582a72372501a070c39700da49ac15340b59afa0c2c6d64083856e038405a806d0106559400783d105710386036869101060adc007810f0556524411d820f01c2002494583d107ae125c16f412180920e5c9b080371021043e0368685056e1a4c0b480832aca0484284818d031605d49d08c572516043a0b4c2c302e201245ea874317cd0486041956500da003c1e883d7005209044ac806d0106003c1e883d70d221ba4349852d056e0a1420a81212742140411481692946042416f42419b560c2c6bd412180da1a4c20a82b701064a2c0c7800f07a20f5c0f48489092e090416f812102521d1a174d4910476066a173d38f14d65662172cd610616359216dc17f01590b1e736830f1cf50ab60c781ea846312e4672410d821a0ab2013cedb022e009a087c231021d0b160f4805a858701e456842c1921603fa15fc67f29150af62b8848e85770aec78683271ff10aee19183251e950ae601483d70f39047e83684b1023d0ad603c8b1882e301e45f4413980f23392054c139028901e60b880a900f20d5402487870e1a2c0a0b8c2b5015302a41b582b8815348d405480d10107122400786a70a5a1d4c11791b52742296c2c286d90212194420293db0a9a19c40b890f501050ae603c80490e1a48d451b42b7801e02c203cc3d9017e122415b835501ce1a9c024800f074a44f459d8b2306d628cc28e91c3045e1a1437085e50212194420281e300f22cd215bc35507b2039c91a82b70092196215bc04916810ad61aa804907b2039c3878b008563003c10e415582aa008a120c3d705c906a62948603097607840d4863b0c6e0902157c50f100a1372137c2770592002c137825a855b316476d81051d2d0a9e6568049161505e60808178851b0b74831828d1d3901c6091807084f301243868b3081970d8c21840af84f2032a036c0af00d90a8e13c838a854309e4912429f858201b214ec279186d0a6e13c9534852f09e46c6418984f20622145c2790545035e13c80d6851309e42a3428384f2228213ec8fd00d909de13c948484eb09e4762420b84f2082a139c2790c4509c613c92aa84df09e4a37426584f2523a130c279245d097613c933284b309e4958424f84f243b211bc2790ffd081613c85c88407081403641b3856e01b20bdc2b100d90426139806c81a709e413b40bf84f20eaa00dc0d300d9001e0038109015e01b4a0f8387017e060a003c24d0176006c12780af00da4c1c95d861b045e093412780af00da02ec983817b0036080c0848259015e01b414d8295000e057478181b3029e2882084c24d255e093c0848245049a02bc036824f01764f8c95d4109815e01b4127824d01764aec9f180af00da096414d824f052a093405d92bb260e186c00d8237009619ac30181f31f922294057806d04b20a6c14a824d049e02ec95d93070c36507c13b80b31d9a042412a4237815e01b412c829b049e0a547d080af00da096414d8295049a093c05d93072576186c0258277046e0cac6f54259849a006212bc2571d1e09f47404257852a0a2480c4255829a4f7c02789bd06ca2772127c24d015e3b12126c057049e012c1268251815e01b402b825904a2095412b4259a2ba559401a425780ae357c6b080af00da016c7ab830f1ec21b9c37086e926aa06fa12ac29306460c941858c5f22ba3e3c3738f9084a33d54191830b08b9093e057806d26664d7429995b8849b015c5324247806a43d402d40eb815e03aa098d3ed026103360668faf061e3efa0c1c1830f45090e5b491508023004424640f9802203e2120c0112331039600880e4847f0044161423980220c6a11ac011062508ce008845880ff004403f422f802210ca0c3c011030d08ae00884fc845300448ba40fd802203f2058c0110161089e0088c4a82d300440b4422580222f02111c01110b5) (q (ReplayFast.packedGroup 6 0x1b41cb815323361f043a58143054e00ac9358b7e82871a24289936081fb00a4244806d001e03443e99409034a03f42ff85f70c0e073c37680970ace5034096c153072e4cec09640fd80da007c014806d045a1f4c0689409034a02b41cb84db281a054c07e80430702025c1b8812d985e041207ec10f015300ac0e940298b6a003c014867b0dd21b8418080fd0ae6447405494b481fb01b401485b50cf61a64182814301fa0be41cb812d01a250240a7c13500720dcc17e8cf4826b075c549412d805216d433d830100da1b3434c830502860f8407ec6e91292149c9bf819a805316d403680fd01a21f4c37486e12812069409a812d0d32503433c814d058a00a40bb9523070207d20a6c3972676043a09ac06d0fa6034402d806d03ce00aca52810e825b1304244806d001e2524293812d0aea051c0b980b701ba17640cd802301021102096c527005205dc29a808f0882066a014c02907ae256207ec48909c6122407e88eb0b6a003c36a86690e0204240b740fd8dd21b5400780fd25f619341d7870107aa50ca07ec5b5001e083200ac00f0012005407e82fe825706fc20482a0816f428c05b412982b203d2093c1270252057407a412984320c42093c00f02c2008c2e680f4816f02dc47540f583d600d2001c3d7005203d4001830b1fe902b623f80ad05b605dc08b412182a633aa06bcb1b08621a242a240d380d2034c14c80e8808f01cc02380d6809b013462b40d381a612a208fc1e7005f03d40178f60822f079c01a4115967a0124676411383f60f42026c04d28ea059414c830d288d0136149830b009903d6192830f022503a61fa8327061a412a06bc28d064e09a478d409d8122310c140838d0139034e193830d1d49011e039804701a609a414083271d81034e039804705ba0c9c71f404784fe0a6482083271e420c3c8168141050e011c2e287c502c2064486940cf82de033606a8700816f02dc86a40c9842e0402062c04928121b9c1cb802b0abe031438486d1171e0efc93587830e82442c27284eb102e1f6c37e85790c860d12062c02b00921b9c1cb8685019e33d49a785190242127c07a86710d2e030e347884c804f00ac0248b8f18fe009c3d340bd82660dd403c801281732fa40248ad881670fcc33740a78bfa264c0618b12814714fc2a0911d0133057c36e816f0e010216053808517d60d6c5e5407d83d2013e0648be88027004c4fe4045802627f4024899e804f009c1da8b8f077631fa013c3b5195d004e00980490e1a266a009c04f108a009c00989f90dee085400281e9132601140a9807d13ae30644f9407d8a5a1d4c8f48617018a276a027c02700261bdc10a807d13c6275c00289930eaa0112013c01310761bdc10a83a5002625fc37b8215039a004c3428005002625fc4228027072e269c19e8992804f004c4bf8845029e27e42ad86f7042a009c342804f134e059ca9d912506de127c03389b3025a047c4f9404f80260012013c6ef091208244c94013802601b40138773041225cc1ac898e804f004c02b804f14ca009a027c24d001e004c37b8709009e02c44ce404f8ee6013c13680bd06b22612013c0a31305004e0138013001e0e92013c02714321dcc1ad89dc804f004c293806d01ae1c243b9899d04a20822009c013029a1c24009899b143201b41048057049a0d6c0db89dc802701b401380991092004c10440999336009e036804f105a26441ce801900270874126400b874e01b2003c0d300ae4abc18a80070032002c036801306421e2a009c2050612095a005c31501a6001c02b8946800f034c00380570899001e0698057000e021c0744007a83e045c35a831500da4fe4025861b03f60f9c08a86bd078603a474c8013001602cc05c80b70cd61b7c37285e70aae131448c81f30bee02640038255004e033208bc31500da4fe4069804b03ca186c0fd801901d202e405b8115045e1b7c3728e5f0aae34fc1478d38822b01b418a8019064207fa089cd750005034e089861b01a602dc05c800b00da0fbc373824d2a9606141e1826f051217dc48c81752425044e036804b1cb903e629380f881d3186c06940878016552a03fc08700fe03a202ac17d00a900460ee8010815f02bc15540d381a601b2088c6d5001e07c4995867b07e5043600781a6820b335c0248b24804f043401340ff84ee2472064c02b15a101ce37380ff00df01cc138800b052e09643738237019201ba039c1050c520a5c12c85c3046e01ca082c27100160414064c0c901a5043e58d802b19e103263748271001609cc006862525f6035c46b80c9017d041631480ff841607dc11540cd9a4634942ab40c982d606c203ac153281901461b6835b003b31f40158af4800b27e40158992800700bc0018005003a56d40958f56803b000c017879f01fe00740b282b3049e484a00fc1cb024d00160178005000611fc3cf801f00a200740b28135016609da00fc02f000a007c6f68c45022e09240018fe108fe003cada80f7003a059430d80751fae47fc0c38e6480eb11a40898263136d00160178ded000a3b3c3cf847f0006014407b810500ea37b46228165049219ac13186c520ea26fa03ac79f08fe000c02880050266015c00180bf0f3d0146274839b2681001600180050726048c1304005988a000c00280b304ee058a002c01d07260a72001c79f0006) (ReplayFast.packedGroup 6 0x274030804f01422c64001802d0022004c0528b110966070ca9d40a5a4f20d6457a40618142000c030802c813b02fc24481e1013a345c58840a180060dac0248a330e1a28da027c0cb167500b615b8003072e013c05c81bb058600b42af80792aae293a027c083056e000c0ae8397009e01e41b78a288107000c136404f809e020a045c04900322a4c0a5836f06b202e463e922d24f2185c66a852519d6012466e86e7036a004c46a80ef0461020e02480a103ce020c01a8685011609b47768ef3047a05a2050c04900c1020e0f3837c809f020c38d80490032099c045938701422f9c527804f169a05c42b1850f014a079c0d1885302ce016471d80e31de60eb49ab80670266454c00940a180920dbc00881e71de6092c1248efb18423752041c00300310186008836f009d007624980038562000c12680828007018400e8003023a077417340618562000c00e81730a5a55943a980a080ab1d74241401d803a012c296800f010610440ea813f028d007600e852d14b6000c158800f049a02fc04186930dd21b9c11a8c4700aa02aa00ec52d14b60ac41268083003a4f5c1e78b52803b0ac4126800301061a4c0578061003a0462057c003001e0f42041c003017e020a04ec27916250076024802b003a33cc1538f7119d502462a1895a80070ac4126851d0a5a003c8d880db236a1b148ca86a10122253c84e81c10a8602742088002813b46d4350851d0a5a0ac436291950122253c04e84890d4a003c2fd8abb045e02ae69b90990212120a04ec2b1049a02fa048c19b18420c0423f40698d1e1a5c0a2405f80be01a2023c07301a602bc023407182e603cc0ee914102f204ca035c0910156027418782990519017e0748281030100b603c802c80ab14b40b982e880a7014ca0f819880a721fc02980b100a648b4302868d0d22001c33787ad00a9014e567877306ae2bca01bc10f06e60046514802b15250006002814900da0e5c00886d5000201e46788b1b2342009a000c01116be000200dc18f005d0006002800109120044aa98d3702ba14f4160806d00f2009400d81e9005e45740a082bf291605dc1d9812703e9009601281a5006d009602f8abe803701b400281490022000424495530daa006c28986ed0ab21a2426885f10fb60e5c99d807916322c4c3cb916b1629006e1cb802500a601ac6758431269e128c1bc4011800a0524036839701a21f4ca0481a50022006c29f8567281a025c99d87d3034a034467a8cf1171e1b4462483bf008a4bcc09682af038e042c07183328037004403680d128121f4c0d28001000a052424483970dda1b3c36b948b003633d46788b8f0ada157c1df926b0f0600bc3a084e709d605b40f490df0f0a205c3c88103038e0e4437e84811c4d006e03680110002001424486ed0dae522c08f80d1003601c4a06840302ae47f2038c0d12812050c3e94041872e4cea00dc06d0022000400284890dda1b5ca45811f01a250243e981a5001e0e5c00d80bb080222a4a0681cf0a4e16da00dc06d0fa6122407b80970182011433888eb0e8e0b4c0c78136802301b406894090fa60694087801101a21f4c1cb856726765032008c06d0fa600ac068810f0912000400786ed002204540e7401180da1f4c01580d1021e17fc0e94001800a1224036800f072e1ba43708001017605ec02088db016a03443e99409034a006c2ba810f2146100410d940d09a617640fe80110cd2189c84c855300e100462ba88db0082122400786710c3a55440089098803701b4002800111b6010437086e90f32006c0f482e52146036200dc06d016a0344a0487d3034a001400080bb0b6a1a140a48489001e0e5c04b8565037a1d143de801b0ce2030ca06919b230233c200dc0050002006cac1806d016a236c020817b0dc21ba42448669025e09f425c81230976043409e80b7045a514469492ce816f00143cc806d0bee02dca0783d705c502dea5b813a816b000406286e9000a236c2b986e12146560c2ab911d008216d405a860b01b201b4007916b08c2566c97d94b5282a00a401f40b58912003c0ef90990976566c33840018dc21ba42da80050912003c05a854f0a9202dcac180e5000a02d437084890a9e152437480b72b0623ac09f81a1029201b4007839701a21f4c04b810f005603342fb860719aa03ec06080450002339407780d681f701b420080d7a81a04240fe40cd800a02d437084890a9e152437480b72b0601b4054c0d1021e02a43e940c58b6a003c07240b5800a1e64244806d11d60314281850101f615cc2ba93cb07ae02d2062c6e10dd216d400780cd01ae03142f3951f0aad031603687d301a200140a4800f018a33c407e835b01cd03f6068806d001e00140a487d3018a33c431287990b6a122407e81158bee074a07ec23302ee03ee0cb835081af16d427d85d70276067c11140cd8dc21ba42da800f019a13ec0cf816e8053055c0aa400580f20012012c049022a1c3c59d400580da00a4056848901fa1b54aa98005022a0094675806b086200ac02191c1070207bc1ad82bb01f619a4a5a400580da00a405680051636043c1a78cdf0086045c1c0812c800b00a4160806d015a122407e86d5223a554c2b9847f001e17941b9815316262c6451480d7008600148eb84b106020aec2c385930cfe10dc0fc84bc81af47041c080d682a7)))) (q (q (ReplayFast.packedGroup 6 0x82014c06d01a25024a0680130fa60d440bf8042800b00c4000801b00da003c1cb802901a21a3c2b39409005e00d410185f700d200fc01b800505f2522c29a814e800b006c03685670fa60344002839729020d2c1d6865105c219c449e809729da49cc2b28149026a203401c403781a2003c01b81730a4e08fc0cd403f80da034401f8051021d00fe036803b01a21f4c1ad8cf501c22e3a01dc0d103b6039a01ac5670002074400f4029806200042dc86d5223a00a430586e9005d00a636a911d000216e400782250062006c03680050406181c1d792350ace044403491c90132117c27a94ed007e14140079249005224f403240318062006c036803501a21f4c009940d2812069401d8043834a158c1cb81b926761d043a28cf519e22e3c3c287bd0da20efc152403b81a250340a687d2806b000400785b9000a1b54376865b014500c600085b9001e159ca7f86ed129e17dc0e7402f8002148c3038ae4804f01e4675401b800201cc00280bf0036011c02f80010096062200dc0bf0002006c0258398803700040398005051601aa009c0110035000601d802f0092122403680050026004411680010cea23ac13e812f0061004e0248027008600d40008489000a23acaa9861f22c60014024848911d600ec013867500aa5454009827d2606171a021c03b004e0124244806d000a010c08b8003000219d4475827d025e0652021c02708fe00bc024806d001e010c2c380e5002202a2021c03b00921224036800506020c148eb8011000219d402a88eb025e040201dc0270092122401d8043006a000446e4043805e0124036801100b900ee013804900da03d4021800300020054024806d004e03d40018060806b1a8c076402f804e0124017800100061804036800f00221a8c07680e5022d00be131804d009201b401781eb03d20634044808100921224007866f04b60b5c16c815a805f0134013804900da00d4017803b028204a40b08093004e398436280490912003c337825b05ae03e49b6805a809b0124244800504fa19d2013c049009a015c08180010912001433a88eb04fa04bc13180632aba060a010c39719e2009c010406380920134030c00100c1015e024804d0002015c030c48911b9015e02680490002015c131804d009201b402e4057809a0124036805700bb08b4024806d0002557400a81e880af0134024806d0fa6034402b8001091200140078397012623ac3378675002a096c05d85df00b64e04a0680690c9e12f202dc04900da0344a0487d300022e3c67a8755250a31fa02bc049009a0004244806d00ae03443e98675281204d424f8aeb06e633c202bc04900da07ac026800109120014475866f022205741bf8246809b0124036800f07a20042024c0bf01d602fc02b800510a900b667880031525008e024802b0241008603c8b1a803b0444aa94015803a034400a8397281a1f4c0878acb2811005600280d1021e005415195b509061b9c4e1401581a21f4c0158cf30ace05cc06e8527098215d400784890cde19d4a0486430e52039c047801503a2081c0e781fd0c3a06bc0d680232a42087ca92819c802b1f4c01580d119e65024321872901ce159c0b980dd0a4e13042ba800f002a096c131821f05b2024c0ad806306920af200ac00f045a091416c83cf0442056a006c1e9017900160378021000a000c00a82ab00020914166800c804300540368005000608b40028003002a0aac0168061009a096c122811b002a01b402682ab00c200b4002802102e6016c12d81dd048a01f438780b880b70b4c16881d8809b018402e8583009a00b400a82ab00de091402d406f80c200b400a82ab04b50186166802080bb0354010405b800a000c00a806d072e06ec161807903462fac99d8be6809b008431080150912003c0349552805b0054002800305560002010c005000600541558001001900160028b5f000a00540368011003b034401b400d802a12243374005802a00140ae800d00da079c1558489001e09b4000955d045a098c2bb8141005e1a5c3478200801b0054244800f0daa554c34b8109019d001600a806d055600140088113022d001600e800d002a01b40f382ab000a557491a8015055601b4942822c801b005415595650019007600a806d03ce0aac02d401b8fa6034403a4015817e0054371801b010e03fa00dc0150dd61b9c0c282c105060f0c1448174802b006c075801500e6007402687732ac9006e00a922d0499005602b83ed059e0934127800f01d6012c00a83c307920b44144866f0ce217fc2fb8607039e12f42b8849d09f2006c14d80468037008402686e9055100562b3804b01d6015c1f6824d001e0f0c16882890cde17fc2fb81cf0dda01bc095804c801b00b40008489058214f403b800d002a11fc180858d0cfe19d4337865d00ba064c01a4015a2ba006a006c06d001a047c8ae8116801b01dc016800100da0034030825b002a15dc01d80c8802b003c05680f5059201fa006c07709120244016800100da020c23f80f505fe005400692e30135020e2448b69048600ec971809480ef01b4016800104c60212030c02d000201b4244825b00c201dc0f5406180da063c046847f03d20bfc16482cb216100b6036801122a61b5416892528027003c05940118106000c016801100560e5c045401180060284197804f1632) (q (ReplayFast.packedGroup 4 0x1ad4008802d0daa0164013822702a1007600d806d000601e40008005184219bc678801f004e197400e401f856a031c0d18040803b00040028c210cde007401040038002001461088dd00020014610866f0cba006c036802f000601e401287d300020014610866f0c860e5c010801f02165034022933b00f62e3a017c001000a308433a849f003601b4004807900521f4c09a8aeb281100a6000800518422372006c01b00da339466a81e301de33aa002c0050013006c03687870021001600288dd000a19bc33a8001003606cc03680090026008425c849100190086009866f0cea003c00f86570ca207f40e784070979007e00d806d01a219bc32186750976025c00f8cf119ce0d04082401f81a2502404f80c7027233cca548cd50da21a7423b4013803601b42b380d128121f4c33786430cea00040d9800f021e00ac00a8cf3097612e4368869d012e440466a8ce522fa1ed440e86fd075a195c328807101e642c403481aa8013006c03687d301a250240d280050cea503425f85630012043c0158015233633cc25c87b90da2037c04b4009803601b406894090026503402187d2800b006c03680010b72001412985db129e55cc3058009026249b400f4005800216e400d800f0062001497d869921b619e4106806d01a2004c014803b06b6) (ReplayFast.packedGroup 3 0x1224001c0090f0e003c01985c50006097453185bf04ca18141d28637043a08a400a8007009e0e8c589832f0022029c14a81a91e5a37643d58f2a802300246988e491a660ffc58882ed2602005a001c00f000608ac008401b8746001a00cc107065a345a000c0010249005600082088027000414f4011800209d2006c00103d9002e0008e308013000400c80090016014a004c00100320e74036400780020062002c0010471000e37780018002122400380be800300a40048003000200146108675003601b406887d3002a004c0158023097612e400640038002001401e8067003601b400783970006031c15a8079003a))) (q (ReplayFast.packedGroup 2 0x262001c0110be6000c0078013000e0e9c0024013802600442f98003001e006c002401380120044301800f16262c4458c8007074a00642184005891200140004011801200440e480068023122400940038022000c009c66f001e0052001c0110006003c30285f3002600160848004802b195c32880048023) (q (ReplayFast.packedGroup 1 0x240034001801600140fb81fb0001002e0058006801300240e4400b801203443e9839f28110016244865b2392003446e80f10d5a14fc00581450212) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35588 : (runProg 6 (evenMask 217) (s35588,get4 s35588 0) p35588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h78 h87 h88 h90 h92 h93 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,Z7486,(R u1 Z3 1)⟩,⟨(R u26 Z894 26),Z4870,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1754,(R Z5398 u112 112),Z1754,Z1754⟩,⟨Z2669,Z6801,Z2669,Z2669⟩⟩,⟨⟨Z175,(R (R Z4148 u78 78) u93 93),Z7773,Z175⟩,⟨Z1099,(R Z5003 u93 93),Z1099,Z1099⟩,⟨Z2012,Z5671,Z2012,Z2012⟩,⟨(R u113 Z2937 113),Z6960,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z348,Z4490,Z348,Z348⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5135 u78 78),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2236 107),(R Z5808 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3258 u128 128),Z7189,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4745,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1470,(R (R Z5260 u93 93) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2505 49),Z6334,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R (R Z7337 u16 16) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7573 u88 88),(R u65 Z32 65)⟩,⟨(R u87 Z979 87),(R Z4905 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1833,Z5453,Z1833,Z1833⟩,⟨(R u113 Z2720 113),Z6852,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,Z4196,Z194,Z194⟩,⟨Z1115,(R Z5030 u102 102),Z1115,Z1115⟩,⟨Z2050,(R Z5701 u112 112),Z2050,Z2050⟩,⟨(R u107 Z3028 107),Z6984,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z381,(R Z4544 u93 93),Z381,Z381⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5158 u78 78),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u43 Z2252 43),(R Z5867 u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3328,Z7223,Z3328,Z3328⟩⟩,⟨⟨Z618,Z4768,Z618,Z618⟩,⟨Z1527,(R Z5291 u102 102),Z1527,Z1527⟩,⟨(R u49 Z2523 49),(R Z6462 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3652,(R Z7399 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u102 102),Z7628,(R u65 Z66 65)⟩,⟨Z1002,Z4931,Z1002,Z1002⟩,⟨Z1879,(R Z5473 u102 102),Z1879,Z1879⟩,⟨(R u126 Z2778 126),(R Z6905 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z262,Z4254,Z262,Z262⟩,⟨(R Z1143 u88 88),(R (R Z5065 u78 78) u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5732 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3080,Z7032,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z440 65),Z4600,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R (R Z5184 u78 78) u112 112),Z1398,Z1398⟩,⟨(R u109 Z2316 109),(R Z6056 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,Z7258,Z3451,Z3451⟩⟩,⟨⟨Z724,Z4798,Z724,Z724⟩,⟨Z1591,Z5321,Z1591,Z1591⟩,⟨(R u113 Z2556 113),(R Z6715 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3715,(R Z7423 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R Z7680 u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4958 u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1939 u102 102),(R Z5500 u112 112),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u87 Z2831 87),(R Z6927 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4336,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5091 u78 78) u93 93),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2210 43),(R Z5767 u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3191 126),Z7138,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4682,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u28 Z1420 28),Z5213,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u45 Z2334 45),(R Z6236 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3496,(R Z7305 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z811,Z4848,Z811,Z811⟩,⟨(R u28 Z1636 28),Z5373,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2616 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3762,Z7442,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7506 u88 88),(R u65 Z19 65)⟩,⟨(R Z930 u90 90),(R Z4877 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1778 u102 102),Z5407,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2674,Z6812,Z2674,Z2674⟩⟩,⟨⟨Z181,(R (R Z4160 u78 78) u102 102),Z7778,Z181⟩,⟨Z1103,(R Z5009 u93 93),Z1103,Z1103⟩,⟨Z2020,(R Z5681 u102 102),Z2020,Z2020⟩,⟨(R u26 Z2962 26),Z6966,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z357,Z4502,Z357,Z357⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R Z5142 u78 78) u93 93),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u107 Z2240 107),(R Z5825 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3270 64),Z7194,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4751 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,(R Z5267 u93 93),Z1477,Z1477⟩,⟨(R u113 Z2509 113),Z6342,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3593,(R Z7344 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3935,Z7581,(R u1 Z37 1)⟩,⟨Z990,(R Z4911 u78 78),Z990,Z990⟩,⟨Z1853,(R Z5457 u93 93),Z1853,Z1853⟩,⟨Z2734,Z6869,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),(R Z4212 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1121,Z5036,Z1121,Z1121⟩,⟨Z2056,(R Z5710 u93 93),Z2056,Z2056⟩,⟨(R u107 Z3037 107),Z7002,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z388,(R Z4560 u102 102),Z388,Z388⟩,⟨(R u26 Z1324 26),(R (R Z5165 u78 78) u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2276 107),(R Z5984 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3359,(R Z7230 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u45 Z633 45),Z4778,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u126 Z1560 126),(R Z5298 u112 112),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2527 49),(R Z6488 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3670,Z7406,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u112 112),(R Z7640 u88 88),(R u65 Z70 65)⟩,⟨(R u28 Z1006 28),Z4937,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1884,Z5478,Z1884,Z1884⟩,⟨(R (R Z2811 u23 23) u56 56),Z6910,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z268,(R Z4294 u112 112),Z268,Z268⟩,⟨(R u87 Z1185 87),(R Z5072 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2155,(R (R Z5744 u93 93) u112 112),Z2155,Z2155⟩,⟨(R Z3102 u92 92),(R Z7062 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z459,(R Z4624 u102 102),Z459,Z459⟩,⟨Z1404,Z5196,Z1404,Z1404⟩,⟨(R u109 Z2321 109),Z6072,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,Z7270,Z3456,Z3456⟩⟩,⟨⟨(R Z749 u16 16),Z4804,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1606 87),(R Z5352 u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2575,Z6722,Z2575,Z2575⟩,⟨Z3721,(R Z7428 u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z158,(R Z4104 u112 112),Z7701,Z158⟩,⟨(R Z1064 u23 23),Z4963,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1956,(R Z5654 u93 93),Z1956,Z1956⟩,⟨(R u120 Z2872 120),Z6933,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z328,(R Z4350 u112 112),Z328,Z328⟩,⟨Z1213,(R Z5095 u78 78),Z1213,Z1213⟩,⟨(R u43 Z2223 43),Z5773,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3203 126),Z7142,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4700 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5217 u112 112),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6296,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3506,(R (R Z7320 u16 16) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z4853 u93 93),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5377 u112 112),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R Z2650 u56 56),Z6780,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3767,Z7456,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7533,(R u65 Z23 65)⟩,⟨(R Z934 u90 90),Z4883,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1784,(R Z5443 u93 93),Z1784,Z1784⟩,⟨(R u49 Z2693 49),Z6830,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z186,(R Z4168 u78 78),Z7791,Z186⟩,⟨Z1107,Z5015,Z1107,Z1107⟩,⟨Z2032,Z5687,Z2032,Z2032⟩,⟨(R u126 Z2983 126),(R Z6973 u88 88),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z365,(R Z4514 u93 93),Z365,Z365⟩,⟨(R u26 Z1312 26),(R Z5148 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2244 43),(R Z5836 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7198,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z604,(R (R Z4757 u78 78) u93 93),Z604,Z604⟩,⟨Z1490,Z5276,Z1490,Z1490⟩,⟨(R u113 Z2514 113),Z6406,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,(R Z7351 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3984,Z7597,(R u1 Z42 1)⟩,⟨(R u28 Z994 28),(R Z4915 u78 78),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1861,(R Z5463 u93 93),Z1861,Z1861⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6885 u16 16),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4224 u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1129,Z5046,Z1129,Z1129⟩,⟨Z2064,(R Z5716 u93 93),Z2064,Z2064⟩,⟨(R u107 Z3045 107),Z7006,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z397,(R Z4570 u112 112),Z397,Z397⟩,⟨(R u26 Z1332 26),(R (R Z5171 u78 78) u102 102),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,(R Z7235 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4788 u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1575,(R Z5306 u112 112),Z1575,Z1575⟩,⟨(R u49 Z2532 49),Z6520,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3680,Z7414,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4052 u78 78),(R Z7654 u88 88),(R u1 Z91 1)⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨Z1888,(R (R Z5483 u102 102) u112 112),Z1888,Z1888⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6917 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z273,Z4310,Z273,Z273⟩,⟨(R u87 Z1189 87),(R Z5078 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2178,Z5754,Z2178,Z2178⟩,⟨(R u45 Z3121 45),Z7073,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4640 u102 102),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R Z1410 u92 92),(R Z5200 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6170 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,Z7290,Z3463,Z3463⟩⟩,⟨⟨Z764,Z4810,Z764,Z764⟩,⟨(R u87 Z1616 87),Z5360,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2587 49),Z6739,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3737,(R Z7432 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z162,Z4120,Z7710,Z162⟩,⟨(R u87 Z1071 87),Z4993,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1964,(R (R Z5658 u93 93) u112 112),Z1964,Z1964⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6938,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u87 Z332 87),Z4366,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5101 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2227 107),(R Z5780 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7175 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4728,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5248,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6304 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3524,(R Z7325 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5383,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2654 u56 56),Z6785,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3799,Z7461,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7567 u88 88),(R u65 Z28 65)⟩,⟨(R u87 Z967 87),(R Z4895 u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1818 107),Z5447,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2713 113),Z6848,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z190,(R Z4180 u78 78),Z190,Z190⟩,⟨Z1111,Z5023,Z1111,Z1111⟩,⟨Z2046,(R Z5693 u112 112),Z2046,Z2046⟩,⟨(R Z2996 u90 90),(R Z6977 u88 88),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4528 u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1316 26),(R (R Z5152 u78 78) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2248 43),Z5851,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3320,Z7206,Z3320,Z3320⟩⟩,⟨⟨(R Z614 u92 92),(R Z4762 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u26 Z1520 26),Z5284,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2518 113),(R Z6450 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,(R Z7366 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u93 93),Z7601,(R u65 Z62 65)⟩,⟨(R u28 Z998 28),Z4921,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1870,Z5467,Z1870,Z1870⟩,⟨(R u126 Z2769 126),Z6895,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4236 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1139,(R Z5057 u78 78),Z1139,Z1139⟩,⟨(R u120 Z2085 120),(R (R Z5726 u93 93) u102 102),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u64 (R u28 Z3065 28) 64),Z7016,(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩,⟨⟨(R Z404 u88 88),Z4586,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1365 28),(R Z5177 u78 78),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u45 Z2311 45),Z6042,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3432,Z7244,Z3432,Z3432⟩⟩,⟨⟨(R Z694 u16 16),Z4792,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1582,Z5317,Z1582,Z1582⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3707,Z7418,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R Z7658 u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4954,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1913,Z5493,Z1913,Z1913⟩,⟨(R u120 Z2821 120),(R Z6923 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4326 u93 93),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1193 87),(R (R Z5083 u78 78) u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2203,Z5760,Z2203,Z2203⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7109 u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4664,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5207,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨Z2329,Z6176,Z2329,Z2329⟩,⟨Z3488,(R Z7298 u16 16),Z3488,Z3488⟩⟩,⟨⟨Z775,(R Z4841 u102 102),Z775,Z775⟩,⟨Z1625,(R Z5367 u93 93),Z1625,Z1625⟩,⟨(R u113 Z2604 113),(R Z6752 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3758,Z7438,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z166,(R Z4132 u78 78),Z7728,Z166⟩,⟨Z1095,(R Z4997 u112 112),Z1095,Z1095⟩,⟨Z1996,(R Z5664 u102 102),Z1996,Z1996⟩,⟨(R u113 Z2921 113),Z6943,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4476,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1254,(R (R Z5130 u78 78) u102 102),Z1254,Z1254⟩,⟨(R u107 Z2232 107),(R Z5795 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3216 64),(R Z7180 u16 16),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4736,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 Z1432 28),(R Z5253 u112 112),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R Z2457 u16 16),Z6316,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3547,(R (R Z7332 u16 16) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4863 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5389,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2663,Z6791,Z2663,Z2663⟩,⟨Z3813,Z7477,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3820,(R Z7489 u88 88),(R u1 Z4 1)⟩,⟨Z906,(R Z4871 u112 112),Z906,Z906⟩,⟨Z1755,Z5400,Z1755,Z1755⟩,⟨(R u120 Z2671 120),(R Z6806 u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z176,(R Z4150 u78 78),Z7774,Z176⟩,⟨Z1100,(R (R Z5004 u93 93) u102 102),Z1100,Z1100⟩,⟨Z2015,Z5674,Z2015,Z2015⟩,⟨Z2942,Z6962,Z2942,Z2942⟩⟩,⟨⟨Z353,Z4492,Z353,Z353⟩,⟨(R Z1304 u90 90),(R Z5137 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2237 107),(R Z5810 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3260 u128 128),(R Z7190 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z559,(R Z4746 u112 112),Z559,Z559⟩,⟨Z1471,(R Z5262 u93 93),Z1471,Z1471⟩,⟨(R u113 Z2506 113),Z6336,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R (R Z7338 u16 16) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3888,(R Z7574 u88 88),(R u65 Z34 65)⟩,⟨(R u87 Z980 87),(R Z4906 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1837,(R Z5454 u93 93),Z1837,Z1837⟩,⟨(R u113 Z2725 113),Z6853,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4206,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1116,(R (R Z5031 u102 102) u112 112),Z1116,Z1116⟩,⟨Z2051,Z5706,Z2051,Z2051⟩,⟨(R u107 Z3031 107),Z6988,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z383,(R Z4552 u93 93),Z383,Z383⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R Z5160 u78 78) u112 112),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2270 107),Z5954,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3339,Z7225,Z3339,Z3339⟩⟩,⟨⟨(R u45 Z622 45),Z4772,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u26 Z1530 26),Z5292,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2524 49),(R Z6476 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3653,Z7400,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R Z7634 u88 88),(R u65 Z67 65)⟩,⟨(R u28 Z1003 28),(R Z4932 u112 112),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1880,Z5474,Z1880,Z1880⟩,⟨Z2787,Z6906,Z2787,Z2787⟩⟩,⟨⟨Z263,Z4256,Z263,Z263⟩,⟨(R Z1144 u88 88),(R Z5067 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5738 u93 93) u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3099 u128 128),(R Z7055 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4604 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,(R (R Z5186 u78 78) u112 112),Z1399,Z1399⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,Z7261,Z3452,Z3452⟩⟩,⟨⟨(R Z746 u16 16),Z4801,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1603 87),(R Z5322 u112 112),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2557 113),Z6716,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3716,(R Z7425 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R Z7683 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4959,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1944,(R Z5502 u112 112),Z1944,Z1944⟩,⟨(R u87 Z2833 87),(R Z6928 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z300,(R Z4340 u102 102),Z300,Z300⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5092 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2212 43),Z5768,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3193 126),Z7139,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4684,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u28 Z1421 28),(R Z5214 u102 102),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u45 Z2336 45),(R (R Z6248 u16 16) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R Z7307 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z820,(R Z4849 u93 93),Z820,Z820⟩,⟨(R u64 (R u28 Z1643 28) 64),(R Z5374 u102 102),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨(R u113 Z2617 113),(R Z6770 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3763,Z7453,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3845,(R Z7507 u88 88),(R u65 Z20 65)⟩,⟨(R Z931 u90 90),(R (R Z4878 u102 102) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1779 u102 102),(R Z5409 u112 112),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2678,(R Z6820 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z182,(R Z4161 u78 78),Z7779,Z182⟩,⟨Z1104,(R Z5011 u93 93),Z1104,Z1104⟩,⟨Z2021,(R (R Z5682 u102 102) u112 112),Z2021,Z2021⟩,⟨(R Z2967 u62 62),Z6967,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z359,Z4504,Z359,Z359⟩,⟨(R u28 (R u26 Z1309 26) 28),(R (R (R Z5143 u78 78) u93 93) u112 112),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u107 Z2241 107),(R Z5827 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3271 64),Z7195,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z592,(R Z4752 u78 78),Z592,Z592⟩,⟨Z1480,Z5271,Z1480,Z1480⟩,⟨(R u113 Z2511 113),Z6344,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3594,(R Z7345 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,Z7583,(R u1 Z38 1)⟩,⟨(R u28 Z991 28),(R Z4912 u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1856,(R Z5458 u93 93),Z1856,Z1856⟩,⟨(R (R Z2755 u56 56) u62 62),Z6870,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z225 65),Z4214,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1126,(R Z5037 u112 112),Z1126,Z1126⟩,⟨Z2058,(R Z5711 u93 93),Z2058,Z2058⟩,⟨(R u107 Z3041 107),Z7003,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z390,Z4564,Z390,Z390⟩,⟨(R u26 Z1325 26),(R (R Z5166 u78 78) u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2277 107),Z6006,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3372,(R Z7231 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u45 Z634 45),Z4781,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),Z5300,(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2528 49),Z6502,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3672,Z7407,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4032 u112 112),(R Z7641 u88 88),(R u65 Z71 65)⟩,⟨(R u28 Z1007 28),Z4940,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1885,Z5480,Z1885,Z1885⟩,⟨(R (R Z2812 u23 23) u56 56),Z6913,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z270,(R Z4296 u112 112),Z270,Z270⟩,⟨(R u87 Z1186 87),(R Z5073 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2175,(R (R Z5746 u93 93) u112 112),Z2175,Z2175⟩,⟨(R (R Z3103 u92 92) u128 128),Z7069,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4626 u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1407 u92 92),(R Z5197 u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2322 109),Z6088,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,Z7281,Z3458,Z3458⟩⟩,⟨⟨Z750,(R Z4805 u102 102),Z750,Z750⟩,⟨(R u87 Z1607 87),Z5353,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2576 49),Z6725,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3722,(R Z7429 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z159,Z4110,Z7702,Z159⟩,⟨(R Z1065 u23 23),Z4965,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1959,(R (R Z5655 u93 93) u102 102),Z1959,Z1959⟩,⟨(R u120 Z2878 120),(R Z6934 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4352 u112 112),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1215,(R Z5096 u78 78),Z1215,Z1215⟩,⟨(R u43 Z2224 43),(R Z5774 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3204 126),Z7152,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4706 u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5219,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6298,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3517,(R Z7321 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R Z4854 u93 93) u112 112),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5379,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R Z2651 u56 56),(R Z6781 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3793,Z7457,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7534,(R u65 Z24 65)⟩,⟨(R Z957 u23 23),(R Z4889 u112 112),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1789 43),Z5444,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),Z6831,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z187,(R (R Z4170 u78 78) u112 112),Z7810,Z187⟩,⟨Z1108,(R Z5016 u112 112),Z1108,Z1108⟩,⟨Z2038,(R Z5688 u112 112),Z2038,Z2038⟩,⟨(R u126 Z2984 126),(R Z6974 u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z366,(R Z4516 u93 93),Z366,Z366⟩,⟨(R u26 Z1313 26),(R (R Z5149 u78 78) u102 102),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2245 43),Z5840,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),Z7199,(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩,⟨⟨Z609,(R Z4758 u78 78),Z609,Z609⟩,⟨Z1491,Z5279,Z1491,Z1491⟩,⟨(R u113 Z2515 113),Z6408,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R Z7362 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,Z7598,(R u1 Z43 1)⟩,⟨Z995,(R (R Z4916 u78 78) u112 112),Z995,Z995⟩,⟨Z1862,Z5464,Z1862,Z1862⟩,⟨(R Z2759 u62 62),Z6886,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4228,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,(R Z5048 u112 112),Z1130,Z1130⟩,⟨Z2067,(R Z5719 u93 93),Z2067,Z2067⟩,⟨Z3047,Z7007,Z3047,Z3047⟩⟩,⟨⟨(R Z400 u88 88),(R Z4572 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1360,(R Z5172 u78 78),Z1360,Z1360⟩,⟨(R u45 Z2300 45),Z6036,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3388,(R Z7236 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z688,Z4789,Z688,Z688⟩,⟨Z1576,Z5311,Z1576,Z1576⟩,⟨(R u113 Z2549 113),Z6526,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3682,Z7415,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4056,(R Z7655 u88 88),(R u1 Z100 1)⟩,⟨Z1019,(R Z4947 u112 112),Z1019,Z1019⟩,⟨Z1889,(R Z5485 u102 102),Z1889,Z1889⟩,⟨(R u120 Z2818 120),(R Z6919 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z276,Z4312,Z276,Z276⟩,⟨(R u87 Z1190 87),(R Z5079 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2197,Z5755,Z2197,Z2197⟩,⟨(R u45 Z3124 45),Z7086,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4648 u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1411 u92 92),Z5202,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),Z6173,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,(R Z7294 u16 16),Z3464,Z3464⟩⟩,⟨⟨Z772,Z4812,Z772,Z772⟩,⟨Z1617,Z5362,Z1617,Z1617⟩,⟨(R u49 Z2588 49),Z6742,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3739,Z7435,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z163,(R Z4124 u78 78),Z7721,Z163⟩,⟨(R u87 Z1072 87),(R Z4994 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1965,(R Z5660 u93 93),Z1965,Z1965⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6940,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u87 Z334 87),Z4368,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z5127 u78 78) u93 93),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2228 107),(R Z5782 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u126 Z3208 126) u128 128),(R (R Z7176 u16 16) u88 88),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4733 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5249,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6306,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3531,(R Z7327 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4860 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5384,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u120 Z2659 120),Z6787,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3800,Z7464,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7569 u88 88),(R u65 Z29 65)⟩,⟨(R u87 Z968 87),(R Z4897 u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1827 107),Z5448,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),Z6849,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z191,(R Z4186 u78 78),Z191,Z191⟩,⟨Z1112,(R Z5024 u112 112),Z1112,Z1112⟩,⟨Z2047,Z5695,Z2047,Z2047⟩,⟨Z2999,(R Z6978 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z377 u16 16),(R Z4532 u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1317 26),(R Z5154 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2249 43),(R Z5854 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3322,(R Z7215 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4763 u78 78) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1522,(R Z5286 u102 102),Z1522,Z1522⟩,⟨(R u113 Z2520 113),(R Z6452 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3639,(R Z7377 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4010,Z7603,(R u65 Z63 65)⟩,⟨Z999,Z4922,Z999,Z999⟩,⟨Z1873,(R Z5468 u112 112),Z1873,Z1873⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6901 u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z247,Z4244,Z247,Z247⟩,⟨Z1140,(R Z5058 u78 78),Z1140,Z1140⟩,⟨(R u120 Z2094 120),(R (R (R Z5727 u93 93) u102 102) u112 112),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u28 Z3067 28),Z7023,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R Z405 u88 88),Z4588,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1371,(R (R Z5178 u78 78) u112 112),Z1371,Z1371⟩,⟨(R u45 Z2312 45),Z6044,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3433,Z7245,Z3433,Z3433⟩⟩,⟨⟨(R Z695 u16 16),Z4793,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1584,Z5318,Z1584,Z1584⟩,⟨(R u113 Z2553 113),Z6616,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3708,Z7419,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4080 u93 93),(R Z7663 u88 88),(R u65 Z117 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4955 u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1930 109),(R Z5494 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z6924 u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4330,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1194 87),(R Z5085 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2204,(R Z5762 u102 102),Z2204,Z2204⟩,⟨(R u109 Z3143 109),(R Z7112 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4672,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5210,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u45 Z2330 45),Z6182,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3489,(R Z7299 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z776,Z4843,Z776,Z776⟩,⟨(R u28 Z1626 28),(R (R Z5368 u93 93) u112 112),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2605 113),Z6758,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3759,Z7439,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z167,(R Z4142 u78 78),Z7730,Z167⟩,⟨Z1096,Z4999,Z1096,Z1096⟩,⟨Z1999,Z5666,Z1999,Z1999⟩,⟨(R u113 Z2928 113),Z6944,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4480,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1255 26),(R Z5131 u78 78),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2233 107),Z5799,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3220 64),(R Z7183 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4739,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1433 28),Z5255,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u49 Z2490 49),Z6318,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3548,(R (R Z7334 u16 16) u88 88),Z3548,Z3548⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4865,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5392 u102 102) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2665 120),(R Z6794 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3814,Z7481,Z3814,Z3814⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,Z7492,(R u1 Z8 1)⟩,⟨Z921,Z4873,Z921,Z921⟩,⟨Z1756,(R Z5403 u112 112),Z1756,Z1756⟩,⟨(R u120 Z2672 120),Z6807,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z178,(R Z4152 u78 78),Z7776,Z178⟩,⟨Z1101,(R Z5006 u93 93),Z1101,Z1101⟩,⟨Z2017,(R Z5675 u112 112),Z2017,Z2017⟩,⟨Z2946,Z6963,Z2946,Z2946⟩⟩,⟨⟨Z354,(R Z4494 u112 112),Z354,Z354⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5138 u78 78) u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2238 107),Z5815,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3261 u128 128),Z7191,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z565,Z4748,Z565,Z565⟩,⟨Z1472,(R (R Z5263 u93 93) u112 112),Z1472,Z1472⟩,⟨(R u113 Z2507 113),Z6338,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R (R Z7339 u16 16) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3890,(R Z7576 u88 88),Z35⟩,⟨Z986,(R Z4909 u78 78),Z986,Z986⟩,⟨Z1849,(R Z5455 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2726 113),Z6857,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4208,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1117,(R Z5033 u102 102),Z1117,Z1117⟩,⟨Z2053,(R Z5708 u93 93),Z2053,Z2053⟩,⟨(R u107 Z3033 107),Z6990,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z384,Z4556,Z384,Z384⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z5162 u78 78),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2271 107),Z5956,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3353,(R Z7227 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u45 Z628 45),(R Z4773 u93 93),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u26 Z1531 26),(R Z5293 u112 112),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u49 Z2525 49),(R Z6480 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3654,Z7402,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R Z7635 u88 88),(R u65 Z68 65)⟩,⟨(R u28 Z1004 28),Z4934,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1882,Z5475,Z1882,Z1882⟩,⟨(R (R Z2809 u23 23) u56 56),Z6908,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z266,Z4268,Z266,Z266⟩,⟨(R Z1145 u88 88),(R (R Z5068 u78 78) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5740 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7056 u16 16) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4612,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R Z5191 u78 78),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z6068,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,Z7263,Z3454,Z3454⟩⟩,⟨⟨(R Z747 u16 16),(R Z4802 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,Z5324,Z1604,Z1604⟩,⟨(R u113 Z2558 113),Z6718,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3718,(R Z7426 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z139,Z4098,Z7697,Z139⟩,⟨Z1042,Z4960,Z1042,Z1042⟩,⟨Z1950,Z5507,Z1950,Z1950⟩,⟨(R u120 Z2867 120),(R Z6929 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z309,Z4346,Z309,Z309⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5093 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2214 43),(R Z5769 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3201 126),Z7140,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z512,Z4692,Z512,Z512⟩,⟨(R u28 Z1422 28),Z5215,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u45 Z2338 45),(R Z6252 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3500,(R (R Z7308 u16 16) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R Z4850 u93 93),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1654,Z5375,Z1654,Z1654⟩,⟨Z2628,(R Z6774 u16 16),Z2628,Z2628⟩,⟨Z3764,Z7454,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7531,(R u65 Z21 65)⟩,⟨Z932,(R Z4880 u102 102),Z932,Z932⟩,⟨(R Z1780 u102 102),(R Z5411 u112 112),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2682 49),(R Z6823 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z184,(R Z4164 u78 78),Z7783,Z184⟩,⟨Z1105,Z5012,Z1105,Z1105⟩,⟨Z2026,(R Z5684 u102 102),Z2026,Z2026⟩,⟨(R u126 Z2973 126),Z6969,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z360,Z4510,Z360,Z360⟩,⟨(R u28 (R u26 Z1310 26) 28),(R (R Z5145 u78 78) u93 93),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2242,(R (R Z5829 u102 102) u112 112),Z2242,Z2242⟩,⟨(R u64 Z3274 64),Z7196,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z596,(R Z4753 u78 78),Z596,Z596⟩,⟨Z1481,(R Z5272 u112 112),Z1481,Z1481⟩,⟨(R u113 Z2512 113),(R Z6356 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3595,(R Z7346 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u78 78),Z7584,(R u1 Z39 1)⟩,⟨Z992,(R (R Z4913 u78 78) u102 102),Z992,Z992⟩,⟨Z1858,(R (R Z5459 u93 93) u112 112),Z1858,Z1858⟩,⟨(R (R Z2756 u56 56) u62 62),Z6871,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4216,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,(R Z5042 u112 112),Z1127,Z1127⟩,⟨Z2060,(R (R Z5712 u93 93) u112 112),Z2060,Z2060⟩,⟨(R u107 Z3042 107),Z7004,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z392,Z4566,Z392,Z392⟩,⟨(R u26 Z1326 26),(R (R (R Z5167 u78 78) u102 102) u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2278 107),Z6008,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3373,(R Z7233 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u109 Z657 109),Z4783,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z5302,Z1572,Z1572⟩,⟨(R u49 Z2529 49),Z6504,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3674,(R Z7411 u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z88,Z4040,(R Z7652 u88 88),Z88⟩,⟨Z1008,(R Z4941 u93 93),Z1008,Z1008⟩,⟨Z1886,(R Z5481 u102 102),Z1886,Z1886⟩,⟨(R u120 Z2815 120),Z6914,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z271,Z4302,Z271,Z271⟩,⟨(R u87 Z1187 87),(R Z5076 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2176,(R Z5751 u93 93),Z2176,Z2176⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7070 u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z472,(R Z4628 u102 102),Z472,Z472⟩,⟨(R Z1408 u92 92),Z5198,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2323 109),Z6094,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,Z7285,Z3460,Z3460⟩⟩,⟨⟨Z756,Z4807,Z756,Z756⟩,⟨Z1608,Z5354,Z1608,Z1608⟩,⟨(R u49 Z2578 49),Z6727,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3733,(R Z7430 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z160,Z4112,Z7703,Z160⟩,⟨Z1067,(R Z4991 u93 93),Z1067,Z1067⟩,⟨Z1961,(R Z5656 u93 93),Z1961,Z1961⟩,⟨(R (R u120 Z2887 120) u128 128),Z6935,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z330,Z4358,Z330,Z330⟩,⟨(R Z1222 u23 23),(R (R Z5097 u78 78) u112 112),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2225 43),Z5776,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7173 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4708 u112 112),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5221,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6300,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3519,(R Z7323 u16 16),Z3519,Z3519⟩⟩,⟨⟨Z830,(R Z4856 u93 93),Z830,Z830⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5381,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2652,Z6782,Z2652,Z2652⟩,⟨Z3794,Z7458,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7535,(R u65 Z25 65)⟩,⟨(R Z958 u23 23),Z4891,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1807,Z5445,Z1807,Z1807⟩,⟨(R u113 Z2708 113),Z6833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z188,(R (R Z4172 u78 78) u112 112),Z7813,Z188⟩,⟨Z1109,Z5018,Z1109,Z1109⟩,⟨Z2043,Z5690,Z2043,Z2043⟩,⟨Z2986,(R Z6975 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z369,(R Z4520 u93 93),Z369,Z369⟩,⟨(R u26 Z1314 26),(R Z5150 u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2246 43),(R Z5844 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7200,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4759 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1492,(R Z5280 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2516 113),Z6416,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,(R Z7364 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,Z7599,(R u1 Z44 1)⟩,⟨Z996,(R Z4918 u78 78),Z996,Z996⟩,⟨Z1863,(R Z5465 u102 102),Z1863,Z1863⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6889 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4230,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,(R Z5050 u112 112),Z1131,Z1131⟩,⟨(R u120 Z2081 120),(R Z5722 u93 93),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z3052,Z7012,Z3052,Z3052⟩⟩,⟨⟨(R Z402 u88 88),Z4578,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u28 Z1362 28),(R (R Z5173 u78 78) u112 112),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 Z2301 45),(R Z6037 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3392,Z7239,Z3392,Z3392⟩⟩,⟨⟨(R Z692 u16 16),Z4790,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1578,Z5315,Z1578,Z1578⟩,⟨(R u113 Z2550 113),Z6528,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3684,Z7416,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R Z7656 u88 88),(R u1 Z101 1)⟩,⟨Z1025,Z4949,Z1025,Z1025⟩,⟨Z1890,(R Z5487 u102 102),Z1890,Z1890⟩,⟨(R u120 Z2819 120),(R (R Z6920 u16 16) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z285,Z4322,Z285,Z285⟩,⟨(R u87 Z1191 87),(R (R Z5080 u78 78) u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2201,(R Z5756 u112 112),Z2201,Z2201⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7087,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z489,Z4652,Z489,Z489⟩,⟨(R u28 (R u26 Z1414 26) 28),(R Z5203 u112 112),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u109 Z2327 109),Z6174,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3465,(R (R Z7295 u16 16) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z773,(R Z4838 u93 93),Z773,Z773⟩,⟨(R u87 Z1618 87),(R Z5363 u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2602 113),(R Z6748 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3741,Z7436,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,(R Z4128 u78 78),Z7725,Z164⟩,⟨(R u87 Z1084 87),Z4995,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1967,(R Z5662 u93 93),Z1967,Z1967⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6941,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z335,(R Z4472 u93 93),Z335,Z335⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5128 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2229 107),Z5787,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7177 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4734,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1430 28),(R Z5250 u102 102),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6308,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3545,(R Z7328 u16 16),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4861,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5385 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u120 Z2660 120),Z6788,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3810,Z7466,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R Z7570 u88 88),(R u65 Z30 65)⟩,⟨(R u87 Z969 87),Z4902,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1828 107),(R Z5449 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),Z6850,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z192,(R Z4188 u78 78),Z192,Z192⟩,⟨Z1113,Z5026,Z1113,Z1113⟩,⟨Z2048,Z5697,Z2048,Z2048⟩,⟨(R u43 Z3005 43),(R Z6980 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4536 u93 93) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5156 u78 78),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u43 Z2250 43),(R Z5856 u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3326,Z7216,Z3326,Z3326⟩⟩,⟨⟨(R Z616 u92 92),(R Z4765 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u26 Z1524 26),(R (R Z5287 u102 102) u112 112),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2521 113),(R Z6458 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,(R Z7390 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,Z7610,(R u65 Z64 65)⟩,⟨(R u28 Z1000 28),Z4925,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1875,Z5470,Z1875,Z1875⟩,⟨(R u120 Z2773 120),Z6902,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z255,Z4250,Z255,Z255⟩,⟨Z1141,(R Z5061 u78 78),Z1141,Z1141⟩,⟨(R (R Z2097 u102 102) u112 112),(R (R Z5729 u93 93) u102 102),(R (R Z2097 u102 102) u112 112),(R (R Z2097 u102 102) u112 112)⟩,⟨(R u64 (R u28 Z3070 28) 64),Z7025,(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4592 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,(R Z5180 u78 78),Z1386,Z1386⟩,⟨(R u109 Z2313 109),Z6052,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,Z7246,Z3434,Z3434⟩⟩,⟨⟨Z696,(R Z4794 u112 112),Z696,Z696⟩,⟨Z1585,(R Z5319 u102 102),Z1585,Z1585⟩,⟨(R u113 Z2554 113),Z6624,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3710,Z7420,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R Z7665 u88 88),(R u65 Z118 65)⟩,⟨(R Z1038 u88 88),Z4956,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1931 109),Z5496,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z6925 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4332,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5087 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2205,(R (R Z5763 u102 102) u112 112),Z2205,Z2205⟩,⟨(R u109 Z3145 109),Z7126,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4674 u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u28 Z1418 28),(R Z5211 u93 93),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2331 45),(R Z6188 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3491,(R Z7302 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z808,(R Z4844 u112 112),Z808,Z808⟩,⟨(R u28 Z1630 28),(R Z5370 u93 93),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2613 113),(R Z6764 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3760,Z7440,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z172,(R Z4144 u78 78),Z7769,Z172⟩,⟨Z1097,Z5001,Z1097,Z1097⟩,⟨Z2006,(R Z5667 u112 112),Z2006,Z2006⟩,⟨(R u113 Z2930 113),Z6950,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4484 u102 102),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1296,(R Z5132 u78 78),Z1296,Z1296⟩,⟨(R u107 Z2234 107),Z5804,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3237,(R Z7184 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u107 Z556 107),(R Z4740 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1467,Z5257,Z1467,Z1467⟩,⟨(R u49 Z2491 49),Z6320,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3550,(R (R Z7335 u16 16) u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4867,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,(R Z5394 u102 102),Z1731,Z1731⟩,⟨(R u120 Z2666 120),Z6797,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3816,Z7483,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R Z7503 u88 88),(R u1 Z18 1)⟩,⟨Z922,Z4875,Z922,Z922⟩,⟨Z1771,Z5405,Z1771,Z1771⟩,⟨(R u120 Z2673 120),Z6809,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z179,(R Z4156 u78 78),Z7777,Z179⟩,⟨Z1102,(R (R Z5007 u93 93) u112 112),Z1102,Z1102⟩,⟨Z2018,Z5679,Z2018,Z2018⟩,⟨(R u26 Z2956 26),Z6964,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z356,(R Z4496 u112 112),Z356,Z356⟩,⟨(R Z1306 u93 93),(R (R (R Z5140 u78 78) u93 93) u102 102),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2239 107),(R (R Z5823 u102 102) u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3262 u128 128),Z7193,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u28 Z579 28),Z4750,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1473,(R Z5265 u93 93),Z1473,Z1473⟩,⟨(R u113 Z2508 113),Z6340,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,(R (R Z7341 u16 16) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3892,Z7580,(R u1 Z36 1)⟩,⟨Z989,(R (R Z4910 u78 78) u93 93),Z989,Z989⟩,⟨Z1850,(R (R Z5456 u93 93) u102 102),Z1850,Z1850⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),(R Z4210 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1120,(R Z5035 u102 102),Z1120,Z1120⟩,⟨Z2054,(R (R Z5709 u93 93) u102 102),Z2054,Z2054⟩,⟨(R u107 Z3035 107),Z7001,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z386,(R Z4558 u102 102),Z386,Z386⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z5164 u78 78),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2272 107),Z5972,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3357,(R Z7229 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u45 Z631 45),Z4774,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 Z1536 26),Z5295,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u49 Z2526 49),(R Z6486 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3656,Z7405,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R Z7639 u88 88),(R u65 Z69 65)⟩,⟨Z1005,Z4936,Z1005,Z1005⟩,⟨Z1883,(R Z5476 u112 112),Z1883,Z1883⟩,⟨(R (R Z2810 u23 23) u56 56),Z6909,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z267,Z4276,Z267,Z267⟩,⟨(R Z1147 u88 88),(R Z5070 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5742 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7059 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z455,Z4620,Z455,Z455⟩,⟨Z1403,Z5193,Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z6070,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,Z7268,Z3455,Z3455⟩⟩,⟨⟨(R Z748 u16 16),Z4803,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1605,Z5326,Z1605,Z1605⟩,⟨Z2574,(R Z6719 u88 88),Z2574,Z2574⟩,⟨Z3719,(R Z7427 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,Z4100,Z7698,Z141⟩,⟨(R Z1063 u23 23),(R Z4961 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1955,(R Z5653 u93 93),Z1955,Z1955⟩,⟨(R u120 Z2869 120),(R Z6930 u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4348,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1212,(R (R Z5094 u78 78) u102 102),Z1212,Z1212⟩,⟨(R u43 Z2218 43),Z5771,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z3202 126),Z7141,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4698 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1423 28),Z5216,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6280 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3501,(R Z7311 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z4851 u93 93) u102 102),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5376,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2648,Z6779,Z2648,Z2648⟩,⟨Z3765,Z7455,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7532,(R u65 Z22 65)⟩,⟨(R Z933 u90 90),(R Z4882 u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1782 u102 102),Z5416,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2688 49),(R Z6824 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z185,(R Z4166 u78 78),Z7787,Z185⟩,⟨Z1106,(R Z5013 u102 102),Z1106,Z1106⟩,⟨Z2028,(R Z5686 u102 102),Z2028,Z2028⟩,⟨(R u126 Z2978 126),(R Z6971 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z363,Z4512,Z363,Z363⟩,⟨(R u28 (R u26 Z1311 26) 28),(R (R Z5147 u78 78) u93 93),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2243 43),(R (R Z5831 u102 102) u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3283 64),Z7197,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z602,(R Z4756 u78 78),Z602,Z602⟩,⟨Z1489,Z5274,Z1489,Z1489⟩,⟨(R u113 Z2513 113),(R Z6404 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3596,(R Z7349 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3980 u78 78),Z7586,(R u1 Z41 1)⟩,⟨Z993,(R Z4914 u78 78),Z993,Z993⟩,⟨Z1859,(R Z5461 u93 93),Z1859,Z1859⟩,⟨(R Z2757 u56 56),Z6872,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4220,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z5044,Z1128,Z1128⟩,⟨Z2062,(R Z5714 u93 93),Z2062,Z2062⟩,⟨(R u107 Z3044 107),Z7005,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z394,Z4568,Z394,Z394⟩,⟨(R u26 Z1327 26),(R (R Z5169 u78 78) u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2294 u112 112),Z6033,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3378,(R Z7234 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u109 Z659 109),Z4784,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,(R Z5304 u112 112),Z1573,Z1573⟩,⟨(R u49 Z2530 49),Z6518,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3675,Z7412,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4048,(R Z7653 u88 88),(R u1 Z89 1)⟩,⟨(R u28 Z1009 28),Z4942,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1887,(R Z5482 u102 102),Z1887,Z1887⟩,⟨(R u120 Z2816 120),Z6915,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z272,Z4304,Z272,Z272⟩,⟨(R u87 Z1188 87),(R (R Z5077 u78 78) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2177,(R Z5753 u102 102),Z2177,Z2177⟩,⟨Z3105,Z7071,Z3105,Z3105⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4632 u102 102) u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1409 u92 92),Z5199,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6108 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,Z7288,Z3462,Z3462⟩⟩,⟨⟨Z758,(R Z4808 u112 112),Z758,Z758⟩,⟨(R u87 Z1615 87),(R Z5358 u112 112),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2579 49),(R Z6732 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3735,(R Z7431 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z161,Z4118,Z7708,Z161⟩,⟨(R Z1068 u23 23),Z4992,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1962,(R Z5657 u93 93),Z1962,Z1962⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6937,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z331,Z4360,Z331,Z331⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5099 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2226 107),Z5778,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7174 u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4726,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5247 u93 93),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6302 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3521,(R Z7324 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4858 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5382 u102 102),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R Z2653 u56 56),Z6784,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3795,Z7459,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,Z7536,(R u65 Z27 65)⟩,⟨(R Z959 u23 23),Z4893,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1815 107),(R Z5446 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2712 113),Z6837,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z189,(R Z4178 u78 78),Z7844,Z189⟩,⟨Z1110,Z5020,Z1110,Z1110⟩,⟨Z2044,Z5692,Z2044,Z2044⟩,⟨(R u126 Z2989 126),(R Z6976 u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z372,(R (R Z4524 u93 93) u102 102),Z372,Z372⟩,⟨(R u26 Z1315 26),(R Z5151 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2247 43),(R Z5846 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3318,Z7204,Z3318,Z3318⟩⟩,⟨⟨Z613,(R (R Z4760 u78 78) u102 102),Z613,Z613⟩,⟨Z1519,Z5282,Z1519,Z1519⟩,⟨(R u113 Z2517 113),Z6444,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,(R Z7365 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u93 93),Z7600,(R u1 Z45 1)⟩,⟨(R u28 Z997 28),(R Z4920 u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1869,Z5466,Z1869,Z1869⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6892,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4232,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1138,Z5055,Z1138,Z1138⟩,⟨Z2082,(R Z5724 u93 93),Z2082,Z2082⟩,⟨(R u64 Z3063 64),Z7014,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z403 u88 88),Z4580,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u28 Z1364 28),(R Z5175 u78 78),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u45 Z2310 45),(R Z6040 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3399,Z7240,Z3399,Z3399⟩⟩,⟨⟨(R Z693 u16 16),(R Z4791 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1579,(R Z5316 u93 93),Z1579,Z1579⟩,⟨(R u113 Z2551 113),Z6582,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3688,Z7417,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R Z7657 u88 88),(R u65 Z115 65)⟩,⟨Z1031,Z4951,Z1031,Z1031⟩,⟨(R u45 Z1892 45),Z5488,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z6921 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4324,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1192 87),(R Z5082 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2202,Z5758,Z2202,Z2202⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7098,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z500,(R Z4656 u112 112),Z500,Z500⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5205,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u109 Z2328 109),Z6175,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R Z7296 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z774,Z4839,Z774,Z774⟩,⟨(R Z1621 u93 93),(R Z5364 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2603 113),Z6749,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3756,Z7437,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z165,(R Z4130 u78 78),Z7727,Z165⟩,⟨(R Z1093 u93 93),Z4996,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1969,Z5663,Z1969,Z1969⟩,⟨Z2893,Z6942,Z2893,Z2893⟩⟩,⟨⟨(R u87 Z336 87),Z4474,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1227 u56 56),(R Z5129 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2230 107),(R (R Z5791 u102 102) u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3211,(R Z7179 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z548 107),Z4735,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1431 28),Z5252,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u64 Z2449 64),Z6314,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3546,(R Z7330 u16 16),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4862,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5387,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2661 120),Z6789,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3811,Z7472,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7572 u88 88),(R u65 Z31 65)⟩,⟨Z970,(R Z4904 u78 78),Z970,Z970⟩,⟨(R u107 Z1830 107),Z5451,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2719 113),Z6851,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z193,Z4194,Z193,Z193⟩,⟨Z1114,Z5028,Z1114,Z1114⟩,⟨Z2049,(R Z5699 u112 112),Z2049,Z2049⟩,⟨(R u43 Z3018 43),Z6983,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z380,(R Z4542 u93 93),Z380,Z380⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R Z5157 u78 78) u102 102),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u43 Z2251 43),Z5861,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3327,Z7219,Z3327,Z3327⟩⟩,⟨⟨(R Z617 u92 92),(R Z4767 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u26 Z1525 26),(R Z5289 u102 102),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨Z2522,(R Z6460 u88 88),Z2522,Z2522⟩,⟨Z3651,Z7398,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4016,Z7625,(R u65 Z65 65)⟩,⟨Z1001,(R Z4926 u93 93),Z1001,Z1001⟩,⟨Z1876,Z5472,Z1876,Z1876⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6904,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z261,Z4252,Z261,Z261⟩,⟨(R Z1142 u88 88),(R Z5063 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5731 u93 93) u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 (R u28 Z3071 28) 64),Z7029,(R u64 (R u28 Z3071 28) 64),(R u64 (R u28 Z3071 28) 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4596,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,(R Z5182 u78 78),Z1397,Z1397⟩,⟨(R u109 Z2315 109),(R Z6054 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3439,Z7257,Z3439,Z3439⟩⟩,⟨⟨(R Z697 u16 16),Z4796,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1588,Z5320,Z1588,Z1588⟩,⟨(R u113 Z2555 113),Z6704,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3712,Z7421,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R Z7667 u88 88),(R u65 Z126 65)⟩,⟨(R Z1039 u92 92),Z4957,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1936 109),Z5498,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u87 Z2828 87),(R Z6926 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4334,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5090 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2206,(R Z5765 u102 102),Z2206,Z2206⟩,⟨(R u126 Z3189 126),Z7137,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4676 u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 Z1419 28),Z5212,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 Z2333 45),(R Z6234 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,(R Z7303 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z809,Z4846,Z809,Z809⟩,⟨(R u64 Z1634 64),(R Z5372 u93 93),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2614 113),(R Z6766 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3761,Z7441,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4146 u78 78) u93 93),Z7770,Z173⟩,⟨Z1098,(R Z5002 u93 93),Z1098,Z1098⟩,⟨Z2008,Z5669,Z2008,Z2008⟩,⟨(R u113 Z2934 113),(R Z6959 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4488,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5133 u78 78) u112 112),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2235 107),Z5806,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3255,(R Z7186 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R u107 Z557 107),Z4741,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1468,(R Z5258 u93 93),Z1468,Z1468⟩,⟨(R u49 Z2495 49),Z6332,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3551,(R (R Z7336 u16 16) u88 88),Z3551,Z3551⟩⟩,⟨⟨Z883,(R Z4868 u102 102),Z883,Z883⟩,⟨Z1742,(R Z5396 u102 102),Z1742,Z1742⟩,⟨(R u120 Z2667 120),Z6800,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3817,Z7484,Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35588 ok35588)
