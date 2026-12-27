import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s21723 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 138551351476348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686313) (lf 114358336749576) (lf 11879686313) (lf 11879686313)) (lf 1892547) (lf 3350935)) (node (node (lf 11476885643) (lf 1117024664016519264) (lf 11476885643) (lf 11476885643)) (node (lf 1026937276696404162) (lf 747675607495917582) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040943819) (lf 107215269904414)) (node (node (lf 10671579283) (lf 1004392886789505044) (lf 10671579283) (lf 10671579283)) (node (lf 8781650092566125297862) (lf 6272640672762163413028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192074417) (lf 1144037463741677664)) (node (node (lf 8560081976655523119240) (lf 1044957720908464176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6510288981) (lf 107763951239216) (lf 6510288981) (lf 6510288981)) (lf 2056427) (lf 116561118822484))) (node (node (node (lf 872488965) (lf 1080973874617516104) (lf 872488965) (lf 872488965)) (node (lf 134702322458773) (lf 6272631652368769122316) (lf 134702322458773) (lf 134702322458773)) (lf 15638241477) (lf 3539279)) (node (node (lf 927828394254614662) (lf 1004399483054063624) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 44535120453641) (lf 93468420816916) (lf 44535120453641) (lf 44535120453641)) (lf 9298240007368016167084) (lf 131952670957680)) (node (node (lf 105014166282383) (lf 14161281084) (lf 105014166282383) (lf 105014166282383)) (node (lf 123709085573321) (lf 936838887815741476) (lf 123709085573321) (lf 123709085573321)) (lf 16577880243) (lf 8855211861385427648542)) (node (node (lf 59927477723179) (lf 134154579509308) (lf 59927477723179) (lf 59927477723179)) (node (lf 1007643) (lf 13959299132) (lf 1007643) (lf 1007643)) (lf 2089087) (lf 1135030262674980960))) (node (node (node (lf 13221666949) (lf 136354475802720) (lf 13221666949) (lf 13221666949)) (node (lf 137451705614490) (lf 93467883945996) (lf 137451705614490) (lf 137451705614490)) (lf 15503777959) (lf 3473761)) (node (node (lf 14027202701) (lf 950356287794053132) (lf 14027202701) (lf 14027202701)) (node (lf 8560262142083443769540) (lf 11007164452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203907735787) (lf 109964049014856)) (node (node (lf 1351717) (lf 116009483075620) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 792726996932493354) (lf 1744981) (lf 1744981)) (lf 136905641205941) (lf 136352328040478)) (node (node (lf 130303739125925) (lf 15839518828) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101305045) (lf 8781713142954398154832) (lf 15101305045) (lf 15101305045)) (lf 3547567) (lf 1080969475228827692))) (node (node (node (lf 4899020805) (lf 8265096221399022469198) (lf 4899020805) (lf 4899020805)) (node (lf 106115691323553) (lf 8707745985290935238668) (lf 106115691323553) (lf 106115691323553)) (lf 128108474212521) (lf 3252619)) (node (node (lf 696341) (lf 122606285078542) (lf 696341) (lf 696341)) (node (lf 7315529741) (lf 129753110380604) (lf 7315529741) (lf 7315529741)) (lf 62129856913489) (lf 1008916280780783688)) (node (node (lf 1368103) (lf 1071979318001647654) (lf 1368103) (lf 1368103)) (node (lf 12618104422856315781190) (lf 8707800044979138199594) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 136905708437736) (lf 9298239963929923944478)) (node (node (lf 4228259855) (lf 765686707470549000) (lf 4228259855) (lf 4228259855)) (lf 193520556818520) (lf 3473695) (lf 9371900847131911159852)))) (node (node (node (node (lf 1335429) (lf 1008922876843917396) (lf 1335429) (lf 1335429)) (node (lf 12953460905) (lf 6493920523659648335884) (lf 12953460905) (lf 12953460905)) (lf 1925283) (lf 3162439)) (node (node (lf 106507) (lf 1144050659827368032) (lf 106507) (lf 106507)) (node (lf 1026937276495052932) (lf 96766553096206) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8389533805) (lf 1008913529518686238)) (node (node (lf 1269899) (lf 116008409333780) (lf 1269899) (lf 1269899)) (node (lf 8781650092016033906830) (lf 6494019616045590200356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057660081) (lf 774711505488019486)) (node (node (lf 11611234443) (lf 1098994319367241776) (lf 11611234443) (lf 11611234443)) (node (lf 794713) (lf 127555160834096) (lf 794713) (lf 794713)) (lf 68727732019261) (lf 138551351378044))) (node (node (node (lf 2483134469) (lf 954876383585796174) (lf 2483134469) (lf 2483134469)) (node (lf 1098977826827436180) (lf 8707601870102859120652) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15906676901) (lf 3473749)) (node (node (lf 14026924173) (lf 1098994316682887176) (lf 14026924173) (lf 14026924173)) (node (lf 57729259970569) (lf 96766955749396) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399366828) (lf 105564659540012)) (node (node (lf 8191210140627843072142) (lf 116012436684880) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15101206735) (lf 8707800041680603316260) (lf 15101206735) (lf 15101206735)) (lf 1675407238955417700) (lf 105565197156382)) (node (node (lf 59926672416805) (lf 14966833214) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810635) (lf 15972810812) (lf 1810635) (lf 1810635)) (lf 14093884494345342271550) (lf 138555109474428))) (node (node (node (lf 1006706695) (lf 1135039060378615920) (lf 1006706695) (lf 1006706695)) (node (lf 8389107757) (lf 8707655913298387664908) (lf 8389107757) (lf 8389107757)) (lf 1621357445551800420) (lf 3342691)) (node (node (lf 14027202721) (lf 122604942229516) (lf 14027202721) (lf 14027202721)) (node (lf 8560262142083443769480) (lf 801734202898137130) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203907735759) (lf 116561320345684)) (node (node (lf 1315106069256880132) (lf 950373881590972452) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12544308436063486623764) (lf 8707655929791062081578) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 139104664330421) (lf 9371846796239801221150)) (node (node (lf 130303739076749) (lf 16376389748) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826911) (lf 134156391448686) (lf 1826911) (lf 1826911)) (lf 3293449) (lf 8265042159511796252716))) (node (node (node (lf 110512261111943) (lf 8855446074954330406990) (lf 110512261111943) (lf 110512261111943)) (node (lf 106115624206496) (lf 114358605185036) (lf 106115624206496) (lf 106115624206496)) (lf 136904835670185) (lf 3375485)) (node (node (lf 116558232961156) (lf 950356287928270862) (lf 116558232961156) (lf 116558232961156)) (node (lf 1495254455284219916) (lf 1062953976402378814) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 62129722695729) (lf 1144024269602144328)) (node (node (lf 1035920284480454790) (lf 1004407181917274154) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 2023641) (lf 130853293113386) (lf 2023641) (lf 2023641)) (lf 136905574121688) (lf 9372080983420424912926)) (node (node (lf 2886000655) (lf 93467615510536) (lf 2886000655) (lf 2886000655)) (lf 1013431976714764448) (lf 3227941) (lf 9371954890327439704108)))) (node (node (node (node (lf 1335431) (lf 136354475704416) (lf 1335431) (lf 1335431)) (node (lf 1080969475564863656) (lf 81373255860236) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 7315726437) (lf 3457353)) (node (node (lf 94567463469188) (lf 1144052860461236348) (lf 94567463469188) (lf 94567463469188)) (node (lf 13893181639) (lf 114358739402766) (lf 13893181639) (lf 13893181639)) (lf 139104396091627) (lf 1134996726899245086)) (node (node (lf 156134677889044) (lf 14161182740) (lf 156134677889044) (lf 156134677889044)) (node (lf 7583965263) (lf 8707628904894762926116) (lf 7583965263) (lf 7583965263)) (lf 1085498367919390896) (lf 136350717427742)) (node (node (lf 26941055131685) (lf 1062965522482430002) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711885013) (lf 134152230699056) (lf 16711885013) (lf 16711885013)) (lf 139105067245805) (lf 1135017068535447624))) (node (node (node (lf 9463472261) (lf 1135020368680943694) (lf 9463472261) (lf 9463472261)) (node (lf 516135) (lf 91268860657676) (lf 516135) (lf 516135)) (lf 7449944167) (lf 3490135)) (node (node (lf 11879587983) (lf 950340894631034892) (lf 11879587983) (lf 11879587983)) (node (lf 99135754527527676485861384) (lf 107762072190996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826572574799) (lf 1135001675037114412)) (node (node (lf 123708011454623) (lf 130856850292846) (lf 123708011454623) (lf 123708011454623)) (node (lf 16174948553) (lf 765703200144965670) (lf 16174948553) (lf 16174948553)) (lf 136905641320629) (lf 136351522734110)) (node (node (lf 33538124849165) (lf 14161576004) (lf 33538124849165) (lf 33538124849165)) (node (lf 1826971) (lf 8560226106682844512324) (lf 1826971) (lf 1826971)) (lf 1148555360443678942) (lf 1008905284121002028))) (node (node (node (lf 10134560903) (lf 1144052856703139964) (lf 10134560903) (lf 10134560903)) (node (lf 1040447) (lf 936825693676208140) (lf 1040447) (lf 1040447)) (lf 132506789404841) (lf 3285391)) (node (node (lf 936845490254889100) (lf 1004417075508805644) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 15772278987) (lf 1062942981286101034) (lf 15772278987) (lf 15772278987)) (lf 1144046262788374758) (lf 131954483134576)) (node (node (lf 99517145063557) (lf 1071979317867429924) (lf 99517145063557) (lf 99517145063557)) (node (lf 8117540287063797563540) (lf 1044928579018129450) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543) (lf 1117009266424315934)) (node (node (lf 1062944631225090188) (lf 8707493781512778776584) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 778271) (lf 3522841) (lf 9371846803936382615596))) (node (node (node (lf 900812293645844612) (lf 1117015867118059604) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1614019) (lf 130851279847436) (lf 1614019) (lf 1614019)) (lf 9150634525732254580904) (lf 3383707)) (node (node (lf 116560313360516) (lf 1004417075643023374) (lf 116560313360516) (lf 116560313360516)) (node (lf 100948774286038799349235726) (lf 1062963872007028816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13577312605488510992432) (lf 1135020368882270286)) (node (node (lf 128104447402149) (lf 14161362986) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728663) (lf 1044931877553012784) (lf 1728663) (lf 1728663)) (lf 17114833147) (lf 1008900885806055468)) (node (node (lf 4228177935) (lf 8560081958509419560968) (lf 4228177935) (lf 4228177935)) (lf 106994141370981130044981282) (lf 3244337) (lf 1135043457082949676)))) (node (node (node (node (lf 1597579) (lf 1144052855897833596) (lf 1597579) (lf 1597579)) (node (lf 16308920467) (lf 87970325954572) (lf 16308920467) (lf 16308920467)) (lf 7852564517) (lf 3359055)) (node (node (lf 13892706443) (lf 1004392885984198664) (lf 13892706443) (lf 13892706443)) (node (lf 13893165191) (lf 1062937482922655764) (lf 13893165191) (lf 13893165191)) (lf 132507057823917) (lf 12886278307)) (node (node (lf 1288081172555055118) (lf 122606956314666) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 6510223433) (lf 8560081973902582349860) (lf 6510223433) (lf 6510223433)) (lf 8255365235) (lf 864785697058684958)) (node (node (lf 33538124898341) (lf 129756532932668) (lf 33538124898341) (lf 33538124898341)) (node (lf 1117015867454554312) (lf 1062957271447273532) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 139105000128732) (lf 1008922876038611028))) (node (node (node (lf 10000375941) (lf 136353670496340) (lf 10000375941) (lf 10000375941)) (node (lf 12819194011) (lf 7674611223571009454092) (lf 12819194011) (lf 12819194011)) (lf 16577798375) (lf 3318163)) (node (node (lf 11879424137) (lf 950349690724188172) (lf 11879424137) (lf 11879424137)) (node (lf 128107132035269) (lf 792723705108496420) (lf 128107132035269) (lf 128107132035269)) (lf 8523735147) (lf 113262785364046)) (node (node (lf 1351843) (lf 1004393987374891044) (lf 1351843) (lf 1351843)) (node (lf 1745107) (lf 882796790993616934) (lf 1745107) (lf 1745107)) (lf 139104933028069) (lf 927847086958428190)) (node (node (lf 97318390292645) (lf 1071986468652433516) (lf 97318390292645) (lf 97318390292645)) (node (lf 2056395) (lf 8781713136357328388164) (lf 2056395) (lf 2056395)) (lf 9408965512754617893054) (lf 900825490133680172))) (node (node (node (lf 13356032135) (lf 8265096218100487585864) (lf 13356032135) (lf 13356032135)) (node (lf 17114341567) (lf 1098955282677465100) (lf 17114341567) (lf 17114341567)) (lf 136905372803301) (lf 3506545)) (node (node (lf 10403094675) (lf 1071979316256817164) (lf 10403094675) (lf 10403094675)) (node (lf 5033730061) (lf 11812470832) (lf 5033730061) (lf 5033730061)) (lf 1144045712696983758) (lf 138551552901244)) (node (node (lf 8412526040113757855906) (lf 1004399485067329574) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 729159) (lf 7674728333653995716650) (lf 729159) (lf 729159)) (lf 16712130791) (lf 1117015863494180894)) (node (node (lf 7449485355) (lf 10738532360) (lf 7449485355) (lf 7449485355)) (lf 1826975) (lf 3522845) (lf 8265096202707324796972))) (node (node (node (lf 13624254603) (lf 9372026969911710318676) (lf 13624254603) (lf 13624254603)) (node (lf 5704851525) (lf 6272631653468280750094) (lf 5704851525) (lf 5704851525)) (lf 16846266603) (lf 3506559)) (node (node (lf 172041) (lf 14161133582) (lf 172041) (lf 172041)) (node (lf 131405666967755) (lf 1071986464424575084) (lf 131405666967755) (lf 131405666967755)) (lf 132507192107241) (lf 1135023667417153620)) (node (node (lf 128104984289445) (lf 1004407182319927344) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630359) (lf 11811651632) (lf 1630359) (lf 1630359)) (lf 17114816755) (lf 12886376616)) (node (node (lf 1450033) (lf 936823494652952584) (lf 1450033) (lf 1450033)) (lf 1876163) (lf 3424567) (lf 116561118920788))))) (node (node (node (node (node (lf 1106053) (lf 139650863104126) (lf 1106053) (lf 1106053)) (node (lf 132503030833321) (lf 639588116927201292) (lf 132503030833321) (lf 132503030833321)) (lf 1892515) (lf 3547567)) (node (node (lf 13624500363) (lf 9298240000213807661152) (lf 13624500363) (lf 13624500363)) (node (lf 954873085387358340) (lf 765690006005432334) (lf 954873085387358340) (lf 954873085387358340)) (lf 16040943787) (lf 900827138461597726)) (node (node (lf 10671579275) (lf 1004396185324437524) (lf 10671579275) (lf 10671579275)) (node (lf 8191291231262545068174) (lf 6494001601647080685604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507191877809) (lf 136355549569136)) (node (node (lf 1044931881915957384) (lf 1062965522348212272) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5973385289) (lf 8560226095687728234544) (lf 5973385289) (lf 5973385289)) (lf 2072701) (lf 123158188589152))) (node (node (node (lf 1409359877) (lf 136352865189960) (lf 1409359877) (lf 1409359877)) (node (lf 99517749035156) (lf 6493992581253686394892) (lf 99517749035156) (lf 99517749035156)) (lf 15638241445) (lf 3375445)) (node (node (lf 9597722761) (lf 116007604027400) (lf 9597722761) (lf 9597722761)) (node (lf 57729259986953) (lf 792714902304587796) (lf 57729259986953) (lf 57729259986953)) (lf 1080994218402152620) (lf 131954482937968)) (node (node (lf 8191075032088930599054) (lf 14966587452) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 132505178595529) (lf 1044925280483246116) (lf 132505178595529) (lf 132505178595529)) (lf 9224480056519836713138) (lf 1116987276191432734)) (node (node (lf 59926403964941) (lf 1728572) (lf 59926403964941) (lf 59926403964941)) (node (lf 12765696389844098957338) (lf 15570108476) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 14093884496544902529118) (lf 1144037461929738336))) (node (node (node (lf 13221798021) (lf 1135030264285593696) (lf 13221798021) (lf 13221798021)) (node (lf 137451705548954) (lf 792710504258076684) (lf 137451705548954) (lf 137451705548954)) (lf 9076870068535266164902) (lf 3490145)) (node (node (lf 11879587977) (lf 1004399483322499084) (lf 11879587977) (lf 11879587977)) (node (lf 7969930299079227113608) (lf 765703206855852070) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192090831) (lf 109964250579016)) (node (node (lf 1315075282931302404) (lf 122606552842276) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 64327135043605) (lf 7231916403891613597738) (lf 64327135043605) (lf 64327135043605)) (lf 136905641074869) (lf 1135012669817847838)) (node (node (lf 130303739125901) (lf 15972810835) (lf 130303739125901) (lf 130303739125901)) (node (lf 16980386013) (lf 129756331606096) (lf 16980386013) (lf 16980386013)) (lf 3178761) (lf 136352328155180))) (node (node (node (lf 1188989884648439812) (lf 8855392031758801862734) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 106115624206496) (lf 107761535320076) (lf 106115624206496) (lf 106115624206496)) (lf 136905372803273) (lf 3449251)) (node (node (lf 117110136283283) (lf 1004392886386851854) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315431437) (lf 130852622024764) (lf 7315431437) (lf 7315431437)) (lf 62129856913457) (lf 1080973874818842696)) (node (node (lf 127004935774343) (lf 14161330214) (lf 127004935774343) (lf 127004935774343)) (node (lf 1777875) (lf 114360618450986) (lf 1777875) (lf 1777875)) (lf 136905708437720) (lf 9372026940224896368670)) (node (node (lf 7449600049) (lf 7231889363602151653384) (lf 7449600049) (lf 7449600049)) (lf 123709622460577) (lf 3490079) (lf 8855446056262632734764)))) (node (node (node (node (lf 1597573) (lf 1080980470881976404) (lf 1597573) (lf 1597573)) (node (lf 132504104607913) (lf 666609714691473420) (lf 132504104607913) (lf 132504104607913)) (lf 1990819) (lf 3293511)) (node (node (lf 368653) (lf 9372081019704308629600) (lf 368653) (lf 368653)) (node (lf 1630279) (lf 882783596854083598) (lf 1630279) (lf 1630279)) (lf 68727060930605) (lf 1080950779503992862)) (node (node (lf 4093861901) (lf 1062965520469164052) (lf 4093861901) (lf 4093861901)) (node (lf 1712209) (lf 765702100633337892) (lf 1712209) (lf 1712209)) (lf 132506789224625) (lf 98967322083358)) (node (node (lf 15772000427) (lf 14161412144) (lf 15772000427) (lf 15772000427)) (node (lf 729161) (lf 9003074054247129382960) (lf 729161) (lf 729161)) (lf 68727329366077) (lf 139650863005822))) (node (node (node (lf 2483200005) (lf 1008919579114340430) (lf 2483200005) (lf 2483200005)) (node (lf 134152566636692) (lf 90169349013516) (lf 134152566636692) (lf 134152566636692)) (lf 16443547845) (lf 3539285)) (node (node (lf 10805698697) (lf 14161084424) (lf 10805698697) (lf 10805698697)) (node (lf 57729796874249) (lf 1062930883168141332) (lf 57729796874249) (lf 57729796874249)) (lf 1957999) (lf 927848737165393964)) (node (node (lf 8191210140077751713934) (lf 129753110380627) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16174948559) (lf 114360215797796) (lf 16174948559) (lf 16174948559)) (lf 1675407238955302996) (lf 954862087652933662)) (node (node (lf 33538393350157) (lf 1062965523690389572) (lf 33538393350157) (lf 33538393350157)) (node (lf 2056413) (lf 8781532989073698357310) (lf 2056413) (lf 2056413)) (lf 115457101795695841518534718) (lf 105565197271084))) (node (node (node (lf 2617319431) (lf 1144046259633373296) (lf 2617319431) (lf 2617319431)) (node (lf 173731159187500) (lf 9002803818478277361676) (lf 173731159187500) (lf 173731159187500)) (lf 13282160193960349040712) (lf 3228009)) (node (node (lf 792721504878035080) (lf 1004407179904008204) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 8560262142083443753096) (lf 93469226270762) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773485263) (lf 123158188548192)) (node (node (lf 99517413531813) (lf 1004417077119418404) (lf 99517413531813) (lf 99517413531813)) (node (lf 12544308434414017740820) (lf 96768432144426) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9298276040563618513108) (lf 7822347315643144585246)) (node (node (lf 792728653582860428) (lf 6272523563778688778248) (lf 792728653582860428) (lf 792728653582860428)) (lf 794719) (lf 3326217) (lf 8855337969871575646252))) (node (node (node (lf 11342520453) (lf 9371954909019137376334) (lf 11342520453) (lf 11342520453)) (node (lf 12953452704) (lf 8707908114877520871436) (lf 12953452704) (lf 12953452704)) (lf 9150666052579048063176) (lf 3391869)) (node (node (lf 116560313360530) (lf 1004399483456716814) (lf 116560313360530) (lf 116560313360530)) (node (lf 1495254455284170764) (lf 12751994942) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 62129722499121) (lf 954876383787122766)) (node (node (lf 126455045701766) (lf 1004410480452206634) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777815) (lf 134151828045866) (lf 1777815) (lf 1777815)) (lf 2056315) (lf 98967590600748)) (node (node (lf 7449436199) (lf 792708305234821128) (lf 7449436199) (lf 7449436199)) (lf 1013431976714698912) (lf 3260709) (lf 1117024660526858284)))) (node (node (node (node (lf 1597575) (lf 1135030263480287328) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 738678309214519308) (lf 1466419) (lf 1466419)) (lf 7047258149) (lf 3375437)) (node (node (lf 1171471) (lf 122605076635662) (lf 1171471) (lf 1171471)) (node (lf 15503794375) (lf 765699907515662356) (lf 15503794375) (lf 15503794375)) (lf 132507057873069) (lf 1135014319085289502)) (node (node (lf 156134677889036) (lf 14966489108) (lf 156134677889036) (lf 156134677889036)) (node (lf 53331750412361) (lf 93469494558756) (lf 53331750412361) (lf 53331750412361)) (lf 1085498367650955440) (lf 1134999475678314526)) (node (node (lf 33538393350187) (lf 14161428530) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101272265) (lf 12751192124) (lf 15101272265) (lf 15101272265)) (lf 139104664527069) (lf 1080977171541786702))) (node (node (node (lf 10000343173) (lf 1144027567935701070) (lf 10000343173) (lf 10000343173)) (node (lf 974911) (lf 6494019602851450667020) (lf 974911) (lf 974911)) (lf 7047274535) (lf 3359067)) (node (node (lf 14027071631) (lf 1004384090159480844) (lf 14027071631) (lf 14027071631)) (node (lf 114912455614661) (lf 8707800032884510294036) (lf 114912455614661) (lf 114912455614661)) (lf 8523751535) (lf 1135014320024813612)) (node (node (lf 15101075617) (lf 134151156957267) (lf 15101075617) (lf 15101075617)) (node (lf 16175079633) (lf 93469628776486) (lf 16175079633) (lf 16175079633)) (lf 139104664576213) (lf 1135006072748081182)) (node (node (lf 59927477723173) (lf 1062972121565462608) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728715) (lf 8707800059272789360708) (lf 1728715) (lf 1728715)) (lf 1148555360443547838) (lf 1080962878159061036))) (node (node (node (lf 11208302727) (lf 8265069196502723313736) (lf 11208302727) (lf 11208302727)) (node (lf 8523341855) (lf 1044912086343712780) (lf 8523341855) (lf 8523341855)) (lf 136904835915977) (lf 3375473)) (node (node (lf 936845490254889096) (lf 1044951121422778380) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 13893197963) (lf 11409817642) (lf 13893197963) (lf 13893197963)) (lf 1080995317913796814) (lf 16644595904)) (node (node (lf 125906229469349) (lf 14966620196) (lf 125906229469349) (lf 125906229469349)) (node (lf 9003002018649834406036) (lf 1062942977796046890) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1040503) (lf 9298113863140357341214)) (node (node (lf 1062946280693858444) (lf 765699906710355976) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1843423) (lf 3375389) (lf 7822347323339725979692))) (node (node (node (lf 9597722763) (lf 9298167936022699835476) (lf 9597722763) (lf 9597722763)) (node (lf 1630403) (lf 134149814779916) (lf 1630403) (lf 1630403)) (lf 9150666052579047833768) (lf 3408255)) (node (node (lf 10671546515) (lf 1062972117136277518) (lf 10671546515) (lf 10671546515)) (node (lf 100949364644900102929465358) (lf 1071971071261786192) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13577312605488510795824) (lf 1144027568137027662)) (node (node (lf 128104984289447) (lf 14966669354) (lf 128104984289447) (lf 128104984289447)) (node (lf 1827015) (lf 1062946276330930224) (lf 1827015) (lf 1827015)) (lf 16980599027) (lf 136350985945132)) (node (node (lf 7449600039) (lf 8707655911099364409352) (lf 7449600039) (lf 7449600039)) (lf 1892581) (lf 3260721) (lf 1144050656337707052)))) (node (node (node (node (lf 1335443) (lf 927851487286640712) (lf 1335443) (lf 1335443)) (node (lf 1089970077883973778) (lf 936836692819181580) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 6778560549) (lf 3408207)) (node (node (lf 10671480967) (lf 1004393985495842824) (lf 10671480967) (lf 10671480967)) (node (lf 8486430125394151096454) (lf 10738630676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104396091565) (lf 13087801512)) (node (node (lf 1288081174635470874) (lf 116010289201200) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 7583965257) (lf 8707655926492527198244) (lf 7583965257) (lf 7583965257)) (lf 16577896691) (lf 7379472335485979164702)) (node (node (lf 24741897609229) (lf 129757338239036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1007699) (lf 13153894460) (lf 1007699) (lf 1007699)) (lf 139105000063196) (lf 1135023665605214292))) (node (node (node (lf 11074117765) (lf 1135023667215827028) (lf 11074117765) (lf 11074117765)) (node (lf 16845889707) (lf 8560054939110678544396) (lf 16845889707) (lf 16845889707)) (lf 15638257831) (lf 3375457)) (node (node (lf 14026907785) (lf 1004392886252634124) (lf 14026907785) (lf 14026907785)) (node (lf 128106595131529) (lf 90170691387428) (lf 128106595131529) (lf 128106595131529)) (lf 69826438291535) (lf 116561320247380)) (node (node (lf 1368227) (lf 1004396186398179364) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 11140562982) (lf 1728707) (lf 1728707)) (lf 139104933028053) (lf 954868684722700318)) (node (node (lf 97318390292621) (lf 1099008065611399276) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663131) (lf 129755526299716) (lf 1663131) (lf 1663131)) (lf 3293443) (lf 927847087897952300))) (node (node (node (lf 7305658333200028598407) (lf 9298113886230101524552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 140200686117023) (lf 9395732492) (lf 140200686117023) (lf 140200686117023)) (lf 132506789388489) (lf 3195253)) (node (node (lf 12013707411) (lf 1098994316951322636) (lf 12013707411) (lf 12013707411)) (node (lf 7315480589) (lf 107762877497404) (lf 7315480589) (lf 7315480589)) (lf 1974385) (lf 139650862964862)) (node (node (lf 8412490009117514285188) (lf 116009617293350) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 974937) (lf 8560172049193664806954) (lf 974937) (lf 974937)) (lf 17114783987) (lf 9298167906335885885470)) (node (node (lf 4228259879) (lf 6272631650169745866760) (lf 4228259879) (lf 4228259879)) (lf 1843297) (lf 3359007) (lf 8855392013067104190508))) (node (node (node (lf 10403045515) (lf 1135043459767304276) (lf 10403045515) (lf 10403045515)) (node (lf 97926681115941660810297348) (lf 6493992582353198022670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726091) (lf 3539327)) (node (node (lf 153937533632520) (lf 14966439950) (lf 153937533632520) (lf 153937533632520)) (node (lf 131405666967695) (lf 1099008062188847212) (lf 131405666967695) (lf 131405666967695)) (lf 132507192107217) (lf 1144030866671910996)) (node (node (lf 128104447385737) (lf 950367285326413872) (lf 128104447385737) (lf 128104447385737)) (node (lf 2023575) (lf 7674728336952530599984) (lf 2023575) (lf 2023575)) (lf 17114816747) (lf 123157383282784)) (node (node (lf 7583703085) (lf 1044909887320457224) (lf 7583703085) (lf 7583703085)) (lf 1876131) (lf 3195197) (lf 123158188687456))))) (node (node (node (node (node (lf 1138821) (lf 1080973873812209736) (lf 1138821) (lf 1138821)) (node (lf 12953460909) (lf 78074720927756) (lf 12953460909) (lf 12953460909)) (lf 1990891) (lf 3260741)) (node (node (lf 7453250302387237781643) (lf 9372026976508780085344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1026930679425286276) (lf 93468018163726) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15772246187) (lf 927848736225869854)) (node (node (lf 1302683) (lf 950356288330924052) (lf 1302683) (lf 1302683)) (node (lf 8781650092566125297806) (lf 747687702123823140) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507057856721) (lf 1144046259834699888)) (node (node (lf 1044931881915941000) (lf 1071972721602969648) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 729173) (lf 114361021104176) (lf 729173) (lf 729173)) (lf 68727732084845) (lf 131954281611376))) (node (node (node (lf 2483101701) (lf 1135017070146060360) (lf 2483101701) (lf 2483101701)) (node (lf 134152566751396) (lf 738667308729532428) (lf 134152566751396) (lf 134152566751396)) (lf 16443613413) (lf 3391829)) (node (node (lf 10805698701) (lf 1062972116733624328) (lf 10805698701) (lf 10805698701)) (node (lf 57729796874309) (lf 7674638249566820237332) (lf 57729796874309) (lf 57729796874309)) (lf 1135039063399415980) (lf 16644595880)) (node (node (lf 8191210140627843104918) (lf 122608298491966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027448521) (lf 1062939679261163556) (lf 14027448521) (lf 14027448521)) (lf 2007157) (lf 9297933719155262193694)) (node (node (lf 33538393350181) (lf 1826876) (lf 33538393350181) (lf 33538393350181)) (node (lf 1827037) (lf 1099008059235991612) (lf 1827037) (lf 1827037)) (lf 14093884496544902398014) (lf 1135039058768003184))) (node (node (node (lf 7231862348606289805445) (lf 1144037463540351072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 137450900242586) (lf 7231916387398939181068) (lf 137450900242586) (lf 137450900242586)) (lf 1908841) (lf 3514795)) (node (node (lf 14027071625) (lf 950357387305697292) (lf 14027071625) (lf 14027071625)) (node (lf 8560226109437932765320) (lf 91270203015206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735783) (lf 113262785462350)) (node (node (lf 1315106069726666786) (lf 1004407181514620964) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12544308436063486623812) (lf 7674638261661448142890) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 139104664461525) (lf 1144019869072605214)) (node (node (lf 97318390243469) (lf 15973736558) (lf 97318390243469) (lf 97318390243469)) (node (lf 16980353237) (lf 9003083079038570184784) (lf 16980353237) (lf 16980353237)) (lf 3211529) (lf 1135012670757371948))) (node (node (node (lf 11342520455) (lf 9298113889528636407886) (lf 11342520455) (lf 11342520455)) (node (lf 12953567408) (lf 8560226075896518934540) (lf 12953567408) (lf 12953567408)) (lf 136905372803241) (lf 3187075)) (node (node (lf 117110136283269) (lf 1004393985898496014) (lf 117110136283269) (lf 117110136283269)) (node (lf 1495254455284219972) (lf 134151156957244) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 62129856716849) (lf 136352865214536)) (node (node (lf 92370185240710) (lf 1004399485335765034) (lf 92370185240710) (lf 92370185240710)) (node (lf 1827033) (lf 8707908131370195288106) (lf 1827033) (lf 1827033)) (lf 1121531563521933528) (lf 1135043456143425566)) (node (node (lf 7449485327) (lf 7674611221371986198536) (lf 7449485327) (lf 7449485327)) (lf 1013431976714764496) (lf 3522847) (lf 1117015864433705004)))) (node (node (node (node (lf 1138823) (lf 136353670398036) (lf 1138823) (lf 1138823)) (node (lf 16174686377) (lf 7010429357724455305228) (lf 16174686377) (lf 16174686377)) (lf 8929278100447367282850) (lf 3408201)) (node (node (lf 11610988683) (lf 1144050660901109872) (lf 11610988683) (lf 11610988683)) (node (lf 5302198343) (lf 1071934784022216718) (lf 5302198343) (lf 5302198343)) (lf 7584194605) (lf 1080971123556745246)) (node (node (lf 4093812749) (lf 1062972117538930708) (lf 4093812749) (lf 4093812749)) (node (lf 5436465225) (lf 7674611236765148987428) (lf 5436465225) (lf 5436465225)) (lf 1085498367919587536) (lf 105564391850014)) (node (node (lf 1053936882281627786) (lf 14966718512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101272277) (lf 129754184122416) (lf 15101272277) (lf 15101272277)) (lf 1711436586065756268) (lf 927851485676027976))) (node (node (node (lf 4630683653) (lf 1080977173152399438) (lf 4630683653) (lf 4630683653)) (node (lf 516147) (lf 6272640659568023879692) (lf 516147) (lf 516147)) (lf 16443547813) (lf 3359063)) (node (node (lf 11879440521) (lf 950337596096102412) (lf 11879440521) (lf 11879440521)) (node (lf 99135754527527676485877828) (lf 9932603412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856929871) (lf 1008900885470511148)) (node (node (lf 12953329823) (lf 129756533358700) (lf 12953329823) (lf 12953329823)) (node (lf 132506252353737) (lf 129753378816036) (lf 132506252353737) (lf 132506252353737)) (lf 139104933028083) (lf 1008905283181477918)) (node (node (lf 59927477755949) (lf 1062972120760156228) (lf 59927477755949) (lf 59927477755949)) (node (lf 1810587) (lf 8781713133058793504830) (lf 1810587) (lf 1810587)) (lf 140204578824383) (lf 927840490828185644))) (node (node (node (lf 4764803079) (lf 138555109671036) (lf 4764803079) (lf 4764803079)) (node (lf 1564735) (lf 96766418878476) (lf 1564735) (lf 1564735)) (lf 136905372803303) (lf 3309929)) (node (node (lf 936836692953890952) (lf 950367282910494732) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1663051) (lf 882798996190953514) (lf 1663051) (lf 1663051)) (lf 140203773452495) (lf 123158390112352)) (node (node (lf 95119098552453) (lf 1062965521542905892) (lf 95119098552453) (lf 95119098552453)) (node (lf 134704470204565) (lf 882798990016872490) (lf 134704470204565) (lf 134704470204565)) (lf 9150688575524852891828) (lf 8265096195010743402526)) (node (node (lf 1062946280693907620) (lf 6493884492663606050824) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 778319) (lf 3408153) (lf 1117002670293975084))) (node (node (node (lf 13490004101) (lf 9372081009808703979598) (lf 13490004101) (lf 13490004101)) (node (lf 565315) (lf 9003074034455920082956) (lf 565315) (lf 565315)) (lf 9150666052579048063144) (lf 3416479)) (node (node (lf 954862087049461892) (lf 1004407180038225934) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 61028331806735) (lf 1062957274937262148) (lf 61028331806735) (lf 61028331806735)) (lf 62129454063665) (lf 1008919579315667022)) (node (node (lf 97318121824421) (lf 1071979318270083114) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728711) (lf 882802288551755824) (lf 1728711) (lf 1728711)) (lf 8523849851) (lf 105564660367404)) (node (node (lf 7449600043) (lf 7231916385199915925512) (lf 7449600043) (lf 7449600043)) (lf 1013431976446263456) (lf 3309861) (lf 9298239971626505338924)))) (node (node (node (node (lf 1204363) (lf 1144037462735044704) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 765699906978791436) (lf 12148170899) (lf 12148170899)) (lf 7315693605) (lf 3391821)) (node (node (lf 5301854223) (lf 950336496316022792) (lf 5301854223) (lf 5301854223)) (node (lf 13490512007) (lf 87970862825492) (lf 13490512007) (lf 13490512007)) (lf 139104127639725) (lf 1144021518340046878)) (node (node (lf 156134677839884) (lf 122606553661476) (lf 156134677839884) (lf 156134677839884)) (node (lf 62127843434569) (lf 792723698397610020) (lf 62127843434569) (lf 62127843434569)) (lf 1085497268139327664) (lf 1144006674933071902)) (node (node (lf 26941055131661) (lf 122608297689148) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950553) (lf 936856480001851452) (lf 16711950553) (lf 16711950553)) (lf 1139548161054703836) (lf 136353267646542))) (node (node (node (lf 11074084997) (lf 1008922877649223764) (lf 11074084997) (lf 11074084997)) (node (lf 1396180759832051750) (lf 765688906493804556) (lf 1396180759832051750) (lf 1396180759832051750)) (lf 7449927751) (lf 3391835)) (node (node (lf 14027202703) (lf 116009215295500) (lf 14027202703) (lf 14027202703)) (node (lf 128106595147973) (lf 130851816718356) (lf 128106595147973) (lf 128106595147973)) (lf 7584211023) (lf 12886376611)) (node (node (lf 123158188531870) (lf 134154579869812) (lf 123158188531870) (lf 123158188531870)) (node (lf 1080987069898670280) (lf 792724797909237798) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 139104664576181) (lf 1144013272002838558)) (node (node (lf 59926403915789) (lf 1071979320820219984) (lf 59926403915789) (lf 59926403915789)) (node (lf 2056403) (lf 8781587035567761784900) (lf 2056403) (lf 2056403)) (lf 1148555359906676926) (lf 1135006073687605292))) (node (node (node (lf 11208351879) (lf 8855365006862502707272) (lf 11208351879) (lf 11208351879)) (node (lf 8523341855) (lf 1062926485121630220) (lf 8523341855) (lf 8523341855)) (lf 136904835915945) (lf 3457393)) (node (node (lf 936845490254872712) (lf 1062965519932293132) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1053955576127045770) (lf 96767761154096) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1144046262788374734) (lf 138551351017507)) (node (node (lf 99517413499013) (lf 1004396186532397094) (lf 99517413499013) (lf 99517413499013)) (node (lf 9002984002601856041108) (lf 1071950177185005610) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130803) (lf 9371900839435329765406)) (node (node (lf 3288686631) (lf 87970057519112) (lf 3288686631) (lf 3288686631)) (lf 1827023) (lf 3391773) (lf 1117005968828907564))) (node (node (node (lf 10403029131) (lf 9371954912317672259668) (lf 10403029131) (lf 10403029131)) (node (lf 1663171) (lf 87970460172302) (lf 1663171) (lf 1663171)) (lf 9150666052578913616040) (lf 3441023)) (node (node (lf 10671546503) (lf 1071979316391034894) (lf 10671546503) (lf 10671546503)) (node (lf 100949364644900102929432590) (lf 13959954512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13577312605488242360368) (lf 1008922877850550356)) (node (node (lf 128104447402121) (lf 116010288382000) (lf 128104447402121) (lf 128104447402121)) (node (lf 2023647) (lf 1071953475719888944) (lf 2023647) (lf 2023647)) (lf 16980599019) (lf 1135001675372658732)) (node (node (lf 7449403407) (lf 96766150443016) (lf 7449403407) (lf 7449403407)) (lf 1925349) (lf 3309873) (lf 109964049154120)))) (node (node (node (node (lf 1597587) (lf 954873085050912840) (lf 1597587) (lf 1597587)) (node (lf 99517816152213) (lf 1071944681640542220) (lf 99517816152213) (lf 99517816152213)) (lf 15906709733) (lf 3457359)) (node (node (lf 13892706439) (lf 1004396184519131144) (lf 13892706439) (lf 13892706439)) (node (lf 1646665) (lf 6494019607249497178132) (lf 1646665) (lf 1646665)) (lf 139104127590573) (lf 113262785265742)) (node (node (lf 1288081174635470862) (lf 122607358967856) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 7584096337) (lf 96768029491236) (lf 7584096337) (lf 7584096337)) (lf 16846332147) (lf 7822194193255813709854)) (node (node (lf 59926403964965) (lf 130856044576828) (lf 59926403964965) (lf 59926403964965)) (node (lf 1007691) (lf 1044949469739221052) (lf 1007691) (lf 1007691)) (lf 1139548161054703836) (lf 1080987067146436704))) (node (node (node (lf 13221601413) (lf 1144030866470584404) (lf 13221601413) (lf 13221601413)) (node (lf 104465551409306) (lf 8707628891700623392780) (lf 104465551409306) (lf 104465551409306)) (lf 16040911015) (lf 3408225)) (node (node (lf 11879587981) (lf 950350790235832332) (lf 11879587981) (lf 11879587981)) (node (lf 128107668971721) (lf 936838893184614436) (lf 128107668971721) (lf 128107668971721)) (lf 8523735143) (lf 123158390014048)) (node (node (lf 1400995) (lf 950356289404665892) (lf 1400995) (lf 1400995)) (node (lf 1990867) (lf 114360350015526) (lf 1990867) (lf 1990867)) (lf 139104933028021) (lf 1008911880251244574)) (node (node (lf 130304007577771) (lf 1099008066416705644) (lf 130304007577771) (lf 130304007577771)) (node (lf 2056347) (lf 130855037943876) (lf 2056347) (lf 2056347)) (lf 3350935) (lf 954868685662224428))) (node (node (node (lf 1122313) (lf 9371900862525073948744) (lf 1122313) (lf 1122313)) (node (lf 17114325151) (lf 104463000387596) (lf 17114325151) (lf 17114325151)) (lf 132506789388457) (lf 3228021)) (node (node (lf 12013723795) (lf 14161117196) (lf 12013723795) (lf 12013723795)) (node (lf 7315529797) (lf 114359947362364) (lf 7315529797) (lf 7315529797)) (lf 62129856946281) (lf 139651064529022)) (node (node (lf 8412526037914533249156) (lf 1004407181648838694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 974931) (lf 107763548586026) (lf 974931) (lf 974931)) (lf 17114783975) (lf 9371954882630858309662)) (node (node (lf 3288653839) (lf 6493992579054663139336) (lf 3288653839) (lf 3288653839)) (lf 1585320401457315920) (lf 3408159) (lf 1117009267363840044))) (node (node (node (lf 11476787339) (lf 1144050659022061652) (lf 11476787339) (lf 11476787339)) (node (lf 125908377215173) (lf 738668408241160206) (lf 125908377215173) (lf 125908377215173)) (lf 15906726059) (lf 878296495940796446)) (node (node (lf 253979) (lf 116009215361044) (lf 253979) (lf 253979)) (node (lf 131405532717255) (lf 15839002732) (lf 131405532717255) (lf 131405532717255)) (lf 132507192107185) (lf 136354475827296)) (node (node (lf 792726454291169416) (lf 1004410480854859824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9076798002143725928598) (lf 8560172052492199690288) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2089211) (lf 109964049055816)) (node (node (lf 167133284016172) (lf 9127297032) (lf 167133284016172) (lf 167133284016172)) (lf 1925351) (lf 3244349) (lf 131954281709680))))) (node (node (node (node (node (lf 1204357) (lf 136353267744846) (lf 1204357) (lf 1204357)) (node (lf 16174686381) (lf 6051198665889813790732) (lf 16174686381) (lf 16174686381)) (lf 1925315) (lf 3342661)) (node (node (lf 1155085) (lf 1135043460572610656) (lf 1155085) (lf 1155085)) (node (lf 8412670170696942895236) (lf 792711603769704462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941613) (lf 954870333990141982)) (node (node (lf 1269907) (lf 1004399483859370004) (lf 1269907) (lf 1269907)) (node (lf 8781650092566125265038) (lf 91270471270436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057856689) (lf 1144052856904466556)) (node (node (lf 1400875) (lf 1071979318672736304) (lf 1400875) (lf 1400875)) (node (lf 6510288969) (lf 8707908134668730171440) (lf 6510288969) (lf 6510288969)) (lf 68727732084797) (lf 16644571304))) (node (node (node (lf 4630585349) (lf 1144024269400817736) (lf 4630585349) (lf 4630585349)) (node (lf 134152566751380) (lf 7674584201973245181964) (lf 134152566751380) (lf 134152566751380)) (lf 15906676933) (lf 3424597)) (node (node (lf 11879440525) (lf 1071979315988381704) (lf 11879440525) (lf 11879440525)) (node (lf 44535120437257) (lf 8707655917696434176020) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930598572) (lf 105564659351587)) (node (node (lf 8191210140627843104910) (lf 116011631378500) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 132506252353743) (lf 11006345252) (lf 132506252353743) (lf 132506252353743)) (lf 68727329415253) (lf 9371720695450234617886)) (node (node (lf 26941055082509) (lf 1071979319612260414) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810643) (lf 15838576700) (lf 1810643) (lf 1810643)) (lf 14093884496544365527102) (lf 1144046258022760560))) (node (node (node (lf 1105927) (lf 136355549544560) (lf 1105927) (lf 1105927)) (node (lf 1126004372394033306) (lf 8560081960708442816524) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 62129454227529) (lf 3309923)) (node (node (lf 14027202697) (lf 116007872462860) (lf 14027202697) (lf 14027202697)) (node (lf 8560262138234951729288) (lf 792727003643379754) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192058063) (lf 116561118781524)) (node (node (lf 10773348923200854310916) (lf 1004410480049553444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12544182333624451366932) (lf 8560081977201117233194) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 139104664461493) (lf 7822320294045380313118)) (node (node (lf 130304007577765) (lf 16376291444) (lf 130304007577765) (lf 130304007577765)) (node (lf 138553499295956) (lf 130855843250256) (lf 138553499295956) (lf 138553499295956)) (lf 3227913) (lf 1144019870012129324))) (node (node (node (lf 13490004103) (lf 9371900865823608832078) (lf 13490004103) (lf 13490004103)) (node (lf 12953567392) (lf 8707800028486463782924) (lf 12953567392) (lf 12953567392)) (lf 132506789159081) (lf 3219847)) (node (node (lf 98966046916740) (lf 1004396184921784334) (lf 98966046916740) (lf 98966046916740)) (node (lf 1495239061718728716) (lf 1310780) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 62129722695761) (lf 1135017070347386952)) (node (node (lf 126455112851618) (lf 122606955495466) (lf 126455112851618) (lf 126455112851618)) (node (lf 1777863) (lf 129753781469226) (lf 1777863) (lf 1777863)) (lf 136905708339416) (lf 1144050655398182942)) (node (node (lf 4228210727) (lf 8560054936911655288840) (lf 4228210727) (lf 4228210727)) (lf 8302034753247350751392) (lf 3195173) (lf 9298167914032467279916)))) (node (node (node (node (lf 1204359) (lf 1080987067951743072) (lf 1204359) (lf 1204359)) (node (lf 16174817457) (lf 8707529812508821061644) (lf 16174817457) (lf 16174817457)) (lf 1876069) (lf 3424585)) (node (node (lf 11610988677) (lf 9372081028500401651824) (lf 11610988677) (lf 11610988677)) (node (lf 98531217785703672605851654) (lf 9529950222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389500973) (lf 136352529367070)) (node (node (lf 156132396138508) (lf 1098994317488193556) (lf 156132396138508) (lf 156132396138508)) (node (lf 6510223439) (lf 8560054952304818077732) (lf 6510223439) (lf 6510223439)) (lf 1085498367919587504) (lf 1008898686111711262)) (node (node (lf 1417261) (lf 936846584598626354) (lf 1417261) (lf 1417261)) (node (lf 14564368585) (lf 130853695766576) (lf 14564368585) (lf 14564368585)) (lf 1711436586065690684) (lf 136352864993352))) (node (node (node (lf 4630814725) (lf 136353267843150) (lf 4630814725) (lf 4630814725)) (node (lf 417831) (lf 747674507984289804) (lf 417831) (lf 417831)) (lf 15369543845) (lf 3424599)) (node (node (lf 14026924169) (lf 1004380791624548364) (lf 14026924169) (lf 14026924169)) (node (lf 99135164195684672269221896) (lf 7674728321559367811092) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129856897103) (lf 1008913530458210348)) (node (node (lf 15100813471) (lf 129757338665068) (lf 15100813471) (lf 15100813471)) (node (lf 15101206729) (lf 6494019617145101828134) (lf 15101206729) (lf 15101206729)) (lf 136905641320661) (lf 1080962877219536926)) (node (node (lf 59926672416781) (lf 1098994320709419076) (lf 59926672416781) (lf 59926672416781)) (node (lf 2056415) (lf 129755123646526) (lf 2056415) (lf 2056415)) (lf 140204310388927) (lf 954862088592457772))) (node (node (node (lf 9597689991) (lf 139654621298814) (lf 9597689991) (lf 9597689991)) (node (lf 516127) (lf 882782497342455820) (lf 516127) (lf 516127)) (lf 132506789404873) (lf 3342697)) (node (node (lf 936845489046913160) (lf 950373879980359692) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 647243) (lf 936842191719497770) (lf 647243) (lf 647243)) (lf 9372026984762366017742) (lf 131954281570416)) (node (node (lf 125905692598437) (lf 1062972118612672548) (lf 125905692598437) (lf 125905692598437)) (node (lf 9003002018649834406084) (lf 936842186350624810) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298262528114529304756) (lf 8855392005370522796062)) (node (node (lf 1062946280693907596) (lf 7674476113383164837896) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1040479) (lf 3424537) (lf 9298059827641410191404))) (node (node (node (lf 13490266249) (lf 8855446078252865290324) (lf 13490266249) (lf 13490266249)) (node (lf 581699) (lf 129751768203276) (lf 581699) (lf 581699)) (lf 8855486620552901755048) (lf 3359103)) (node (node (lf 954862087049461892) (lf 1004410478573158414) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100949364644900102929465414) (lf 13154648132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312605488510992464) (lf 136353267867726)) (node (node (lf 92919941079177) (lf 1099000916034355242) (lf 92919941079177) (lf 92919941079177)) (node (lf 2023635) (lf 936845484885508144) (lf 2023635) (lf 2023635)) (lf 8523833459) (lf 954857690277511212)) (node (node (lf 7449436175) (lf 7674638242969750470664) (lf 7449436175) (lf 7449436175)) (lf 942183) (lf 3211569) (lf 9372026947921477763116)))) (node (node (node (node (lf 1335435) (lf 1135039059573309552) (lf 1335435) (lf 1335435)) (node (lf 16308936883) (lf 792721504743063564) (lf 16308936883) (lf 16308936883)) (lf 7852564549) (lf 3457357)) (node (node (lf 10671480971) (lf 1004379691844468744) (lf 10671480971) (lf 10671480971)) (node (lf 15503843527) (lf 855771900063236116) (lf 15503843527) (lf 15503843527)) (lf 139104396091621) (lf 12080971939)) (node (node (lf 1302559) (lf 122606687879206) (lf 1302559) (lf 1302559)) (node (lf 62128917192783) (lf 7674638258362913259556) (lf 62128917192783) (lf 62128917192783)) (lf 8255348851) (lf 810742501530239006)) (node (node (lf 59926672416811) (lf 116011630624828) (lf 59926672416811) (lf 59926672416811)) (node (lf 16711885001) (lf 1044942872669356092) (lf 16711885001) (lf 16711885001)) (lf 139105000128748) (lf 1144027566325088334))) (node (node (node (lf 13221568645) (lf 1080980471687282772) (lf 13221568645) (lf 13221568645)) (node (lf 12819259563) (lf 7231889365801174908940) (lf 12819259563) (lf 12819259563)) (lf 16040927463) (lf 3440987)) (node (node (lf 10805682313) (lf 122606285062156) (lf 10805682313) (lf 10805682313)) (node (lf 128107132035271) (lf 765702107344224292) (lf 128107132035271) (lf 128107132035271)) (lf 69826438324303) (lf 13087801524)) (node (node (lf 303139) (lf 1826976) (lf 303139) (lf 303139)) (node (lf 696403) (lf 96768163708966) (lf 696403) (lf 696403)) (lf 134706483601589) (lf 900825489194156062)) (node (node (lf 59927477723149) (lf 1062977070374420584) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728667) (lf 114362363281476) (lf 1728667) (lf 1728667)) (lf 1148553160883421374) (lf 1144013272942362668))) (node (node (node (lf 11208417415) (lf 9371873840927309676616) (lf 11208417415) (lf 11208417415)) (node (lf 12953575583) (lf 1071933684510588940) (lf 12953575583) (lf 12953575583)) (lf 128108608430249) (lf 3482023)) (node (node (lf 10134659219) (lf 1062972117002059788) (lf 10134659219) (lf 10134659219)) (node (lf 7315529803) (lf 1062946279820984368) (lf 7315529803) (lf 7315529803)) (lf 1144046262788341966) (lf 138551351337084)) (node (node (lf 125906229502117) (lf 950356289538883622) (lf 125906229502117) (lf 125906229502117)) (node (lf 9003002017000365523092) (lf 11408998442) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114800375) (lf 8855446048566051340318)) (node (node (lf 3288686607) (lf 1062937482117349384) (lf 3288686607) (lf 3288686607)) (lf 2089183) (lf 3440925) (lf 9298086849239174463532))) (node (node (node (lf 11476770955) (lf 9298239993616737894484) (lf 11476770955) (lf 11476770955)) (node (lf 1613893) (lf 1062937482520002574) (lf 1613893) (lf 1613893)) (lf 16040960235) (lf 3473791)) (node (node (lf 86871553228934) (lf 1098994317085540366) (lf 86871553228934) (lf 86871553228934)) (node (lf 100949364644899552838074382) (lf 15570567272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13577312604388730732592) (lf 136353670520916)) (node (node (lf 97318121808009) (lf 122607358148656) (lf 97318121808009) (lf 97318121808009)) (node (lf 2023623) (lf 1098975073886765104) (lf 2023623) (lf 2023623)) (lf 2072827) (lf 1144008874627416108)) (node (node (lf 7449600015) (lf 882780298319200264) (lf 7449600015) (lf 7449600015)) (lf 1990885) (lf 3326257) (lf 113262584037454)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008916280579457096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573477) (lf 10738565132) (lf 134702322573477) (lf 134702322573477)) (lf 16443580645) (lf 3490127)) (node (node (lf 13892837519) (lf 950356287525617672) (lf 13892837519) (lf 13892837519)) (node (lf 40136939708425) (lf 7674611227969055965204) (lf 40136939708425) (lf 40136939708425)) (lf 1135039063399416036) (lf 123158389915744)) (node (node (lf 10551960982613777399822) (lf 10738098236) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 62128917192777) (lf 882795691481989156) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515) (lf 8264916051025648255006)) (node (node (lf 33538124898317) (lf 130856849883196) (lf 33538124898317) (lf 33538124898317)) (node (lf 614427) (lf 1062963868517138492) (lf 614427) (lf 614427)) (lf 139104597410012) (lf 136354475606112))) (node (node (node (lf 11074183301) (lf 1080987068757049440) (lf 11074183301) (lf 11074183301)) (node (lf 137451705614506) (lf 8781415867995595816972) (lf 137451705614506) (lf 137451705614506)) (lf 16577781927) (lf 3440993)) (node (node (lf 14027071629) (lf 1004393985764278284) (lf 14027071629) (lf 14027071629)) (node (lf 128107132035209) (lf 1062939682751217700) (lf 128107132035209) (lf 128107132035209)) (lf 8523735119) (lf 16644595892)) (node (node (lf 1466531) (lf 1004399484933111844) (lf 1466531) (lf 1466531)) (node (lf 1728659) (lf 129753513033766) (lf 1728659) (lf 1728659)) (lf 136905641205973) (lf 1080969474289303582)) (node (node (lf 95119232770189) (lf 15839420524) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224371956932425629850) (lf 127557308317776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3514795) (lf 1008911881190768684))) (node (node (node (lf 4899020807) (lf 8855446071655795523656) (lf 4899020807) (lf 4899020807)) (node (lf 139650863194270) (lf 7674728317161321299980) (lf 139650863194270) (lf 139650863194270)) (lf 136904835899561) (lf 3277173)) (node (node (lf 1220629) (lf 14966423564) (lf 1220629) (lf 1220629)) (node (lf 5436383245) (lf 127554087092284) (lf 5436383245) (lf 5436383245)) (lf 62129856946225) (lf 927851487487967304)) (node (node (lf 8412526040113556504708) (lf 1062965521677123622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 974919) (lf 8560226092389193351210) (lf 974919) (lf 974919)) (lf 1121531563521933528) (lf 1117024659587334174)) (node (node (lf 7449485351) (lf 6494019600652427411464) (lf 7449485351) (lf 7449485351)) (lf 1585320401457315920) (lf 3440927) (lf 9298113870836938735660))) (node (node (node (lf 13624270987) (lf 9372081013107238862932) (lf 13624270987) (lf 13624270987)) (node (lf 117111478853765) (lf 90169483231246) (lf 117111478853765) (lf 117111478853765)) (lf 16846282987) (lf 105564056305694)) (node (node (lf 2080595987) (lf 950349691261059092) (lf 2080595987) (lf 2080595987)) (node (lf 131405532717199) (lf 15973220462) (lf 131405532717199) (lf 131405532717199)) (lf 132507192074449) (lf 1135030264486920288)) (node (node (lf 1044931881915957412) (lf 1004417077924724784) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1777753) (lf 8707746005082144538672) (lf 1777753) (lf 1777753)) (lf 2056435) (lf 113262583939150)) (node (node (lf 106114751766697) (lf 8707745983091911983112) (lf 106114751766697) (lf 106114751766697)) (lf 1990887) (lf 3277117) (lf 16644571316))))))
set_option maxRecDepth 524288 in
private def p21723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc61e18770996b12442064c5f878631a261fc3d3187d2f5662f835b17a91dc61e9812f0ee131ee1ec8291064a31ea1a7c08705d10d1e19b834684fb0d3c13e84a298e70f4c6394c538a76314a648c391192132ce6178596996304e41124cad8aae158a2ddc225195a089a000c0010c7216ea62cc0fd07a231625fdc13d17f5316e1e88c5a995f0cdc06f8348995b00fc0ad45db8c7619c42ed877787a21dda655c47315ed18663388618995315dc29e8598981304f4604465398c6194a653c3a10221324619c8c908cab195c32a4ca58ab211342af4ca386fa157c231829a8b830ce41e285490b81324629d8c90994307d45444c9f86462f6a0c3c18704893276070811097ab0f3c5ea4c9b878a16723bac3cb0ada1dd25eacbd50235319e1eb8c6699330eac1d6824086a70ce42a48352992b0f4c3b84c8b841e09aa1a2c33704f20d12316c6710c5a0d82637c55b0aba103262ec3a118b931a61e9832d07260f923b9c6770c3b195c30e434b86961dca633c5710b6531562a48c53878a1662623c0fd07a2311a626c3d104a6322a623c3e10c7619c42ed8777849e046a3bac5a518ce0f823b8c33307d519be338866f191d1dbe1ec825d17a11db61e7825518a50f761c3831f07b91c26195830686970d2c3b68c4d18de1ddc1e7876f0e12315c07e8c6f0eee0f3c64a476f869604b43b6434b98de1ddc1e7834b0e1203f464c877107a63154623876f0eea0cdc07083850ada094c08d85db0bba19c433685d30c4618d40878c69068d32661a5870901fa31bc3bb83cf18ae325631d86710bb6316a647c3cf0aa6323a1a5c76d192a0d2c2b18c9386d6324a64bc42302b1324e1ec8c92991715b4645811a992b0dd41bd8c9384ae2f42648c3c506a530ae19c8c2a98b3316462b45e58c061792647c2510b4917e633185f88b9f198c2e74c8d8ab215542064c8b847e3172644c3c3190f15dc2cc465d8cc21972642c3d704b604941de85b28af315ec2bc840c990700e40738c81802a024263fc33d0af2148a63ec3d70afa09742dc4c7b813e0c0a63cc33906a531de19c834e8c8719143214c2f88ee13e461745cd988217322eac0fd0ba931d61e18598988b116462244f5895613d21a5c34b0ed931ce19983e498e314c42a0840c86970d2c625877698df312c3b64c6d898213142064c6b879631645e74c5f879e0f8462cc63b0ce2176c08d4aeb8206025c091434b86961db23b5c39708c6159a1a5caeb0e1231643b78337079e149407e8c5f0ed61dc41e98c4701c21dd42b68267049a046c2ed85dd0ce219b42e986230c6a043c1a58c6985b20e8a3b5caeb0e1231643b7876b0a7a31843ba4c678c76318e338866e98bf2bac3848c590ede318c62f4c6588c61452631c1330ee231862b68bcf0c7619c43378c5c989b04cc3b84aeb98b21dbc19b852515d61db40988771070203846264c5f8eea14f43b54aeb98be09445754c5f84ae1db262ec3cf0aa6094c2d24c5b84aa046a62cc5430ed5315e1c483e098ab0e441e083e898a712cc2d34c5187a6311a627c291059119ae336866a8c4b18f45e7460d8c4a19b430646278cc6189a626c34917ca2f3a2eac1110baa19b42ee811a989715f42ab8c4987ae09642d94c47872a30fa622c55707ae1134206857b098216c2621c52d0a7210322f1c6450bc5310633685d4987f0f0c1f44c3d87ae155c2d944a987a612a261dc54318730e442b14147805e051a61bc2d317b130d603b8bfa8883110421f837c9867120c2684c31883a11b2617c41d0945303660685e6982f10ec60b4bff887a120c5ff816a8ca310ec0b98c0e87c70d9c1b483e28bd717ac12585ff8ca217fa616c43709a130ae1e0835298530e5c2348564984f01f40c64c25979a0242611c2930591308614a801e84f709b41a1827a983f04dc20c8144983b0e3c1be4569883e11ba2b0c56106d215a2325c6610c95306e23b84a098330424083801e982f01540b54c1580aa06341fe816a8ba3041c12045c1871e0d4a2cfc5c10ba1165e2cb83ab0b3d0a261388288982701641be4c11886e11ba32fc43708d9181630286510cbd303e02a8168981b199c2f746498272010c217815c8b7b0fc42de864888f711e423d83be981704e4216851f02be001c10d4c0182da04e4605815b07e60fd46004c0b800600140b483fd0319302623e818c980f09c4021842f050930161388043085e0a1a601c47d094530060b48bff801a06325fec139008610bc0ad45e98cc217a25fdc483031912a61e0838d07cd129625283f509512fe633885da97ef0d842ef86630c5d2fd628f821f0a992fce0c1817d084611aa5f8c083077d2fbe28f841f0a952fb621e847709b10f8e1e983e30b620ee418046118cae184223ac3d307260cbc1f3447388ea0fcc2394beb87a60e541f44bdb87aa2f6a5f4c48309a52f9e12285818b0215fc20644818206007a165c293052a05aa162c2cb06ce0b1223fc48108fe0efa5f2c63d17c719b43124be1868e043c2ebc6270cc6175a5efc5d50cda18f230fc2cf05cd16fe2df861e97bb0e4c1e9832117b20ea41f24bdb85220c1a5ecc29107a60c841814bd78afa16d226bc5770b39135626b83fd09a92f562d2823f8bc6191433c423d847e0ef411e4bd3892a12742064bd1820a04925e7c3cb07020f825e6c07500f20efa5e5c137028d) (ReplayFast.packedGroup 6 0x3843de80df19221efc66e863f0c1e03e41c48001069608b410687c50f82129424489d699ab017407d4c1588560a12557c279155d30361e183ea97cb12d417a4bb1872a0fb24c7cbcb181a07f23e3c00115e91aa61ef8be506911a9e21e816a8cc7024c178400180021f0a330c3570cb7301c11546458236178c33c860b896616a21f8c60b07e118461c983e48b3f1374177451980ee024227ac3c1071a0f92223c48909dd0ac616782f0855f010c217815e85472fe431d83de81ff15c42d84061859e0bba000c34b0002018422380610192031407f80010712337431f860f0b9e03ec116c3910696037c3d5854306aa09dc15687b9180e0ac4222818480c300041c8822d01fe0e2466e863f0b9e03ec0008cdd0c7e183c1c480ff07220d2c06f80610f560ea42a1835504ee0a8c3dc82af05160a3450087bb01560c0a151c06f08d2337c16440ff80020d2c07f82a3088f1efc1e0832f0e120b361c8856118ee31e422f82cc8547000407f80c9016601741c8834b07b60e2409a82a308ca0cc40c287ab0a86054c1738565075a0f141bd85510aae1f1409587c7049a1dd2151c3db07220d2c38482ad066a1584222845f088e32441e282a2888f33743e087090c8219541c887c5091213bc25587ab05ce0ea418483770ac50b9e63b8c7901ca0a12156c4690ac103fe15687bf071203fa156cc1500010a8e1668c7681ff0d2c156820d08ca000402e818505ce1ee460380ff053e0a8c5d840ff99ba18ec1e583910f56150c63b856506aa0f142a88557043a03fa173c39105920ddc2b342cd80820a12156c7c10002337431e86150c82195402e834b088e1ee416681f901620ab414582a3051a1eec27a8306855b337432086550c7e183c31d83cb07221eac2a182e7088a0ab413b8c77078a198c3e242e798c615942a885570c5a1f1c1cd84b30b450b361a5800100ba337431e86150f82111c3dc83db026a1464145829f051a1eec04f8303019e0b3404382e68a330d2c0008cdd0c7a18543e084470f7218fc30783910f56150c2b08445055a09dc63b83c50cc21f12223c39108d20b2432283770f8a14ec2b2422d8cb61efa07fc7c70f8a18b43ba822d131d022625982510b5101861c880df0e1231e2000c7bd070a03840008089018a032407f83df0f7e0cbc030408980021ef407083850696335403780618f7209e41a3805f8c56167c07d40018f7a03841c283370d521a9c02e8cd5019203fc1ef87bf025e0cbc19983290e321ee43e087bb07a203f402f806104f20a341678639068e0224311862917f21864318862d0c220bbc28c82ad088e000207fc7bd01c20e141a5863d17c60d1c1a480ff04f214943dc8ce1872e11a41638cdf86ee159266ac0e1070a0d2c66a83470c462f8c5fc863d07be1efc0978cbd0e31335613b8279095e1ee2666c4b105dd12be23482c481ff0d2c3d580ff030a11a4256c421050103fe0a981510511000625784ad07e208cc00080ff023530561c8865a97ff0f041f44be1884e0a12384c5430f5519c6019803706a119b62a18c768ccf33443e04665863a1f02331c48909ed19862528cd48cb70f041f246578aa6168a327c3110912191e17282ef0c32184a322c2c519a609dc666427d867209f22eac3d10ba918e619b8be088370f5438441478836051a31bc13d182918d609e8bfe828b04dc0a242f1879a0bc21a4c337069116961e785a4823f0f4408f411987a2046208ec3d10239169e1e785a68b470f3c2d145ab879e16aa17bc3cd05ed0bd61e682f485df0f3417742f3879a0bca0a4c1370291050e09b81428c13191430445c78cc2171a319c6670cb517ee33385fa8bcf199c2f346178cae185a1b0c66306c118be336862e8c2b19b430a46318ce218c2300c6010c9d181e30086068c1718e430545c98c721722147c665051d0fc632383f0874718dc1d146318c660e8a317c63507450d8631783608c1318c41b0428f8c120a3a305c60b051d0f761e583dc99bb0e241efc3cb07bd16a61e785a899b704cc64a4c178276305a613c13d184d303e09d8c0e986b04f461a4bf5885a2fd2605c21f18150b2e09d82ca99b310f45f44bd787ae2f5a0afc13902bd057609c815c850309c4140428784e20a1a291c33d0a45056609c815882b704e40ad416b827605aa1f5c3d307d50fa61e983e887cf0f4c1f343e587a60f920b4c13b02d1059e09d816682cb04ec0b2435786720d5a1a8c33906a10d5619c835485ab09d416a428384e20a0a142c27105090c0e1ea830287db0f4c1f6429b84e60a6a0c6c13d03190c161ea830486030f54180430787aa0c1a184c3d5061116e61eb85b88b630f5c2d845b587ae16d210dc13f043504a61ec812882470f640914bd187b22f42092c3d90249049e1ec81268b670f5c2d945b787ae16da61ec571187931fe2ad8c7e8ca304ec3284c0183723002095c3d90255335e126811a99ab12245e14cd385220c941644cd1894a333e2448afc999b1eec24482cf05c9332e1cb8cc988c6157a663c49118dd33161ea829106f92bae1ec8aea99870d0c4c44cc1884611ba306c60d0559315e1e58c56997f0f0423a4097812e026c00f43e187960f8265ec0fd0eed32ee07e8c4c997309443ba411b87a2046a64bc139192d32de29e8562996b15d42b9840c8c1f198c3074603892e32d22ecc6030bb1)) (q (ReplayFast.packedGroup 6 0x62c206471785522bba088c001022204cc38b471b9a820b0238bcd490e3918962a385968223000409987d11a4e1c6c38b811081e3310431240eb81e2001c075471780021c5c3f287c91a9d1c5e0008d610e2d1c8612b82648e2f000462e812d041e34d4292853d19ae1c5a088c71b0fa2349c08880010fc61fac6978d230e42316c29e87b29a5f03842ee85df17f22f8c2e7863b068e0d2407d83df0a4a0a9c2b0834b08d21f2a3eccd2f0e451f4608880010e36349c3e887d89a030e5c23182c08fa3349c6808d271ab21f4438f8d6184ae09946afc20b06951f663f187eb01c22f3c31e8be3069214941a3863f0b9e18ec1e783370aa618b407d87d906951c6e69381110e3600026a9c43b02d5335e07e80e10692188c5fc8cd704c91c6e38d87eb0fca354c3f7c20f1a5d1c6e3f7871b1ab303845e7863d17c60d242928d3599de0d2a697cc59049a09923f7cc4b0fdd34063f28c610fe11f6614f8d010f95191612a86448223000409981108bc7348c2f1867904a6154c30545d387061962278c10f1a6a174a088c001022213c43ee87d91a4e136c1f0863b17f2318c6258d2f0f5e14f462dcc5b0ac113c627881111a4e356c6ac4d5d80fa007a6adc12d000118de03e86369ab31f945e7863d17c633d426d8525000231743f98571190e096413283a9075a319c5eb80c90162090c1bb855d06062fa262ecbcf0c76318c5fc8c5d0e45355e29e856098b7316c6aac41d0b2d13c600081111a4e04b42784cf581c20d2262dc577020a095c1218c030b2d13c6278871f0f93038407e8c5b0bba177c5f185cf068e03ec1a58cf51a0209e43e44c5b98b61c6e62587e889e32f3c31e863f17c6173c27880e1069203ec1a585251a02183438d44f1979e18f45f180e119ea03f45e786410caa18ec5fc8c59023209342b082650b2e11140fc8487046707dc2784111822208cc6aa471d825a1c726aac0011aa704b43914233800208cc3ec87df1a4e312c6a8cc610fc108ce0888d27000208cc6a7c12d0e3d08ce00080e118ae18f45f183490a4a0d1c31f85cf0c760f2c19b812d01f60d2c6258d010e4e1c6c2a9829f0c59044669382330222352607e8d490fb13536104826482231f9407080fd07a2315c31d863d18822f8c087811106920d1c3f883370b0e0b643184233800208cc3ec8c59189609543f042339a4e000462587d10465352e07e8d498eee351e5fc863b18ad1f4607e8c4d04a631643f3423381c20cdc1e881170fd2316462b82330c7618f431f834b0c5a2f8c2e78349068e03ec292829f1a021f426a2c3a907c9350e03b818c999f333c31d4d41806e0a2269fc275077d34f610582649a7713241804cb988be1582630c55319711f4638d87cf18c21f42647c56d191d34e65fc811a9a6f1214041818c9a6b2fe462d4d338076057a698c3f50319118622b8461081934be3f08c5d0e3934b623b840c9a5715f41204d0180ba03e46808ce09a53056c00181689a4f0e141c487d895532e041a18aa89a4b16c42d984ab049a188631082f49a4703f462d4d2181fa046a14dc29b06f9188631085e5023d347e1e18ca89a3b10ac1404d1b86ee0b2268cc2910601331e24b8cc69a2f0b3c3184283807a0a0a68ac28d00c118361c0831904f2183204ec09d003d1c2638483489a2701540b54d118aae159a687c5711a1b155c2d84d0b84f20d1a166c5530599342622f840c97cb0a345f24d07885e0a225f7c22317de08aa682c61d0c81340e18780609a0309dc1a34cff88ee128a5ffc38d17fd33f61c9832d07d933ee620810e99f3187433b85a899ef10dc2694cf58a4a0d22679c03d050918261e785530c1219e42d1477385de1dcc2d14cf186f60492677c4650ac1017e02f834899db15c42cc4ceb84ba33a62be85b299cf18742f04caf8a4a32ba672c56d0b45338e1e183e4999f2fe46318c5d98ba316a261c2d109860c0263dc01501cd2b6e03e8bfa8f8712fc2d442ff88fe0bfc16a47c185220c0a3ddcca5196a16623dcc28d05e11996039809080031994000830b0f720f0c56d47b98f861ee41a5820d00020c2c23285130a2a15842128477094d1ee6332800106961f0418d83110f721eec1c9806f19a611a43e14adf8bc6047256dc7c30f7f0e541f2466580020c2c1a587bf0cca083418c830f0f721eec037846719a60b141c78adb01aa034c01e809d05120fcc217816b03012b6e00087bf06321ee4185834b00de199423382c5061e1eec106813518f6027c16980cf007a02423e3c25518b11f1607e81188f7b041409546658f7e199400047ab87c203f431d8bf902311c66037839708d2334a384cbe30c7a0f82333c77305dd196613c834705ca185e30b86288c1b0d1c5f1863d07bd000600087c28b7f09e43068346845b16fc32c40018f8e08b4199800118a212943e08c51199e1f12307c0f3003d0b362b685a4845b1efc1c4822d19ba18fc2e78cd50f7e08b430787bd0f861f1c66e863b0c3200041a587ab0e32338c38482cc8cc72b6c1548ade859b0e4433187c5078a0b32331c7b9020a199c232832b0aca1eec1bd828d059e198c09146678b06199a671c7090559337e08281228f57337431d8bf91979183e3e1838919ba18f45f1834b06920d1c292827719c209e43dc422d8f860d2c06f80e10f7a1eac1c8854306aa08b4037865a845b) (q (ReplayFast.packedGroup 6 0x23d2015c13711de00ac0e188d9028e225a207c157117d051e1ea83d707b22fb445f81dd115e01f40a3402b826e23bc0fc878d02aa063c0e9802b0bce17bc20788a7137207f427580bb1369103e1ea83d7057b135426d81fc850f0f541ec8147809e02820a2c3d507ae135209bc8ef0f1a23cc15e840e805704dc0a38143028a307c0158413082a0a1a15ec1c3057a063c0f288fb015207f427284df1365103e477840f11e51066218844a881f0f541ec81d903be07944aa88e700aa01cc05042bd826e063c2f885e9028e050c0a280250056103c2098419082a0a1c0e181d912d6240c4b7834d05790a1e14389b691e723bc0fc81550396077c0f288bf1bba22ba477c98d11de26a410288f187ae0f6412f48ef82aa0ec41d7824d048623bc11889591bba055c47581f7130d23be0de81bb07ae0f64128824f0e2a1ecc3a248a583e625646ee81f711d50a1e452890d137a26b41a6828691270f541eb84fd09a91e561ea83d709f213523c6c15512a5055e1ea83d702ad0f2649c81dd127d055e2418de482ab05540df88de82ab237c0e28155122e0f2405b815687930ec41d7824482af228410e80f9120d05560e48917029637a40ab815486a7093412142d7843e09120abc3d506e60d940ab8795016e02fc05288f311e213ac18c87930f1a118c1644157817e029418788f082ab37a40e489170296055c0aa83c907ae0f4c1ec83a506ca1e8c38780bf014a23cc44988f105ba0b5c07e88ef0512094c08d85dd188218bc087856d01be0d4c3d04deb8ace158c2268c709bd3075c4b94de78aa60e043ba4de5887a13626f1c1dd12a924c62e385f0922f052c45b81bf038a246448e81d9126224740eb81d511c2245c6f0c43d181d377e01481429bbb0f541ec807d00aa02826edc0251795376623e81bd184d169e0148bca862f301c142803703090c4e25f85a685e30a3418982f085e712d418b82f29baf0dec35385b090ab0c3c18c88549bab11dc24f4dd387220f1429d8c769ba3131c14b8300850f0aec2108037050d373e20e84250abd37361c383de9b9701546ce435b862e12c432185a306b60d7c1ef8d0505dd190e33b86790c3a190c177835907bd37265218b15036a2dca6e3c45f0ac9370e23e84290382128a663c1bf0076024210dcdc31b26086c2b8859b04ca08142038019198d370e6e38d93043630f46e187029b8f15c42da84fd04c9370e61e8d930436101c1fc84db094636c43524dbf8caa19026d5c3c50511005e004801701212c8e213842b0b2d086e10d826496332c645bc8b1d0362293258ccb19164e069c52d4b19834a06ac5154b0f961e2d44591819116e12c3e58c8193034a2c3a58ccb1903322d1a10dc2050436319a663c18d1b1d319e104834a843736ac1fa8c670aba0ddc2b885b50436331c2128599075236fc10d842507ea10a46e18daf9b5e2c4c52081b116ad36be6d7819f033228aa6d7cdaf164d289e5138b2103362942513c19f0332289a6e2cb4f147206c45864dc38ae216641d4818f18ce15741bb85b5184e06342698077060603245738dc1943e06c4560421b831e0fd4633855b0ae2166c2cb8547043536fe6de84d29b57319c2b885b51b7e31ba512cdc11b5628d40ce8a249b57068c6d54dc194aa2c940cd8b52945328a40cf81b1162128a651e819914512e7e0d18b9e9b7f11dc2418d8f0b3536f605380c1060536ee002801501d136e6001800f01d136de00c800b012136d664c859a9b6710a40ad4db183fe0992354c3810d5136be52d819b16ad36b62168158942b28540cc8a129b5706d45854da9963a28ac0d78b2c9b4f287c57e81a315a5369621481589a2710f46894da3863a0f7a6d0c03f00860d426cfc3f509a536760b5855d087a16e26cdc0950239366666783e09b2f2e1405f8a4c9a6b34d431e4d95847a0904084818c9b2704fc09e823c99f733ec2ee4d9197a6166a6c7c3ab075a090a6c6c33108ce0b226c5c37901ea0c0c6c4c2d3003d361e1c782c89b0b07ec4074d8384a20492333c039007a0d42092c4bf051a0b3c33385aa812f049404b4a87996a166a240c1e9150d04a620e8180812f025c0928129024e03d42404d8180d6019400f4cd78076335a624c57d189135fe07e85db179d35f607e825318d535ee23385129af304140934d5980de35626bbc5530ee9049608080f3024935d612b812684370eb464c8243043600540c64d73870217745fc8c4117c618ec087834705be0f7a6b8c44b00c617243264d6f861e333616782f28c1f03d4307465986360b3c1468ccc8b3f0c6c167859f0cb12a5e12b8a9699e30ca41f54621851a093c3104867896a219a642ccf107d20da41b58c8499e30eb41d5825b19e2096c2d94d6d81c22a6a6b5c393065e0fb26b4c27915dd359e16a83be8c430254310457b8af616e26b2c48f0b1d356623383310589288e5118d651ab22d040d88a329acb06440d381a5146935660cc819b1485288e6ac8b151446067c5844d599ab228840d58b0a9ac706440d481a516a535860cc819d16e535660ca81931449035e06b80f69aab00fc6a7c42d02bd352624d81cc857b010414442b7857a0adc1be4d358c2a0ba2698c2e90c2e0d22697c41f1aa9349e0cc81a51695335e21481c902bd3176002818c98b70c9c1f547d1838630223e4c0771a611ece0ff81d28e3b) (ReplayFast.packedGroup 6 0x964132496d861e20b24b5c36919d125a614882d28af737542bd849e92cf0f5c2be8bf10485198663c838f0cc12596029816a92c304e4111427d871e09f24aec2551109256625a8ccc92ab0e4c1908c4e92a72c6c1478b4892a309cc19d837c929f1234279408d811a023c00f494798621074225494594960d0c504494396da2ddc1a18aa2927f0b241618421051124ee19b862e8d231a44349801e8f830c943e0493986520f9c1b3836b06060eec09145bf870616fa45fc47d117d02262a9808890ab0c7442a428f83223582137c26f051d015e02b8dd681af014406b493780ee331a497c3951959249669c862288630e3421849238262321248cc2211aa9245e1e187be922b15dc62a4913842e31fa2dac307060a0a646c4457987ba0c7c320865509ed156e2ae855b0af231b42da42ff8672307203fc3bf00fe0bfa323c2cf0c8d193e167864e8a9708ac111851f0a95243616782f0920f0c2419a49038a7a165a480c389070a1bd247dc6730cd6163247ac38d078231da478c275080e09cc200832911e123ce138827308020fe41c9832f05820b0c037846c91e3134418048ef89a20c22476c17702b50ef61de859a91d7289c6e248e7840a09aa472c20b04d505060a08a25036628a2471c239077d1afe2bb859a8d7709c435f8dd30d75238618783190dbd237e195827504e634ea46cc27104e63402465c1790b7523260bc889c917f06f425148bb829607fc0c248af8dc2338434f48a784f21b2237dc6e904f21bea449c58104811f0e0a5822485a7026416983028f1b375424f84790b61167e146838b04f203841a385bf0c4618642cf45eb89561114287443187820d42207c4551a11050e07e81428763333c66e43af8bca19ec3e1435386a60ebc4b381a512750ebe0c988be86a725dc49f819912c90af63c582530e190a1e01e81f3884e0a22050c953134a06944c6402b857a00ac00080a1123a248c0f98193035a2464357892e83e7247449181ab116d02861d883af01420d4c050828703e6103c47882610862029c4704431886222dc0cf8922886300ac633440f91da02c449241f383e602840158431081e07bc143c969050e23c2218c1f30142224c453440f92da267c0f4819f033206844b088d912a226e40b688a483e70284015800103e627140f7897283ef10ec0b684231a5107ce1ea83d71abe1352050c02b075e22ec21880a11bb211f44498d95031a085c0068005003201dc0f981f7128a265447689a7119606c40fa895d02d605941f9820b0942377c2c185ea879323640d8895083ef02844d288bb11ce00ac449847d075e365410b818d000a00640f980770f1a237a0f9c429119205e40ad40a1934a270405088eb11ce00ac0db81b303e5028645d88eb11ce10c401583d507b201f461380a1014e0fd46a6800302b60f220f9c1f711c622bc6008c3511ca07cc47a41f783ee07c44778c35081d23be4a88c0112c123ae45d89a891cf00ac12783d707b2094439348d7909e12fc41748c988fa04f41b98375180210a4221840c91770f5c1ec893704c2097a1e4c3c9119222ec0d988d68fa304fc09e82448d5f01dc3e8467d8cfa316435748c387fa063245fc1911285229e4d2897303422702452c03b1b6522861fa815a913b108c44dc03b02b51e5e3cb88c31192069445d47978f2e24fc0d58942913300340c64797834e06c44bb478d8362254a2ffc42302f605d601a815a826f05d409b43c9879206d40d8899a8be717242f6444b87fa128a1e4c943036e253a1adc2cf0ada0d6a1a6c43d02cd0a1e130891883c7085c29141578876059a02ac05502c905560298164826f014c023c43b02d100ae0f18137031e0f541eb89a5005617fc2f98155131900ae09b8047031e00ac10e82211392092c09b804707620ebc2c58157138100ae015810d1225055e0e08244826f0814218404783c604dc0158087031e0f541eb83d90396055c03e80a1050e08dc1e4804702ab07f426d84d5138a0f541eb8154808f011c2f885e90b8e377c4a188990042018c0868915120202cc6dc822512960d3415389468793011c49f8977114200a46ef85ed0b92018c086891d120e02cc6dc822512fe0d34153897c82af00ac04381cb03c6063c1ea83d708961e344e284d502ae136c1e48ddf0bce17bc0fe898c8f1b063c22581e51319112e47188eb1bbe179c2f783d507ae07f426d84d511ea055625a815483c710c40158087031e052c3d981ff0396078c3c688fb089607944e244e58092018a225c9531bbe17b42e48029010e0f541e9898703ea2564225818511420124031829d09ca033a225c98702ea260448e844b0f2b0314289478d9bba01f4143817c89cb141419a4137886200ac043878d02961ecc0ff81cb04c6078c27281368f1b0f5c1ec89a904a2093c38a44e59bba02ac0be444b87aa0f4c03780c512fe138442a82ed10d110c615e8936826f04dc21841e38f2a055c0bf4137826e078c4524137826e25e2218c8f5134e07844c342bd87a60f6409a415589661e5a0a3c3871b31050e2b68bd4826f07940ef88ed1bba2572015c18f11de00ac3c680250286179c2f783d507ae0af409b89c4805704dc47781f902aa0f541ec802b039a072c0a380730146028444e805503aa226a0a3c3d507ae051c5f6843111ce0754472443183ae378a0a3c96d03ae)))) (q (q (ReplayFast.packedGroup 6 0x14ec6488561187209c421080411b8a0dd42ac855517ee103465a8ac29197232c11249518026007407b89509b37093c6cd47bb9ba614ec1e28b230f750c8e1918d189b2b36946d6859699e304cc6784c6d82562cf2566c33309e92b2619684f48a5f14bc63643e387c613241d58d0c958711ec2ca4a9388ee13f425149d393a6068457349d3890e274c5668da7159606b456382dd01822b3a13dc02d04f5274e6ca8ab7031e10bc54989d311da3922549cd95156e063c5fe8a93158605b47244a939526365455b818f008610bc0af821d045e2b22724cac7035a2b2a6cac1b31b2923b601a88ec9c8f391c55b81b11595391e0cf819b15752a4e07c8a929c8b302c1224e43943e2b640ca8ad29c830e4c1908d451a3138f671e8ca49acb09246b24e3f81c20d1a71ec6230c32340271dc55719d138e60998bea85cf0f041c6854311ea389c1734e3782662ffa709c76f04ba15f41bd8e13024d38d6102812d04c538ce102872082270e840894e3181c2043a717c4691c4938b61ca813107d930a62ab8c289c570f141df4e29897e2bfa713c4210abd33161cb8cc49c4b0e5c1644b5985f6135259ec1050afa097412149e596b20aa44f24b25967a07d4548476d97522d5c0f58b3a847f09543b6823f1a412c5629e8cee848f04fc09e824685ab0b541df428f962a358c1478b40962b2c5459281971615388e1c883c5087138860bc8c968437096410d4625892e189270fc415036a169a6bac1311ae9387630c8c6300c2386e1af85a28eeb0e243ba4ded849237b270cc31d19b92f361248bcc936f315c4db863a9c2f097461e4e158936240a08fc3d1051a025408f81249c2701fc2dc4e1180b205a2707c55719d538362ab85b0887316642b08563087232d2705cba7164e06745ab4a298786126c35f4a258116296a308c41d0ac114ae20b852a8c0b063c251452b868609ec302852a85770aec3084a21838217fa290ca25145206dc0d08a208453146c29082288293104c0a44773825e35aa308c42108e1048e197861082030404091435d89120b3c258856d079e0a3432c87730c360d7430a866b0c5e0ba4085858e87370ca41cd4e0993fa0aa45cd4e0785a20c2267cc31119f1381607e8c6a82bb19240ae8423058d34d6167830f091234d466e4e03825e11d2095c25d020a33a45eb837b15b604aa6e5c03508460572077c33f067203ba6e4c0491b5300840314d9d9b9236a207acd9d1b9603d40954de98ab215542068c431bd1380623e8479048537267008dc9034a069c52a4dc99c0229240d88dc89c0306cc0da81a914850a6e220829a97ef0364073493986720cf42a7439b813e24e409783a9075a0c0c1bc8122823f0e841cd8bf7023d37fe17a811c8b6315f42d84dfd838202726fdc3c50a76321a6fcc333176137de23e8c269a1703842ea42f58bc20a8c30e835905e925661888958927304bc49c4ca58706342a651cca51945049618681249b07154c6c14d8b81e6362a02fc38500bd167e188859e9beb114c2af4df3843e37c628f854e9bdf10f4619499f8ab2159a1e4c3c9133d2b7e2b6858e91231f1c4484679862619e404a8ade9bdb122c2c74de988b215826f2c5fb0b89378e214814b094525a619289689a7f0cec69f4d7b833e2d2a4b0c13f12c1082e1058d7a9bbb02fc05e851488370a5c20d45db81fa176c1ef4cf9896233e40304dd7847e047a69ccd390c75373668283de9b8b002400d80e69b67344c0c145b3821a0baa16cc2d91275156e2ad85b290532f544144d95833a2b2a6c4cb2319e5358601f80ee982b0d9c181435186a2305463c4d03851a373431d86191a050bf617e83be992b0f0c64a4289807a2c8c1444c9b8a92326a330c3c50cc1357e12a811e9aab109c2128c769a9b00e40744d3b840e000269cc61917a934a62458ae09a4b0954413499b95fa266c57b4d158402000254dc0f915353426027801e983b321457e4033806603a25e6c08b0225228601d8077037e22840c642d5979a0b522c6c2e5183a1632683c3e309920c9c1d483ab06020ddc2d84d01861a345206ac07301a90b6e16d8112921b02544864ccf8b1e0e741724ccd86621452158c30f0561331e2338184990b109c1404c7f85220c9449f45478a8e14d42064c67812a349262dc39306420f921a7c1cd0396121c1a749678afa259c1218485890a0b52615c38d185530861398c20989f021c1754c31871a199c4dc4aa3996a2a8a38dc32105220e4c38d8954983f123417443e389920c9c62d83e307c9307613b852511e92fc60c88b2697db10742354bd5862202544ac4b778622025408f8ce712b12a8e2cd85990a662f4a54cc43d030526561f98994949705f460b818491df1004139840704ea23ba513c1ff04d5275e0218d0693932c8c14049c5884a22fa4e0c03f013926f60a5822a88130fec20484a293730e346158c15086126de6318088936b069459649b3827204f40e549ad891a2bf2330c5490cc125ae12c896b07d126a60a587b2934f11f424f499b883a11ac4cac3fd093d01a614a8069058d263654c80f913ad261e0a5811092cb05fc4b2818486cb0d941df4643859e0c3c25f86430b51260618783de813b10a40af4099813202724bfc42d02b925f65ab8b4b034a2c4a4bcc5710b3525de12c8bd68927124c206497397422d8c0d08bc292df) (q (ReplayFast.packedGroup 6 0x23261c28cf484f7105c13d48af91de0182453c8f100c122960e288c88e130724452448581061212383c8df00c10ff660783fd184d1c160308ca28df70ea44b346f980de363237ac3c118611bc601e82871b0e2f82377caa917211bb620a8dda8dd72e1453481af17851b8e5348bc3036a2caa362c76f06f631f2355c257013e35e234fc2e3173519e612a86788d1b052c5f746858ada08fa2d8c0e1141628240d28a06824f2f240938bbc899f0dec675432d86862842179c0e10e110bc61e286c4824f0d0c55a406185e6018417881270d0a101c200832d0b62133c34a832d0d1a12c4005801d0dda2434343432d84e2002c00e832d0d060ccc27a868701d22362030c2f1024e0e541e980610d3e1bac36e469f824e0bc4355869f0d7b04cc6fc46ab8266314234fc2f1189601840938e390e0e1c14138840707f20f0424f8489026635ac37d8aec80c3049c17880610b421a142038401026637e42678e28874704cc6b54061824e0bc4342806106220c34368832d0d850186093869f07821b2419b80fd0d0a0f341e186d90ada0b3c1d18627127619cc30d82f100c21b4419686c3114e0e0c71f4061896201841af8ce48d3f1a7c1788127072a1a141f286ab0d920ccc19786d10b3e1b0a355c2f10dda049a34fc2f11c72049a348c3850bba2f8c3778cf48b630bc420384010aae134c2d84127824e0bc4348870118961b32348c1270d220bcc65d86888d23049c17982f10de21bfc34480fd068209c448080e10d22046c2ee85df0d7a2f8c2e7853d1c7e03ec02e86f5115d1a4612a868886b7274c56b42f3824e0bc417986cd04ae04b4131869e85e70bcc6a3812f18a20fe42038c69093e1a1413884011246133c38287071ad632a425a848917710bce6348685080e10042d084cf18d20d6c25f82f286b70c2c1888e2d0da10bce0978c5107f2101c634849f05e60cbc7168bc10da2122436c42f384e209441798d830ad615b435586d90782095c37c827917550bce36186e30dce095c2448bac824f0bc41ad8691020a1a1416788e11c1e1c1436e812d04ae049c049838905e634146d148e19c1e1b74349c20f0e411a46321868486b70bc4470869106b6312c368435b8d0a0c3c1ad8691155e1c12348c685061e0d6c69c8cdc86b71a14138800b080e0074200868d0d02312c267869506b612c434986911ba6243607480e11569238617886850e2e23846a98d03121a383425f8694921b1a14178871711c2354c70687171abe0e1c4c0863b0c322432681cd5b1a061c5c7068d5f955e1ba26adc7171a061a0a6a9c71711c21a1420384011aa6312c26c4d538956340c38b86c28a430e1c68086190a41351e70786dc9a830b8c5344cfd872e0b1a557c095097e09546ff46578962195a479c587194d1c0e1268d208dcb02546af46a59a8e366a178c685059e23cc37e830f19ba18ec5fc8619155e366c34782f1012635e412b86d285e309c417882f30dca1c0c6ac86a4955f1a1447986fd061e337431d8bf90da604b46cd868e91e71b4c0998aaf0e0623cc372859f17fe1bda557c133066633f45ff86e5061a09c4005801d0dee03a40708aae9a7f04146ba4cd1969e2d140d28b0c8deb09e437a4ca9825e2ffc37d4c9596ae2de40cb8ba699270ccc09784a8956310c448c88f4952f0f6c09a495180ba3382009c401002605aa290c63b130105060a0852085470a8c690469184e2002c00e801900261a1c6e9869091b309e40708ab0865b0cb446c471786622362379c71715ed1bc613886ff1ba61bd2377c525125d1bb6138800b003a10c447a854301cd1bae2ab86b88dbf0f0c362c5770d551a1634286c48d7333ac4a846ab87b2041469f46858d0a1bba34ec17b1b951a1635c8c930dd6312c379869d0de232a41e186ed01c21aac34286b3825a1aca355c0fd1ae6348a34ecc4b0de6324c375800b003a03a407086df0dda1a74292838519ea188c5fc80e11a461a141288131152d1a761158aad04921a740a586aa8dbf0e1407083cf066e09c462b87090c7618f431f852517c6173c71f85530c5a03ec34e805d053e338436f4c9384e2374c1c886f10d72150c47a8cad0dda1bcc640c38918c1050e12a8142877b0eb41de47f18aee36d23f5c4b51065124e24c84928fcf0e542af464f851a09e432747df885a37ca3ebc0ab04d51f5627581fc8f9f1eec1388dd28f770e443dd45bb996216ea3dac17d1aa60612392c16b17e5098e10482628d67095c13346b1841a119428a46438aa60944321465b8cee1874680427f84fe0ab6099800084ff025c6288c950fd61f2c1e18bff07d61f543ee40978fae1c943da8d5b04fe025c000427f855a039432d87cf071e09fc1aa85430fe1196e14e87f10722150c32d42ad8fbe0e1407087d70fce315c384863d069614945f187f1055a38fc13c87ce812f1acc3588257012d196e32d83548faf1f5c3f84bdf97be0452392c7251a961f9a3ebc00102660e543eb4c2b8a8630aa3ebcdf91ad62ffc1f683290fad1f2e6b587ca987f00e464080e88f9b324c61f47cb8f9a31446fc87cf19a21f2a634c12f1bf11fb62b681258aa6094409247d78fda1f7c3e7859f0fad10ae1ca8c69065a118c3b583c10ac20ddc21547d58b3e0ca43ea4c399b42353a215c2c11c4a10ac6a0429b98260a6a2e6c5cd01f52b0e1e283391ba6) (ReplayFast.packedGroup 6 0x47c1148193035a2c42114cb1b03422c2208fc28f1ac606cc4a940d1841e09ac107850500be259c5a98110810704e451f815880bf083c08f805f0106322c099812d0b2e149435f83c5022208a469780d11b3a16ac481846502b108a608f8c8b01061afc1e28111041e377428785151b3a0cac062823881a3020c645811f041e02fc61a85108107322c107813300be047c0418339078a24540684083841e09940968491023e063400a807d000a1abc1268133092e0f7c02f813d022203a404184d90a0a1144067840d144208a4396808b10111366248811f041e09940c68005010600540748237025a0034099849700be13640af82270a4a14f42d5c8710e061d6226cc7b502fe031431a85128107083c357811f022212440c68005092e020a242c2150ba10f7e139827500c20cac1ef40d18d7e12442bb86af01a21ec21efc30105432b6c69b830284d331740ad42398906086c2cb842d031a001426c815a8107056c58c405f80be124424b813d041e15dc041832b0a0a01842428269191a09942b385610472164c1b2426980be1244041833106561214134838906160f7c31e8be30c761acc08f820f05422fe4132824d031a08dc6908005002a03a4113852511921d42150c26b031a1abc0888005013a2c62134c577023e0f1448a82a10319020e359805f023e04f410780830f9e09a43ec435188a21032134c491023e083c35783c5122a0ce42bb80d1831a0014084809d0f2d020e359811f00be124410787ef04d209940c68005002a01f407480d10222020c04e83510e55020e0c68083046e1acc11385930a7a022c2d580e10ea116ae45988b104750d4604585b084d31abc02f42298aee085c29a82290a45017e08f813d041e017c5a986bf0b2e0ea4292870304d21444581848315b634e42a3818d186a00141a842698b2e0c2c681824d0fe209a460580bf1b3a04421a8cd4f1b3a1eba02fcb5300bd0a86002808116920d941a8405f8b2e0e24107852500be120c288830b07be18f45f188c90d661cac481875080bf04f402f820f0e421a1a02fc20f0a4a0384354830b0a22047c56d80e100be01746a180ce823f04f41078583031e126c2cb85250e4228a410d86bf03160f1408f83cb07121aec34380e111921aa402f86230c560c2c2ec82650a22093425582a10e2a1ac43b342a198c6038419b85530b5618b41d08ca7009a0a84718824b1bca36a2343c20f0d0e1d4469585150a1e333419584ab0e8e14843a546bb8936165c292820f0e0621641298d030616145458186f71c2a1aec69546f78dee151c40648598712083c12785db15320c2c632887c8e072324311826517f21c0a08fc525124a047c39689030eb1047e2928d230bba2f8c4648a9d0aa61e64598833106562164430838b023d2cc63588870924b1d7443a80fd049e24944644b038a2210dc28a4533878a15cc299859896032c04581819316092cbe5978b3103222cd2597c1a503322cba69cc2731a7201825a9c3c50d7d2586004801b01d2258254ec25510e9202669080fd0bba31047188808953321743aa83198632340a51fc4511969136624184ff1532136251ec19f149928b65168a35832a064c52d4a2d946a06ac51f81df145928d65aa81df1661281e4ef80f91539259e4b38a35147a06545034a3d946a2d4c0d58a3c946b06b40d781971469001e00a80069a830ce47154d3986560c0a175c31b04f20baa568c9d315a131de0758d6c86af0f141ab4c39987231da616c47709f230b2003c007012134b623481849a5711346214d09885a34ca32fc171192d16de5a48bf71acd11b6625825908da197c2ae85b69a070e241514cf58702176a664c105048532a64a2865f178f13544a2871a964b2c945e34ca397c623222adc57d0ab531ee18083030956024c6eb85aa9863000c10481510f69309e18e8446979701bc6704653825e3142277c65309dd2f060758901044904260c68d3702120efa5dec3970aae332223fc36f08fe32322ebc5d7194923be12e88ee92ff087c4bf4bbb88262f2a5dcc5c71b51112e1f9844a975b25145494bab8a5a148a5c8caf515de0b7c50f446f884605e42374b7396f22a3c0ee8b3a81e303c464e4b49800a31ea3f0c13515cd107e2ab8395125e107c2b347db9a262cea094c42902511f4e3ed87d309621f82485c90b133126ee08689a09217043448549ab835e26624cec90b13760d0c4d54993845e264a4adc95b03be26725a0c2e3132d0cee09e833d067611f4214840c95db0ce44eb403786720db41b1803695532aa4488403783e6321401b82c8956b05fc0c28aaf80a61a9a554c10d134522ae07c88aa952f048409a495f845e257a52ac5670a99292619c833f1ac1290e01b81f2942310dc5084a3381c2202a508c33d067610746964039807203ba019c339067e00ca504c03106760cfc0398d089147242407c88a286cb0d8c1b24a07832629524b3c967140e28cc0d08a42940f06dc0d18b4092cf29245a4819f16e525161f983f509a10d161c1834492770ea418049239246298c5db82e11775248e4918bc305be29ba491c2dd1a812436683825e91c7209413c883a847708ec471490181b603a2478c945148923be0828d2a91c30a0468e8e268a5700b429542f387020bca46fc117152d23661c28e3e8b4f069c2d347cd82621f323f3c5570fcd))) (q (ReplayFast.packedGroup 6 0x1cae24c845d0a291bde2c18a2904fd1aee097829a8137026c02d46ab8402060a343c31515e519161de88388c57172403145b997aa339c6cd40d588ca052c4b240d381aa034a2c6c48d012d0ef62c68c8b02660ef222dc49908b614522c6c3bd0b1a04c412b8bd106d634fc1f680b50e4116361de858d0786086c0998cf109aa2bfc34384bf0966218a2c6c5b90b1a0ef40998d6b0c561d1a2dcc3bd0b1a0a740998645143e0a0c57785b906522ec457a82a505ba266a2dcc4d515fe1a1c25f85b910ca1a14431468790ce21e2322c29d0266021c045864506522bd45c882e11839191626a8aff11ce1f4a1aec31106b916361de813304b215f44b58c4912ee0eb41b4855d07da0ca45f48242887f04cc473441b8aae373c3c643bd8d660ef4009841b18ae18ec6318bf9077a086c21f80890d55120606480bd14d110fe2c68878883721bc3a680fd077a086c43a85530c890ef620d83bd18ae18ec631868704ae10fc24046878d0e312c20d8c570c7a1aa41c483bd04ae38d46a84687877a106c62b863d0d5238cc3ee441b877a095c1d28798877b106c3438c570c762fe41de8c810d5732f43aa46a98cd631045e683a11ac90ef662b863b17f20ef220dc6870b42315c31d8bf908351a1e3a6887301fa313443a8c4b10e119f60458c1e8cbf15842aa854e8c57217465d885a8c4b10dc2b345fb96f209845c945ef812a2f922dcc4b30e9d16ae211842d0ac9164658c86af051d16363e3874e89b309542ea44cf8aae16e2240c87f189621ea21fc0890f3634f443b441b997a1d546258750877b32f43a943a5825a098a14dc4cf0edd08a60e981cb1aaa269a113c4b10ada12241678e1d0c2619a42c6420b896612d443641a3898e106a041c8030ff63204400405f94b62e9c0d18b5680a704b4355402f99a200bc0cc84d8805f16ac59040138026083c02f849b039e023c2cb83bd1a9215dc35f8245078a2fd44bf8a27017e1ac2009c20f0106004c017803b010a18940ad826b017e02dc0294085813a353c2cb40538076083c289809103060034353402f841e004c114820f010a00bc041801300a60d2c02f8b090a26082c0528a7b03d20d34580420b841e2ae2042c20b00be004c017808503ba29e40528ab6810b020c107805f0026014c1a5802f1602021410782288417083c02f80830026014c1a5802f03260754580820b017e2aea105c20f010b0d34289402f80be083c041801300a60d2c08f8497161e02140d28191005e0a746798b4d054a0aa466880bb13c100be041801300a60d2c0428191034a083c02f8b0f09b600bc19885130416104c0ee8a83014627840acc02501a100be041820f00be004c029834b161e02140c881a50826047c24b84db19e62d3401781590a260d3459780d113c2028c0ee8a8282b302fc5654085841e004c114820f00be020c0098053069602140328025161e104c08f849709b6144c0ac80d104170d345974163800600340484159853a0aac1548cf316f5034602584331ae1021602f820f016e02ec0518513069a2cbc5638199090101964f5819913bd014e041820f00a609aa009c05f041e004c511808319160d2c029c17f030a014c35387948027083c135820f01060214216801302be00d406880031232017c26d85830436060c3538513065602cc03281590f5a1edc25f8b8e80cb03940fe85ef0bf6092c54781d716aa07945414013810a10b460580d10272020c02f820f02a2152429a826b0222259c24885910026060c0558065048a0eec69c8c188027004c206816318320912042c0d1041e020c2cb808500862f84198806f041636cc06740858b2e017c04289c1043a00fc48a80e901b215dc122416b81ca2de46bd8a4c810b03446ac85970272020c107835704d61584099812d07320214009816b0006058c315809c82d7017c10786a702d6144c21f832b0aee321c1d283a7075a0a6c12280dd01ed0216107826b0b2e034409c8083030602ac035809d044e02142e8c2751a710216107826b0156017c10a8d81190e0ea41d6808481a32ff4068834b041e017c4b384fb01ca17422ddcb47148e067c5b845b196da29140cf8b4281a33654312815b000605941a5820f00be03945a580d1149904de0ca81ab16a103460cf8b7503d62cd2041c0d1026e04e4697805f0b62020c48c821d0b2e16ec27c8451047232d42cc85d9875a0912041c5b1026e04e4697805f0106227401d8db708a2024403a85d90b2e18ae11382170c05176609c8cb51c89020e2d8820f01a204dc041805f01ca19844eb85d196f229340cf8b4505be2d0a2d8c20f026e020c2ff8d2f00be057c32f8d33007e259c27c8a2d02b3281c51e8b7881cb28d45ab81ab1481020e107813704d604b409c8d2f0b0609fc08883c50a660994126867d01ca056404184510c06166a072c1391a5e315433080e5196a11440ad413780be083c2e88a230b0609fc1358265025a0444126867d078a14cc1a585b1015604dc2ec8b1314fe07a458345d98bb22d2c54481e9166d176626d81fd0be217a42ec81d71bbe29022eccddf1409174602f820f04d636dc05b828f02220f14299834b0b6334bc228817d0276180c54345ab99a2064c58b44d9969e06445b7428f92fa0a3c5f88b78851f349c0c98b1c847309cc13a830100c1034610780d1045302fc135411f851e) (q (ReplayFast.packedGroup 6 0x27f44618ccd180e2e6c704831e918727f45d3841116f221f659381a910f700944c742bb96f22e9c43d89fd10fa13fc5d08ba7086e0aea43ecb79145a144243dc48b0696136c02581df175207f42f885e90dda2c9c5588a8714b617ee0df8a268917063c0d781a914b6227459342bb857621ea18fc02701a100a63cd8b3b14b617ec4fd8029040a2c0a014cba700522c9c3c2831f03722d5c0f48a8f016a21f218fc0011186122c3c44029836a00a470f834b0bda08142e487850f060c7c4fe80c710f90c7e0258063063e254a2fdc79b14b62cec5d389fb16022c1c59d81f915ce08c42fd4b078f0a1e0c1718b9b17fa06e45ab81e9151e0c7405a8ba09607022c1a54b018f36296c5d38b27036a0d2c1028786947f012c6d449fb8f36296c4fbc207041e022c00048c38b2e14f46ca479b8f3629fc59d8ba9014e28fa3cdc0a70f362cea298c4231821059e0b388c2898314c426048c3972e0aac4fb4167854a0a9c4fd416582ce05941f9800302b500360b28167001a230a57fcc8d06ee381a3a9c1390ea52b1e006800500e12ade1eb817d0f6a015c6094ab1886e108c2384a9d906e2084306883e93432aa446349099342265c1a1890895330294135479b8f362a3a544c1b9090609a2543c29d177129fe2418a7a8edb07d45478dd90ed9015602a8a8e94f706ec6a14a7982e6055a51fc1f5151d28f60558ae6946b06fc61a496b857e25aa516c0af13d528a60ef8ba915b627aa31bc637151d289e0ea8b56937b26f45ab4a0793ae31541574a0581622b9a4f5c1dd151d25ae27f896a93c302cc57349bd83aa2cea4cdc4770a2525fe27d8cfe8833137420c497d8852071c476496b886e05ec660495391662e8249fc42719e524960528ae6923307945d44913980e3822477c1ef175122ce0648ae689b313645ab487f810e2e9c0e9869f980e1a7a43ec2e1174121ee16e8b9a90f3301c5cd48779a4a1cda439c2fb17d121ae0fa8ba890cf38245d14863878625e2429c3110636214a408c4b3096a21aa3edc0b1151d1d560cd8a5a8c5f1d5413c87488c3707540eb81d90fb5163e43188428b1b12243a1448f891e163444144d983b22ea2247c48f09121f8a177c2cf09620c441e7862f0c3619cc70d82ee897713640c784bb10222d24641858e902312ec26c8aad01c2219c3db8c911021219e43387f88b1f063c52d8873031e2e9c2cb81b50b1d21ce4e08b27033621ca43ac9d315c1196e0d38aba8977136425d88671c6e21d45bc8d850976219c71b86930cb521d64098815031e083c40784b309162ea45d38945183512ee26c87fb0f6e12ea439cc0916ad1ede0c787b7071a0f0427a8bff066602fc06488648cb7196c3964865831e2192438c5fb15cd0ebe12a83af0dc921966ce8a231aaa300a2c7c919164d136626c858f10e2219440882551a160ef46fd865a90e31364432881489b3163c40187ff1976136406f80e1100232443fc47ef9976220a32dc65b1025163e2c787ef10ca219c561881090db075c54748659c6e219a3f7c58f0fde12ee07584bb0ff11fbe6fd87fe8ef712cc25f882c8b1f163c432877b0e591ec62c087ee8ef71ec412b8db10ef51d46001814d0ea121960998e3710c9219e1de80eb0975195e631865690cb31dc1de458f8ffe1fec3948801100615b41cd8c690fee1ff418884b1091238742c742278622089a431c489107d21860a58203030120260a588088fb72ea43ed8a8e90bb018404f85d1115d11ae2b68dec856f0adc23544d386f633ac1f18b3d013e15740c584d290b70ddc49f485984ee2362406cbb7050629a2404cbc113791fc619782c08fb31f642f047ef8e3a090a3eac3c102451bee0d787d48b6b0eec37d45a7847216d22bfc5411b8d13260128bba83c715fc0f144c58826169a260c4c509821324030840c8fcf14ec71146fb87661bea35cc3d70d711f7661082c88fb3187412347d3951e07745bc47b7855e2ac222ec1051c250d4619484f4848f0b3c3db421783ae2d5a10ac9150c89062612e857d020a091c3838b3d11de06240c58215042e3604123818308ba0d423dec8890eb232ec44347b997a6326a07bcceb06f60f8c2ae809f01ed14fe29d83c519d914be2ab8e0d177a14bc1c8853f08b2157a3dbc30d0f711ebe354863c8e9f1324706465b99762052187c30f0f5e35ba26bc2f109ad0c4e25f865b0625135e2bb81050fa20f641e28105067232446e980410a760e443a784d717c211ec6aa8c8d1bea10323d7cd0519b91eb602182c48b7b11942de85648f3707a45ab479983d22cea3c6c30300c113ce24484f2879b0f3468b476f9b3202243af4753991a37aa2ebc5590aaa124a08ac08b01c204522dec55901ab080c06a41158bae045225dc0e1155912de25b84bb0b791d4603587b48e9f15dc2aa82171755061e1da83b7030d088e0a587c3195e088a220c37d088238422b4c5630ad2159a3a6c4c9193d1d2e29a89128b7f0a3418685be8bdf0c542f7472b97c63292382c2030e55165614d80b106f50f8e12e8bd686f733ac12e837b0f7903de5f48b3c80371a44690401187c601841ca8e0d0afa13042628c73074e0eb400887d118e100462ab8ceb07c601841ca83d70fce244c6228011003603dc38244059b9e0f0c29c859487ff0ffc20284d28e8f14f449744f3863a13ca2c7c6690b1d) (ReplayFast.packedGroup 6 0x1abc0c140d1803a13e418f40af9676007406880af029b1db45d440af83f200740a68dd9015e2d5a0a6ca8f003a07c45c9820504b22eb2068cb3b16f20c7c59d80d10fa627f45bc804b003a077c5d180e5029a2e8427682ab03fa24c4094414d83b6122c5ac40e5831e2b6c147814d01c9077e00e841d08da30b2094c01d1b52018c52d80250e122c9a068c433025200746ec80d116ad060e6d48a5a825327f459d804b003a2de409481831742077c5d4844909b22e8c0c084ed055605340fe8a5b177217c226ccb79003a30b40ed848b84b22e4a224c01d05f7063c67f418388662cec0c18b79003a0c7c23b82fb19ed10ce1048b72842f1074549416582da071c0b2416782ce085a210c1c11bed105621481c9094d0ff623e81c1085209a20ffcc8d188607fa15cc85510be0c34434423b87ae08ea10bcb9d13f20aa45ca41ff996a148c5e941e7863a214a080c41310f503ce0798100837709cc13a878c829f11f40a741a7928225d40d388c6829f15dc084414d83061c22073ca0b149e0d0c52c404f884a1842011ce471431007600e8ba7009e008c6008b7901ce05c40b78ba313fa13a40a68a3514b606bc0fe85f10b8e344c54786351b920a7443f414d974e008c00e80e702e22e8c208804f18022de4274816f13fa2ea40a6826b03ca2a3c0528a5b016606bc0fe8ba10be20aac3258418829b008c00e80e702e22e8c5d3804f1802143c5bc84e9029e2a3c0a68001035e249452d40e7803a0d3400e8023009e2ea40738054829f2ea4073cc01008f07945bc4023809e0074011814f01ce10f4023896f1865011e0238b2681cf053c073802316f22ea40dd87b303ca079a0ddc023003a013c5bc8ba903ca18da0a7cb270046013c00e814f087a011c6198d1306f61f82023cba716f206a420a84db155e011a0a7c023164e2e9c5bc81a90002074c5d481e50891039e0118b79003a0d345d481e500a9011e43d89fc80472c9c027801d0046011c07381ff0c69039e5d3804f008e29fc15c4047841200740b98ba3174e013c10682b9175213740dd8d37014e03045478ba1060a0bb44164023803a0d3400e804f164e2e9c5d480470046039c5d184dd041e1e9c25f8793042e296c0da814e842f06ec1fe8d3701820c12073c157003901660da8a5a808f2ea400e8b27174e039c5d38785008e143469d81b50182296a023cba90ca2011c2858a8f00b22e8418382ed0efd039e26e81571745013e02780e716ae00741048b7903b22ea40bd8d13151d06761a68ba8829f08141a540e7803a013c073816d192a00040bd8449039d039e0278ba716ae2c9c0ce800104020732027cb57003a013c5bc80e71bc221b2073c04f09b22de2027c01d069a2d5c5d48ae703de1f6a011c34d12ed00861f983f5113205a200ec023174e2cec00e804f16f2053c10b8a5b08422e8c20884e903ba2a3c07387d7004110865d38b7914b6077454780e704ca077c5d4843704b230cc233869e81cf2de40e980e6842f085c59d42bb831e063210bcb7903ba079e54c8a8e829f013c4de8b7881a32cec0fc80af83ce21c2027c01d0412008a00ecb3b174e008c00e8ba30822013c5bc84e9029e296c0d781dd00022a3c0e9814b004202bc3fe402193fa0084068414f829e013c5bc85e9167502be0578514829f00740278b791676008c0c08421037e28a2027cba700461e6c52d814f02ee013a0a7c79b14b62cec00e8ba3174e053c10b8ba3174e139c4a9421793fa008420880d181a20a74489414f8f36296c5d38023009f013c593401d96762e9c011801d08ca115415d8b79029e137c2758ba9174214c452d81af000210cc0e7417b842e2de20a7c2bb16f2008c00e8465174e122c52d81af0002074c0a6c14b0ff9039e56d831e803b2cec5d382bb16f214c452d81af0002073c0ef8ba9086e00742f886fb03fa2e8426d8432803b0aec5bc8b3b174e14c452d81af004600040e9817b13fa077c5d48437009626cc0a6814b029e2a1c5f980f909fe2b9c556813517ee039c0678121003a036c44945318576122e5bc8b3b03ba11264928a8e8843289c5bc42bb974e008c0bc8b270f360ae652d804f836a3452014cb4f173e2942011c0291676013c0118ba305722de40ee8a3d151d0ae65bc8ba709d21a8c3c286a1082227f415c82bb0696077c5d4842114b6073c010848303ba034454782ab1c122e842178b5918de312215dcb79174e063c64a81af14b61f2444d42b993fa2e9c2088b7909d221f2011c0291676013c5bc8ba7004627f415c82bb0f0a1f5c4f542bb89d6137c5d0896b17510ae601189fd174e2de4245834b0bd2074a011c04f16f22e9c15d80231742077c5d4853105722e6c22482e314b5112624584218bf60d2a011c04b091613ac3ce81df03fa2ea42f885310b8e2a1c14e806300462f7c62b42bb974e2de4245834b039a0aec14e81df175210dc608842117360b745d0843390e627aa18fc1df17510aee0258ba7164e0094376862b0bd9013e5bc8ba709b60aec0278ba30a1e10cc20881dd08922a3c30085f716f2186c5ab8adb031e07f2027cb79174e118c245834b063e27f443c81d3006a0774547804f00e121e65bc85e9814627aa18fc4630916136c0ef8ba909fe2e840fe85f10bd21bb416e8879164d0aee15d8515063e28b45bc431f85762e8c5d3841109b6))))) (q (q (q (ReplayFast.packedGroup 6 0x41412e80f503121e1a0c1c05509a605ee359817b00aa067435981830a860e442de878b071231843c44183840e315c31f85cf071206146308789030620ea0cec3890d6608540ce86db18c21b5a0cecc570c76318c191819d10a10c8e2a1885d18ae190432a863b071231844258323013e0dd4255878b1876075457f4375984e11142b0432390960f2c26a883300ae270c5e48ba9059e34d42c3810b0c61085662b863b18c60e2402a86b3030a31840cec0891091061662b863f0b9e0e2441e82f301c2149407d878b00ba052c10087b51b7208aa0c1c4650296038466a818480ab31b402a86b30002060c10a8c570c7a310431d8001011638c41d0866f109d060e62b863d033a0e24630884c82f70e244268c61109d015608280550d6605ec58a853d0aee135c2cb87d109221e2c2a9878118ae18fc2e7863d17c618ec1c483cb03b61a6c3be8de90ed505ee02a86b30002315c31e817b03060676354885083070e442a18c570c7a310431d8c63190209442a985a90b4a12ac25f83a11062022c08780df06aa31e411583a90646301a0bdcc570c7a1acc00081830d6600040ce817b10a106763598001033a315c31e8be311b2105c13680e1066e18fc2e7863b18c60e241e5837504921b5412885530b52076c07d862d0b4a12f425c84bf009a15bc1f8437581c2315c31e8c41194e19bc31d405586ea1acc42380550aee04141ba86b300020f642078b3d1a6e35043228bcf0c7a310430a831d091a022c174839f1c61103e3598c570c76318c044884e80ab31b402a4375881e385c26b853d06ea1acc1e5838918ae18ec31e863f17c6173c208884b106e154c07088d901f6076c13b805d19c22082208cc570c7e173c31e8be3071214f44db883d01c2236407d827700ba33843068826881f383c02ac3890d6601544258c6110910156359800100aa0924207405587b6000c57380c500a910166878cb30ac10dd635987870d661e1462b863b18c60dd470b86b301121e2a1bac4050d660dd4424825d081f26dc42843758d660e24202800107c218f4335837504ba1e2a202c6b30f121acc000821107b609245c9800316f22b9c05581e1151d0dd62358784869b077c677431f8a4a037c115405789b6015a15cc1bb1b15079e0f382b885f3104420c42ed877a1cea077c0ef0b6d0b2e1ba847e856f0f6422e423b872a1012116c1e3081e15920ffc0df01c208ac2a183bc83fb01bc69641f184922b9a0efc5250a860bcc1de41db866e038446c862d053e03ea089c63b0c7a318c62081130b4901ae0358c3083b30e0463041d58a8232e20decaa716fe0d0c5c5419d98ae0bcc31e81838d5220ea0bdc3890f5e0f820b2c38f00de1be423382cb10c105364e98afc82931cfc39d87390b3e1cda09dc28b0df104a668e84ad0ac104064d889bf05c62372068c0fd01a103961c280e101f503461c28c9d01c2173202bc77b0fd5012625a864e808f08b468040258c2a19ac667401d8e7212fc3a24003800628140128003004208444fe80571742011c5d182ab00062a3c0248025003a063c0e38b27099217cc0944047800600940108211003a2a3c0de8b5702ae1e62012c025140a000a012c003004227f45478047167605cc5d180251752015c5d084e105560bb44108bdb1059015e4598002804b000c0238b3b02e62e8c0b68b2713fa00945478049003a03445ab805717420aac03185c50bce0522068c1bd0c69015e00180c114b600840cd8d14808f2a3c4358a8f0006008400e81e916ae06f453f8a250001000e01080030f061e1402389e100ab0c745d0404780062de40108b73008e2e8c3c284e30339011e001815716e5000e02a804717422de45d184ed004220fc001896d17422de45d184ed013e1cfc46f8ae680ab000c60b800316f2008459d81db17262a5c573404793c2000e5bc802113fa00740238ba300062e8427682ab107e208406782c50de20a444b6400396f22a3c48c8b73008e2e8c5bc89fd151e00740bd8cd90d5e18d452d81c1164e13142f685c90d4e3724001832517c23822023ca8f16f224645478021003a1f4c59d8171008e05ec025c6af019d011e09d8437003a11dc20e8b79134a268c0bd8def19b218d417c81e1172608dc11d85ad0b5e015c6ea82b70b2607fc11286b68043011c10780470096007402a802116ae03440b28b27014e081452d819b0695034600e804b008e015401080d116ad00860de8021117d034654788ef00aa0d3402540558412011e068804b00aa03440238b79009627f448c804909b6007427d84f917422e8c15581290b9217d40fe81d7031e18d45ab40d1829a2ea4068804709b62de44fe801d01ca04045d1414d81a2344c02540d1808e2de402589fd151e24645478b7901a22e8c26d801d09f62e84155814d16ae1abc52d8dc90b9217d40fe818f0c69053654781d716f1034600e84f901a102be1c487aa808f012c05789fd008e2e8c5bc801d1a262ea4271810183b22d5c6fb8421031e040459340af96f22a3c48c8b79151e012c00e8477087a078424584d0808f012c21d80af008e303c072c04b02e2292a023cba9008e2a3a068c047175102be00e826504b230b2025c01d167602bc02584fd0299012e59d8b79063e2cec4fe80af16f203445d184db0096007427d8ba10556077454780e503fa07542f88b570b8e) (ReplayFast.packedGroup 6 0x64c0d68b668497382c1258b2d03422c4a125c19903662d9a102c13d0e3907fe6508b3683f70d6c0c98ad083cb07940d281b315ad079655c81ad157d06260db8b8c830b285c50c81a5142501ae1578c388047391c50a802280c72b0457e81b5143d00960318025002610fc0c2818900d61e820c4c063004a004c21f8887030b0624102802512de004c0318693087e01ac0c2418980c610fc102896f1c660624444406b804a01ac6458205029611940fd88ba80c738cc0358025002608140318265049a0794013854319de1584231879106321c4a0fdcab50f290796012806b00c60814132824d004e352c4b78543187633bc2a887750e29018e102802512de018c009826c80c708144b78063087e0e240fd8d7680d738cc1c0806b087e1cb440a8025002632ec409406b804a004c102806b12de0792035c053071208144b78d4b00d50796029826e80d7318439a4025804a0b6418781e50a7a07fc035880883cb009416c8ac3077a239c096843f03ca1cb41e8824a861f009416c88e7025a10fc0f2830f1bf60ef43d183cf0e1e092e102802504ca09342c1818f01fa348468587030bba092c5f185fd11b2197420b85290a2e0152187c21b00490b660128e33043610fc0f288811112178c3ac423f8e5617720ffc54901ea0f144818dd307221274138843883cb009471980271bf6086c031838918ae18ec631876e80c7352c3b34025840a1c84012405597c6310471882d911b1013607e8cfb1a41009601288e702660d0462583db11ce04cc1a08c4b004a01343ae823f0ada1d5c24482050796052c12880890aa60e8433a85250bf21f0c109823502c205fc0be8455016e018a026c0fd009a0d044738025189608141e58cbd029617740ff8c41021e021c18789a8809b0d044738133004a312c11f8814804b009462b863b18c6013402a80890ec101563e3804d86820094625839e804b320402680270682150c62b86410caa18fc2e7863d0712312c4738d4b072208143b1831d0912009407d871500ba052c0be88bb182e10ec222806300aa13dc05f81e5152101361a08c4b00990f6e3ad88830bc6222a1e5c133030901361e58d4b18ae18ec6318389011201321cfc769049e0e7a11fc56d0e5a08fc40743cb9a961cd21d0c8fb05990e7e62c87688407080c6904341870208141a083bd1c6e1ef41328389049a09b46bb8c590ecd0d061c08341004e10fc3de41db88ea0ea40ed4381840a25ba1bac5590c490d561e28aa2869b32d46c843239b42199c0e9430f932a018a178c345063e1832137c8190f8e1cca136c8910ec9096e22a899e80c7259422f80628447197c2b34219938e26c41a18910842b160460c801f048208643d840db8456036c11241fb83f609443b341fb84a607ea101c5df0b9e03920fdcd4b1111077e24a8bd3191a37d20edc32f195234620ecc303060a0a5c619419d98de33a20c5cdbf09e5062665d8758830b1e8c3878cbb0f4103a6013879e80c7072c0e9818b093d015618e8c271b7e3372012c61501be0d5413b85b3004901366308762804f0ef46bf8027009a014c3984027809a0ef4625802700260e0402a83e10c76318c0298733059a093469e870a804f018c2c18c4b009a0ef402980270e69018e625804d077a014c02a873305e60e041f0863d17c603841a384170ada061202ac0530e690136074804d00c6083c4b7801300a61d9c02a876481d301340c483bd1afe014c3af819d00d60ef41c080530ece09642be821b07c203841798263090a1d9431e852501d23104335822b11e637b44c3419d80a61c420c4c3bd00aa009a026c04d18960ef4107801304ca0934702805303120d3438a418980a6379c1a68712830b149c0c44183849a31aa026c3bd1afe0132031cd7f077901360c2896118960ef402981df18ae18f45f188d904ee009c3b1876903061c546ab890303f62f2c22284870af21d22013cc570c7a2f8c46c863f0b9e03841c080fb004e0bcc20b863b066e0f2c2a981db0c5a013403185c30b8a18cc29483ef0c8609ba0c4c38107c218f45f188d90c7e173c07080fb004e09b431d8c63066e014c1e5855303b6168c3168435009a018c2e185cb04de12c434584b6830b0ef41c083e10c7a19ac5f18c411896014c07082f303be23cc0ec87630e2a37b403587270446052c480822a83071a546ab8d2f12061c9c24a862f191a0e5c65b417b8802101c2688238820b38f42f585be81eb04fc658408383f6253a02ac1d90779014e02a80530ffe383c041405380aa020c12d8e3b025a1b140298d790956024c1878806810701543598803010603d42a987ff0d6a1adc62b863f0b9e18f45f1863b07120f2c3dd87f911b2076c3bc82771ab21fd2041c0550d660f6c04140f58d66015440189b70ff901560bd81831c2e0154082857704ba06143228b3d031603d43a586b3031106163a5825d020a15dc3e883d905e206120c4c7d118ae18fc2e7838901c2183407d86d310461e1c02e84610d5506166a087b90b6a15742668c7c830701540bd8c570c7e173c1c486b30306385448a864501c2183407d88230f0e01740a58203198d060e02a817b18ae18ec63186b30306245442380890309060e02a817b18ae18ec63186b307b6135c0c285530112094441b85a90f0a03843bd8719153905ee0bd86b30306165470780550afa)) (q (ReplayFast.packedGroup 6 0x454087884b0262049468f8848824b32ec39f839b105a04bc2b68125191e1e144108673197e0cbc0378be3106e2164257421b908e045608a810f907e043c10d8757081e312c440421b907e0d543ce410f907e0094000808b04ae1d5c07e821b110a348c2ee8c41021e037c718886f1922220212bc35704ae20fa1abc83f06ae0e943ce4357843622143ab825506ae037c41f80250002022c3ab80fd043613c44424357826220fc012800101160d5c506866101c221ba1abc757026220fc01280010116104402680df01c221bc2a483570b823622208c95d0437086c41f440f8fde2212206c971081a064c0c88940881b25d40cc893c880f06b45354405880a06ac0c989ca880b27340cf89de837b06f42028b86837b064c0d68b6481cf039c0de81ab035a29845368343141d06f60de81b711e110160d08b4681cf250c07381af15562e641a18ba483cb07945708abb03522b52200c48303b50d5610487208017002c1aa434d80160d32102c00b0409077e00581de842b002c10a419d80160672116c00b04590fe6005875287e7002c29743f18016175a1f7c00b19190b2e00582ca87bf002c2ad43dd8016124a1edc00b0c050f2e0058d808133002c04c43a38016151a1d0c00b0c1d0e7e00587e6811b002c0464381801632d21adc00b18e10d2e0058c428683002c2c0432d80162f9a105c00b17a5076e005840c803f002c00f411586560824107811503b61e4c195820f03b6082c10484bf0f4d082e0ed832b041e045426a820b0412083c0128001049204cc3d28c0d01820cb2105c32b041e045426a813315c5076e1d1832b041e045426a82091c6e04cc0ed8c51181a0304063820b004a0004196c08b1439082e4ec89c919562bbc15484b3096a215a0edc32b041e0094252832b041e045426a8133004a00040ed82491a51076e105848d15f10456195820f041238dc09983291762076c012832b02660ca46068e37176208241de80010f52092408a878e865704cc1354319849212ea187c6af13cd0b660c989da855b2e1c5b881b7148d0a8e0128b19000109fe5fd811084eb123c012858e84e725ec661890484e31bbc138819514e60cb4531427196d62a841a18b5c84db00941368000847308e40cc875484732c9c0cf8a2a80b301645938a2b036e2cb202cc23900b22e9a11cc1b3047109b65738ac103322b4a11cc1b114dd07c64a4894b077d07564e98af0839b126c000417b82f61ad20ddc13d027226cc5118000823f073408f8000831b04f409c828e82f70094000813d02720a3c104869682631ff40c6872f02f6203c0988bff0f9a05ec407818d0e5e04c40128001102e03ac5198249152906363fe80fd004a00040bd880f1c6e0e8c4058a33100a0e1413c808b0c71062e1f98d9e82f7014c6a5872e825b002c09e8d5c80c3002c29e89031aae107407a87e7004d00660058597009e0f0c1ca8438801704b400580190df9002e0c68e370015006609680531a961a3a005c01903161b64012800102f60184005840707f20ca409981bb0472199456d84a71b4d062e0bd812d0da60094000813303e105ee096817a803304b400c817b8dfa009c369401983aa229c1e1801918be05ea00cc26d004a00642038577031509b602986df0d99075610d818d825a1b4a0c5c18d04ae33220bdc061064e06ec0498cdb0d921b0c34087c501c208fa096c18b004a0064096840707f2128c6db81d502f6312c0c5c18b04da1b3409686d1063a014c34082711ba633d4364417b825a05ec09680b5115d062e1368061031606ec049809f04e61b320c5c27f04da1b34096806106160c940c58093013e09ce057868083171b34030827504e60c2425582a303f21b4436186d903160f72151c3f9080e127c36886c30db212241c5805315ae29dc34081e1054509fe13686cd00a604d2136c12d072a229c2ab86b8825b018438385d106562174049812d0d7a245c56686dd0d021b6436483cf01fa1f142b6814780aa1772096c707025a09fc36e412d84e60184383885d065609d40a386890d9a0954009812d0dfe15b407e8c7a828f09b4383885d028e09fe012820f00260f7c012840707f236dc25381ce828f051c340426d8e0e217438b86c30dc21a0c374801302861b9a129ce15000107ee0d98b1c83ab06340e741d183f621d20e7c967039e00020a0c26d192a2d2c0d08b8c825b154c380412983861462088c1d10282000204bccef1c1a0754260400180021acc094830f04fe044409686ad05b2094c156809684a709c459187e682230444094830f05b21fa41298000861f000413f80271bf6025c6258318825b09fc0008c4b0259098e29e8404825b04b4088812d0002009c09487e904a7098c09480010e3e32ec2a982531a46025c2f280130cf6182c3f1412d825209fc6e9812d06821fa404b8129061e04a400082510696239424784a504ae2ba21a0c27f1ba6025c18cc053068104b613f8dd300020c6409680970683352c640872686330004096827f1ba6025c09482ac861f32ec38f4129800238dc09442d98002312c13f412985b204440948d690f9504a608887cb053a04a413fc27f0fca014c6a5872284c70d2c12b8262855b1c7c65d87e884ff0ab4088830f0e4609fc0008cbb0fe60964131834a861f000412b83a506950ab61568bfe85b30ef4000426d992a) (q (ReplayFast.packedGroup 6 0xdb4163842302720cf419c83a703da24e42a6845304ad07b61b1836f0ac61ffa0aec03906da0d8c0f682c7058610e40e380c902b907b61b683630d3a031c160415d916a24b41718926807300e401d836d06c607b4163815d084611a419c833d0a9a0ce410c864483db0db41b1869d03bb02ec16041a583ae23da0cac9bf134606b44c54127918222f40ee88ac80c301844638193118101860cf819512e9013e02781a6802700940458012804f16c40ca81ab1699004e0128027002601840b541258b62064c51b40e99476129c5294061841e00940098061004e03a4130816a81d3009407482fb0026009c5208a7103da2972074c0250852004c013823880270094045801301d20f0c01283d3004e23740a740e988fa00941aa834d08521094115801308fa00941a68425084e23d46dd8474809f23040d288b8802711f400980e908fa013c009c0250c0a004c1a640e9824a109421480270546082464383c501d10496013802506aa083c21482a281ff001423a4061804a009c0458a1e804f009c05b80b904d5009e012826d126e00ec384846104120cac0138013082a11dc010826b017e144c0b88061032607fc5c7406196662a140fa8b68804f0094136870919ae10a41aa844b05f6009400b838100c20824195803b012201d403c8461126e058c1358c55017e1214182802701fe1c941b4885a804f0e0462a83bd004a123c01381131022049c10f832c80c30094104832b0076024403c8461126e005c1cf80611aae14f4131826b0042123c1de8485024a11a405f83051022079c5e284e106862ed2136c6af004a0a3c05e826c85b30e94182406580ca069416c89dc89c32a940c98a9e845708ac08e44df93a6263226ec92711fa0d0c49a44d9959e2b740cc8abc89af2af457881b315b912ae1b8836d067e12aa269c4d3034206cc58644d396c2066459444c994ce067c5b044c5885200fc0ad44c1933223540d8894c897b0f0c35f44bb88fa10a41a644a78326291a073c0e70c890c660d08a6e847308e4520426f897a0a3a0c4c475000a37f20a1cb790312293208ec26f0286200c18c8729023a0ccc68384f50fee1fe46cd86910ffd047613783190e52050c40187fb0ffe1d3c71d87f7049a047218cc26f0286200c02986bb0ff5050e13781430ff60c643948c690ffd0c661378319100215b40a187fb06660f3c12a81470ff20f043df87fe828f03f40a38d20863309bc0a187fb06661bdc3b8808b0e5213d412a84a70ff1050e137817b00a61ca40a1880106321fe43e787fe863309bc0298d7d0e5109be25d820f002600944b7826f063112f60a08cd702d50c6618c881284df00940298c570f5e09ba25dc20f06550f6e2cc83db0b2d0bae5738afd03662b02158cca50c2e0baa08ec0950562047225ccbf90c7638621a5cd0f195a0dd4265834a81e72bac07983ca892b080424a4401827a100207ac0f502f504fe09f851f03b50fe61fb83f8887703d421d41cb82d6072a25bc7d902390f6e2b983da83a736740e944ad87561762218c3c108621bd44dc8c071b3a0002032c06513b9065e4b88197032606844c1419792ea065c4cc44ab80b6007a253c0e1009912961d48c1489470d6c0f144a1864e0c1a0c2c4a1030a06ac32d44a1830a2b540d88ab8860f0c1c18283671a89127e0298840877f225444b83be886f287c57e81af15b1100621b840086b32b7450d81b115790ac65fc863b0bc218744c083590561057e01a85ab02bd041616785d3090e041204dc3a10136007a24ec12b1679126e46e81ab1315126602988348647014c421427f9aaa0d32105c371021104562aa85590702082c2ce411384fe0454012802700a6044c12483230ec237ec3af432384fe04543e3827f022a00940898249004e223c6fd888c822709fc08a8d4b04fe045462b80530ec6154c191825102250c8e13f808b004909fe425827f0e7e1f1c092427f80a604920c7c18f04fd00061918000892b1d44000400b80160002102c2050001098e0c7826280d7063c0354215842a0002012c025000105960b28000842f063c10b414f831e053a0bac18f02e900360c7800c8927063c617448f831e281a245c18f12fd12160c78c3e88ff202400040d581aa00021f8c3f1000111d60c78c0884d3063c134445b88b60002236c7050001118e0c78c2488c3063c3324085831e0212003c18f000d005e0c7801682c7063c0b142a1831e0a82225c18f0895117e0c78d088213063c084445d8d1a00021eec3dd000111560c78c968893063c6fb443f831e2a4a21ec18f11d90abe0c782ae8877063c465434f869e000221cc18f1c4104ae0c7812a886b063c69b4433831e353a04ec18f013910860c789c08813063c204408d811a000220cc18f128d07de0c781f6882f063c2ff4411831e2272207c18f15b50e960c78c3486af063c5fe420b841600020e4c1c90001071e0e3800082bf063c0af41bf837e00020e2c1c50001070e0e180008383070400041b9837200020a5c14b0001056e0c7815a8423063c1084207840e00021aac18f09490d360c784a68123063c04841d383a6000213ec4990001072e0e580008453063c250420184020002047c08f0001077e1e0838d192214ec6e98533045231d42cb80410aea2f840ef827c84af0d3400042299646151447a421b90ca08a400041258436) (ReplayFast.packedGroup 6 0x6b452d41018002213207cc2a9177d03be09c813d023d03b627785a8804f009c09240e7806a1eb2054c51515621442034cb2b036229a2033c0530f05013e154864d0b9228fa00dc077012100460cf8ad28013013c0d381ab036224f2000c06700020cac0044001872a0044034841b00ce24bc1eb83c109ea150c091801b065215f43db8431039e3434000848301dd0026707800880370e545f580bf07c90026004801b072a0ca41f283ab1a1a133449784cb06b60e9c5d8801100d2106c0338557083e37c425680a903a602dc0528ab717ba15a2054c06900360e5419480110836275c49b8922803715f41ca801100d2106c033892f0a4a34341ff818b0a9e006c39f873905da16340a482cf062203841c28d31065e2acc043822103a5006e71d824d0152004400d8836815338ec1268d210bc21a4430e882880d30e5449780090022155c2b883c30476343c296897905f60dd412b4067872a0044033841b18a2032448b406790c624bc0088557072a019c27a8bb107ca02c405e83a907560eb468680690f820ffc0c58567080204443ef824480d3019c5d880bd0aae13d41ca88e11245019e0088557072a0304064832f06522fac1d58d0d07fe062c2b38375080211bc08840618c3a0bda01cc48308ee047a004c011072a04e409e817b00121d1c20d8111023e02f46b5400982f604f409c8011072a1d1c004841b023d00261ca801102f61d1c01c86c10dae1b3c09e813900120fec2ab841b050a0b9c08886c709120c6c13c80c1176500e62018557041215a2008c0110239008609980208067018405c8061017a018401d8339067e00e4076821d006500e60338061038a00e410688a109bd019e030802d07660db41d3836300ce0f9c6de81e71251019e0608061807200b419c8c050201016e0bc82108073071c01c84c5084205b410e899312c500e64be88ab122100ce0e2803b02720edc1da833f06da0dc41228033180201dc1fa801f087a029c02d4033876e0ed453d8244805b2bb40338061007200cc016821d04420edc1da81ed037e0912033c0390066052c03380250f11019e1da83b7007200b410e803304420e9c0ae859c80c300e4016821d076e0ed412280390066052c016821d038226444af836d06c6055c0aa82c6806700e4016821d04420db41b1806101520b1c4be8067006606dc5a0403380c200cc4cc8069043230044b840a9884610ea034c039005a08744af899080cf00e401680610066087446388c5043225c4600822f11790186019802d00c2131405488c711aa06b4460406186de0d8c01c802d00ce0db416082c7006601844b8803f067e054c034816f025a049c05481ff067502a605489ab12e902a60d581b71305019e019806112e20db41b18417058606940ca4033805a00fc09c836d06c600cc0e4819700ee019c05480bb09560b1c0b88410806700b41b68363098a00cc0bc897d058d00ce01684c5027200cc4ba80e7142205c44ad40e786da0d8c0ee82c6806700b41b6836301ce00cc16340e7805a131409c836d06c6105c508846702e20b0c6e180a912e2064c4c2895703ea23a2016c039076e0ed4016821f0372075c073836306da061c16182c701f2057c4608061036e25c40d2898282bf075c073802d030e0d8c1b682c3058e10b428580c9116a06dc0af892c843306840cf88d483af061c45140e7807200b410f83b7076a039c0dcc9370489039e07c80e7037207040eb4187807200b410f83b7076a061c0ae802d01f2061c4be842d06da0dbc1b18175082e05bc160895709162614221833b03d625c20c3c0f9005a10b40c3843d12ea260c0cb81b7126e23020c3c0f9030e25c40dc893703af25ec4c182e31181061e01c802d043e061a07cc039005a087c1db83b5048a03e4554802d085a0db41b78363126e26840eb88d5067607045108175058205bc0ffc48b0885075e4668039035a052c0eb82dd119d075e0d68025057e234c27483310f0903e655483b7076a0ecc1d380e7126e22c407c83be834b14146e140e7876a0edc01c82d7005b075c016890f01ce03e445440e783ae00b4073893712e2262409c8a090349075e07381c986da0d8c45280b9058d00b60738937053a075c139890512f609ec01686070b9607240cb870900ce01bc054889f09ca23a20e4c02512ea0ed419c83a7039216740ff898283af039c0eb8067017e2482033c139067e0db41b182c30582105c03341d781ce24dc4b881390326075c19f836d06c6019c16180bf09b9075e0738139076a0e9c0e481bf0b3a0864504897103ae23e2033c06701190866012833906da0d8c16180bf125a07fe2c5883a82bf22fc0e3819f12e105760e0824481cf00e40af8013067208640ae81ff01ce052c3c041ff874e0ed42cc415f876a0ce41d3859d02be009410c81ff03da20ec0aecaa902b907fe48588d483db07b417189af0b16265a0f6c8c70b16236a0afc3b5074e167419c821902be0ef4073415f921226740db815d91620d0c46640e78672022c41d8249118d00e619c836f06c600e40ae8a4903da00d40ff8433013a057c07341ff83da1a7419e833906de0d8c0ff842d14a9086648789bb11b507fe012836303da1a741b7855f0ffd07b60ff802503d907fe1b1836d058e108c524815d00720cf419c845500c2119c23489710a9a370c07341ed86c6)))) (q (q (ReplayFast.packedGroup 6 0x25630e8677011101b60098025045e0254024830b00da12d442383330662089c03283871b9a091a036c025045e025407e8049061601b4113832f046d01b607e82f5023101260098025045e01b442788d70092127c03087408093004c012806d11ae012411783c3015e1d0409787711c06211c26a868700c902be009802500da235c427822f00c303f404a86790dca0ebc1ce85e106be0182036c01300920094117857100da0f0c67183eb02460da4097806501ea1d04146884701fa0c5463340498026213403680af0e8204bc25488391ad60122057c013109a01b4012822f012a093c2dc823b096e211c41c8ac900c901b60098025045e089c24f86a50e8101260098025045e0194024884701ea1fb44274025802602bc194806d004a09143a080fd07a22e8465e85dd17c60154464856b0b0e149463a884c815f004c012822700da091467a874080db004c122874100da0194057884701a2089c085c24f02150346009806d00ca0c9427a883880db004c41c801307160094122874106a2176c113402580260094032806d01a2341c18d884681a3004c1228741109e0954036802500ca0c2c00984f51072038411f8d2080db00940328227070e004c1228c470e81009600982450e8202bc4238025063a089a012c01307260c2c122874109ea20e40368c5b07521f0463f809300ba03441c2802480db004c18584f510720e4c1228741015e211c14880fd00da334c161844504ee03841c288d90c72188c31482e117f219543e28d2103c208ca122c0130736127a057c0af044e004c683884f18be32ec42640af848a1d3404980ae848b004c3e3884e846f1884032422f802620ba113c0131081087e10f84811b2d087e56c8af50182287a098cd1900c9046e1d183da821703f425c811a81eb2b34009800101520194322874101fa03d40708279061a0e0c31c89f7020903d60098d07000220ba059c013043d02a6707837b01ee165412e8d930536127409880a5016609f423680a903a5006607a8018811714f40b84065802601941178825048a1cdc097839b0116042c40e83390782324c4108227056e209a085c01300ca091439b839b01160b3c097822f104a0cdc11b88270ada208c6fc882109120c4417786570c2619a4174810b15bd08de009823700c90916009822f104a091441082570476207212bcacd00c90916009822f104a01943428827046f0004411414781c20f4469085d5046e051a11dc0e1070a0f4465e824f0bba17540a38be30b0e0d2211bc5dd0b0e328a117c01300ca08bc40e8bff09ea04bc19983290e6e20842dc808a845f004c032857718ea1494464862317f2208c000865310ee348439b42298a7a0062032c01300ca1cdc6a58013103d022e009881a80cf004c114808b00ce1c3407e87830d321ddc1278c6b17f21e0431d83e1070e1e1c3be83f31c321e12114c013045e1e2c04580670e1a03f43c18699057a32ec1d88c6b0f121e043e7831d0f09022e0098229078608dc38680fd04761e1462f833318e61df427a837f0f02038413c863901161bda11dc01304520f0c34c84db0f0e245c0ef812306521e043be859f0efd08de00982290ca61e1a114c0130f1208dc1148bb1045f004c3c34229802608bc3c08789045215b42d083cf025e1c3415e8146845f004c3c48237078208ba11bc01304520cbc19483330efa1dfc1ae8784845f004c3df87868453004c3c580010f0d083e282820e8447004c1914065802608a2017c02f161e0aac032816684231a74111420f973627f41538ba083f7004c108416f817a0baa011c0c9004505760b78dc702b9071624d89a2837f043445a41958402033a098c3e304ba065459e402581fa1f142ee8c4117c638c416f810d068d0086009853f106a240c29e848701c20ac43c1808b092a11fa009c0250262008412c80130286083c13089ad022500861338025045e04c40e28265047a300400980c3037e0082098c22f126e00940098131002607ea118c8b1036223fa117c22f004a004c17580bd00b108be01281b98b2206a611781b903522c9a0dcc1b9136908be5bc81b91719082620881428223044452641bf845e08c40df41c58026009402f823704ce050c10480c9038906a60d48ba6847304dc4f941fb828200920dcc1ad03f5017e0dc805e845f2ebc0db8a5c84572d8c0cf8a688453014c40f4221826a008a10fc0531055087602987fa8433298c0cf8b5c83ff07b40ff82a713d2064c4fa41ff9702064c5ae41ed970a064c5b141dd886a34620ebc36b180e275c0c382fe839f0f9405f83e883930cf4206813d08fa076a035c3c51a820d94015806b06a506665958ba103322d8a0e3c4c1036606dc45c41c586ae248a0dfca31036e2cfa0dcc1b916ce06dc52041b9833e0c620d7c3a119bd0536064814c83232b4c560819115b1069e029810e833b13ac56c41978a2a14442368400832b120c0ce405b80b6071a0c3c3691a3505c625e817108fa047464485390c0905c648b8c51019209ba004c009029d05be212815c82bf0e5412d415d88fa08a20abc1e303b5050e0888142805300a426481b7034228e20aac1ab13a104de0d681b7139903a607481370b75054e45a891b035624820a4c1ab123904ce01a809c826302f40a6412d863a1cf2093c11d026104460888125835e06ac5d3411194de) (q (ReplayFast.packedGroup 6 0x32443a413180d603440fb812a820701ac0b680d103f607dc284812a81ff01ac0018355138a3222068c0d100d603fc1068357020600f400d824a820701ac07f820d06ae034402c40ff81a22e9c246804a80c7032403140d1826203fc068804119220092068c0d1026207cc0e08be08047008c475409b8206308404d413181a20d5207fc427050205a4068c13100d61424283803701a203fc4eb8dae81a314242838159174626945d089fd055601940c3838f041a0344164413180d624fc09881690a12141c378416986aa07cc0e04131850e0ce449f803d084e01ac1b9829505260ad4159813106aa10240f9838108c504c60ac820d02d101ae0d38207026200f449f8427050e0e3c00b8091025201d403c806b041e08fc1b98293056a079c6a081ee80d70d54225838100d508fe0d38207026224fc143838f041e1be437884110b21083e0d3820702620cc449f41318262083c0014227863a0c4409f420f8262081c1aa8131040e112c1078917040e04c40f9812b02462fb2107c131040e069c05f835518a20092098c207034e04c40328331037204ac6ac8410840f069c0eec1b9126e05020d3c1a70285022e20781dc8033022c00c41f38786000a0f7c99b0699079e1d58479070209fa0d3c16b034e370c58c41a7834e072c19880650372301c09841cb819e103c28941c18246000a0d3c41d08fa112406785050c09060e33189d482b305640328ba313fa0aac5d04159853a04ac26d8207041a0d5c5d18b2713fa056459d40ff81fe07ca0b3c29d180e219a0acc41302b1057653a81ef159504c6107886682570b140b38064824f2ec46b58472802702e405680c701860804009806306b210d40f38025060607642ab83670696057208bc2a900c900260e58797001103de0e989a7039503c618d813080ab02a412e8d9300960cc459e859507be04ac22d404b80aa03dc0d3804b044e044c2b88c53187a03c412140f782260004113405580aa012c07b811281e3044c000810f01fa060a02ac12700aa090c0e0823f044e03f41e881170476044c000854301e2043c09a8ba718ae247c572858504b108fe089824d1a422fe431d80250002095c1c4810e8383089c0898055048608ec093857d01fa045c11f80010a860e44087813518ae316431d824d099e03c412d85870b1624ac0e0425b824e08fc089893315f616240e0c3cd0382088403340f18722150c2ab857b083a159202ac0fd07a208ec0898385004a000412b810f0c7a03c4179858700a9096631d863d0c62310416d425787c2043a110c557099613341ad822c800b001419380670d620092009c01304410876009821c80d7004c035412d802604b202dc01300b50406009810084a7004c36b424780262142122c0130931090e0098836847f004c367423d80261d1211dc013109108de00988308467004c3a1422f8026238a02bc01300ad0076009801c844f004c423421580261632015c013005508460098782840b004c33f41e380261b2a09ac0130269076e00987f68383004c4164181802620ca0bdc0130e7104fe009882a8243004c41e4119802620d2075c01310850296009883a810b004c3fd407f80261b6a03ec0130e79012e009873e808b004c394403f8026097a017c013100500560098844800b004c0028327002a13e4017830702422432002c00502f601fc01f804b002a13e419383a906020a646e883c3075a0e9c72084f5190a0c1c20e8e011b1e0d3435781c100fa011410a4005802a0014232807f007e0f0c1d683ab064e13d420e854b08ba12ec1214005807e005427c832707523744720841d08e200fc1d48d931b1e005427c832706020ddc6e8841d08fa0d6c002407f802a141c19384f9060e00bc05281bb007e0ea418083771ba20eb41d584f5083a03ac121847d000a04fc64c4005800a078c102404b802a13e4193802f01560c1a01fc327002a13e401783070156005427c832707ca0d9c18083bb0772130c1b18307083a141c12181c1182e05f40334015864e005427e8307016200be1f683eb06ce24ea00ac013002a341c1cd825e802b0c9c28984c708ee00544aa84f5190a00fc02583e506ce364c1ee81db054210a4017404b87860eb41d5803f064e144c26387d11b1e0f7425d8084807f0054193851308ee0fdc19e803f1b1e1abc0e0807f019d00fe19383e506ce1efc1f5833d08160fdc00a895509ea321428984c707a619141a0804b0776041c1818099014a04640e5823d17ea00fc138849500cd046619e83f708ee070403fcd1301e9012e03f804b048503d60c08066806b10141548026802b03d401a400588fa0aec2248005002a169a01ac327006a10a413e8085060e02b4289408589fa164201ac327023204e44be80350a2611dc26381db010a0c9c28984c70421021609c81cd010a15cc1e183a30b31084609c81db064e13d4012839507f208420e0c1c1044e0d3208cc32709ea1c6c52181190156030c25081a30376072c23b81db067a089c1a6802507e20e542b3422787a607341e1814e83c315b447d8ce482330c9c024c04900c903d619380a3016e0fb425283ea81b303646a640118022287a068c379088102be129811c80db004c0298844805f00bc162806480932bdc57a82a515dd00960098025045e01240368741093e0cbc19980650152211c42788d71a02) (ReplayFast.packedGroup 6 0xc9403280c9180e00e2057c1fb00d223ac0bb822b000502ae00180ab00e2067c4f240ab973a29940cf8b5e80d301a4032805b0636012a051c01b0d7d01a600d812300b6012c11381fb00c71c64012401b87520f0c00d830b00c6016c025822700a21f0414880ad03f638bc012406381460f1403489d7003602e406b806300ca02ac15280af019e04945b640ab855a04942038a5280c7006c03483c513ae028c05c806307520f0c06b843701560c2c3e082270a2a012a06bc0a3003601a41e289d70172018c49b80b703a1018e1858003058a019406b893700c606f205cc0a3078a01a44eb801b082e02e403281dd01af000c06782a7047204dc0aa40cf815e04940db8b7e817301a420b83c513ae006c18580b9095e009205cc0690412028e034842900360f0c1d480b9019e028c0b540d187fa05aa067c30b00b610fc02580f1044d02e6034842900360f0c1d4803b08c2023c185804b05f60c1411340698372006c18583c3075201a402d804b044e014468c87c1087e124c0568b23058901a600d83c307520c2c02d804b044e014468c87c112d2029c0c740518636019200dc0510172032400d80510172031c00181b700d22bf205cc01b00d2021c0a1406980a2006c0438593017201a4067897d085205ac0ba8dc319de0092067c0c7163102e6028801b010e0f144eb8b23163236bc28488be80d3006c0018051010e01a458c80c91b8101a600d8003033e06ac2c98051010e160c05c80690a0a0694225816b16d611bc0bc829d098a14ac55040b984322e042848dc280d3006c00181ab00a2021c034816b13ea2e246e182a906620192034c4290036000c02880870a1222fc008c0c90021014600d808700a22e840d5806904562e142148c011bb210fc59240518036021c37586e300a205dc02d81fa80a3006c00181b71785006e02883c50036019414180b9017e02ec1e284851536276205ccbb7174202e4067819903da22944be80f91401033e35780b997422f0c4b981b3126e2caa052c0bd03a9006e028801b078a0a2200dc051003606e449b81410b261c245e5802480370f1402d80c10172006c14382c5114a107445f8198803702e406080bd00360b1445284d6803702e400180c113ae00f400d84d280a301440528110815f291453081ad149d02960b58b190147370c047c00d004901c652f89cf14ca0b1408b40618a0a00e2028c1f9043d00fe04780a5014600fc11d823709aa0c4412384b100e20cbc5798061025e08ca01fc0711c8201c419080a5004a0e540518253128a02bc61b8bd907520ecc1dc83bb05a20b2c2688cc508a6308c0288bc70ce20ae400f803f01ba0902057c0a3014a01c419080af178e255405584a8815f01c4012846900cd01c60578237073608cc0678d210bca19ec052823b014601c2067c0af046e0e6c11980a304aa091a057c065014a08ec0518247012b025432c40a5800a08dc0678065061a0ccc02d84f5015e2e84052810d0209033e2158024815f13d4117880c81470404047c2230466352c07540718112091a006c0af00e2003429e805b0372117c0a14071801a14f40e6807100b606e40c4816a80e30734038805b0b2100362cb81cd00b606e4038816b0312165c248849702720fbc665800c80e3335c58a8708801b2c5424b8491039a09a423a8071158e003407a4071883a11341ad83ef02ad00e637989d8801f074c05b80bb001e012c57a819d15f9003e007806f00cd003e08f81d300ee03bc00783cb00cd003e077811f03a601dc0d4808f016e028c07f81af019e00e406880bb0056003c19f8071032e036c29a851b0a3a14dc5f78399078e035c06c837d05fa0b5207fc1d301761442068c0cf03a602ec08f80ef0a22113422c803908020fbc25140cf83a602ec28a406b86da00b4483406385560a944ff81a113c5017e46781b103e1016e106806680b32dec1548b82809f033c224816a80070344035804f0006229402c400380d6013c0018a7f00b6140402f80bd10e9017e20e82fa80b701ac02780d100b1000e035804f01a2000c02cc0c10255000e027806b0006016c0b7400380b201ac02780c1017a000c3578173014e034402f8063151607d459c4063974e02f406082dd15b9017e035805f009d0166027806b00b2017e05e8ae280b3013c03580a7017a0572001c1270005013e027810300be29f402c8b0b00c607a4582406381a2018c0958a7900d5018e027805900c604c4035405f82b2016602f805901fd0566031804f033603445a6806b05be23ac098c0c91c8d040e02f806b1bb2018c02780b11c8d018e0358063140602c450c406380d6040c068805f00d604ac53c8a2f042e07d452b405f81a2013c5d3805f00c60b743714063809e018c03541038192286202fca4f036a2c7a02cc04f00b2016e068805f00d5013e068806b009e016c02fc5090a0e04aa02dc06b0206013c02f805b01a201ac0958429016a2a0445f848b150607ac546405f809e10a408180d100d6017c098812b0192122c56281f503d22d52098c04f00b601aa02fc04f085222fc035404f809e000c068805f025604c419780648263017c068812b00d603240c1404f81a2017c095806b0a062e9c08189fd02ce2e6c5d18a5b16762ea402782f880bf017c081806b084605e45448b3b175207d45028a8e820701ac60081030262))) (q (ReplayFast.packedGroup 6 0xbc033818100fe08a42a18c2b065200fc47a80df0082038c2ea804d01f60264124808700ba065200bc001071a0f0426d8205047a077c044803f0ce601142b686150cd6150c0338ded11ea052c13b820109b6085410d831b189d004e3ea80068023177c33a8cbd011208f2007c251049e08f2005c52504ee25440334009800e1dcc003839b025e01940548057004a31441ca803f00121114033800b051a0c5404a802f0912193c323812104ee0f04336400b800e00fc1ca80570302076c00580890a4a19cc2b2866b0ab211ac100814b12c9002601f8057001206042a98251063612240764009808e0022005c03f030212242a981e0801300fc18a8446800f0094004805304220024005806d011219dc32a86750bf219cc3358be304a212cc2a9800700a20044041805100ca01b410e800f048a329418f8344801f154c2a18225042608d40b0820102fe05f4222800f090e03b2008c06d00a60044001814b0439004601f846b02960212003c61500da014c38c813f00de11a426d831119f20b3c145867d19fa080413b861f05ca021c2438275000e074a005c00900a6084400480a908d20e5c68840098016042c108800b01fa093c5bb813f001200942ab871900ca0214010803f028e30ec08c400b80fa386431e8be3025a08140048135008a004401f86a900ce00940a5820109b6155c24a81fd00ca002c178817b05da0e442a1857f0442036c11680f70132023414c8e068023019c2b880031c32011431e86150c761864100814b00220194037801302f60b3c4ac834f0126032c0e18c9b05da0bcc2928c290049004e03180648023000c0a58e190c7a2f8c012853f05e20bb2005c4b50a410026004807d136e08f2004c5e302160052003c007085e301c4eb813900060024324845700150026001814b00cd001e4eb8c07071e010c2178dab02720094001853b022a1592001c0070036028c00480030376004400980190239004e0518007000603440dc40118006001c0b580171b86028a001c0a3002624fc0328011016e02fc00386af03fe000a00cc49108a2046a00bc0070b22028a009c0a30012004c2298457089e1062009c0070146002420e8019002e004c0158cd70141006601681c88027001c0118012802f028c004841d000e06341c040138036118a004c0a30022002405f80b7002624fc143803d084e1bc401b83730526005c1c7801b03ce118a009c011001202dc0018007017e004c0c982c500ca028c00c801f004e0a9c3578b5e804f1abc5ad401f816e000c0c9830e803302dc0018193017e0b140328019054a0aac35789e2803302dc05f86af13c9004e16280650026006402c89ee80330a9415589ec80270b1400980648013001c00c801b0012028a00cc0a30852006401980190146001c0b5801f0662370a00fc0a3000e013a00cc00700ca00a400f8003004e0ccc0e58c07003203a2013c01f0146001c6e1802701d1007e01483d30146001c008801b018a0f941b1801e8053028c008813507b200a2013c00300ca301c6e18034803302ac152802680272e0c4f882a716f90046003801103a200440098007126e0792008c013002202ec0188129003210a4384806f000e105c18b80488033001c14740118026005c0088018804700ec0dc40198032004c00380910076064200cc007051e004c00c844b000e034c03a807300f2006c3848cd7085200ac6f1848b070211ec1b281cf00d5006600380d30026006449f806100c9006600d8013000e1abc2bb8191005a008a009c007086e004c003801b0032390c0a9814e806701bc0ba4029800e006c0e2801f829e05aa00cc007005604cc0018149116d004e0038184802301dc23a400780b6001c0098069002202940144011800e004c0a64007803e004404e8439000e00e40734007803e004400d8409089610a41c082af12fa10e401980230026001c034806501560cd40b880248023007c008815103f5004600880190049004600f842902b605e400d80330812112c1c0802312fa004c00380690022019419a82850155004600f84290c0a00cc00d802b08f6041c00f842902b605b43028033003611ec204844b0702008c4be80030026026c02f807b002204d4066405f8812007c4be842902b605e46108039058a075c3ee4039803e006c0198409089610a41c0802312fa000c0098010804700ec66b802b08c5007e00980691b5e03040cc40138026006c2bb86af0b35004e0518dc3003615dc0518013000610d423a808108fa012c00f800700d2008c0648039021235046dd81bf046100e61eb80570791008e23a80810aee10d400d81f100be06c4468814e802710d423a808106ca11f46ec81fb027a031c061817700de0f9c00983d9041603ca00fc069003629fc24181450aee0424019801f0dc6071c0638002803f001c0c588be800f006c1ea80070aee007c01180c7000600e424181090066071c4e285988073008c05a80070aee10d41ea801b06120db40a7859a8047001c00f857703f601a400d8023016202b46ec808b00061b8c603817900e206dc5784023886a0f540ec8303060a132c1b68108803f10d405380c105b1001e01180c102c6029c1ea801b000e005c01c80330076007c2d3846305a615d42b8829709a100e601180c1017a01a426c402383f601a401c8179004500e66d780af018e) (q (ReplayFast.packedGroup 4 0x1c2d081130012000400280030166027c00385a10226068c128856d059a047433980670cd6359406a80248007001c2d08113001a000c01f400d800e168408982510ada0b3408e867300ce19ac6b2802502be0352005cc690049000e00186f6800b001c2d08113000a0026047803e800b094425f85530b5219dc30e80051a020192002c001000e16840898005023a15b412884bf0aa616a403386730cd635940b2400580a6094425f85530b52019c3398be3004a31a408c80e111b209dc25f8e3d1ab20192000c007004a00240008395022600145668c73078600fc005823d003a05ec176800f0ada0c4c19b83850c12019c09d80648017093c65d8147024100260128007001200fc003800b021e078c03e8cbb002a047404b8210801700fc0038c570c762fe40258cbd07120814630823d023a025c0334009801a012a003c025000e0004009800900160bb411e8337070a0f3c2a980890ce619d45f185cf06c2236414580670022019414f80e4802319cc5f188d904ee0e5423487f08017002400380010026005c032800f1a4200442f286270cf6022409082031192002c46c40178012001c000800f0026348400885e50c4e19ec044812101c23292009c009000e004c0328025002e0004007838b1a4200442f085e50b9e187433d85ef0112) (ReplayFast.packedGroup 0 0xc00380010016012a001c0030002001c02a806c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21723 : (runProg 6 (evenMask 217) (s21723,get4 s21723 0) p21723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h28 h38 h64 h72 h76 h78 h87 h93 h94 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u91 := (R u27 Z1360 27)
  have u92 := (R u28 Z1413 28)
  have u26 := (R u28 (R u27 (R u12 Z1416 12) 27) 28)
  have u32 := (R u28 (R u27 (R u12 Z1419 12) 27) 28)
  have u20 := (R u28 (R u27 (R u12 Z1421 12) 27) 28)
  have u60 := (R u28 (R u27 (R u12 Z1423 12) 27) 28)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s21723 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5615 u26 26) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u72 Z1239 72),(R (R Z6873 u64 64) u128 128),(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u113 Z2513 113),Z3613⟩,⟨⟨(R u65 Z237 65),(R Z5863 u60 60),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1778 u102 102),(R Z7086 u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u113 Z2719 113),(R Z4216 u32 32)⟩,⟨⟨(R u109 Z657 109),Z6176,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2043,Z7398,Z2043,Z2043⟩,Z2873,Z4708⟩,⟨⟨Z1038,Z6476,Z1038,Z1038⟩,⟨(R u43 Z2243 43),(R (R Z7672 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z5376 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5757 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1353,Z6933,Z1353,Z1353⟩,(R u113 Z2551 113),Z3688⟩,⟨⟨(R Z352 u87 87),Z5984,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1844,(R (R Z7226 u64 64) u128 128),Z1844,Z1844⟩,Z2782,(R Z4298 u20 20)⟩,⟨⟨Z758,(R (R Z6258 u16 16) u94 94),Z758,Z758⟩,⟨Z2080,(R Z7455 u94 94),Z2080,Z2080⟩,(R u113 Z2934 113),Z5218⟩,⟨⟨Z1104,(R Z6594 u94 94),Z1104,Z1104⟩,⟨(R u45 Z2311 45),(R (R (R Z7786 u64 64) u94 94) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3211,(R Z5410 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5780 u32 32) u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u93 Z1515 93) u94 94),(R (R Z6970 u64 64) u128 128),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,(R u113 Z2617 113),Z3761⟩,⟨⟨(R u72 Z395 72),Z6054,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1884,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1884,Z1884⟩,Z2815,(R Z4554 u32 32)⟩,⟨⟨Z883,(R Z6314 u94 94),Z883,Z883⟩,⟨Z2155,(R Z7569 u94 94),Z2155,Z2155⟩,Z2987,(R (R Z5274 u32 32) u60 60)⟩,⟨⟨Z1128,(R (R Z6700 u64 64) u128 128),Z1128,Z1128⟩,⟨(R u109 Z2356 109),Z7837,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3339,(R Z5469 u32 32)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5838,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1659,Z7018,Z1659,Z1659⟩,Z2670,Z3854⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z6108 u16 16),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u38 Z1959 38),(R (R Z7366 u16 16) u94 94),(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2846,Z4604⟩,⟨⟨Z936,Z6392,Z936,Z936⟩,⟨(R u43 (R Z2225 u11 11) 43),Z7619,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,(R (R Z3100 u92 92) u128 128),Z5308⟩,⟨⟨(R u23 Z1156 23),(R Z6809 u94 94),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3464,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5638 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u72 Z1244 72),Z6905,(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u113 Z2517 113),Z3642⟩,⟨⟨(R u38 (R u14 Z256 14) 38),(R Z5867 u60 60),(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨(R Z1782 u102 102),(R (R Z7117 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u38 Z2748 38),Z4236⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6198 u94 94),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2048,Z7411,Z2048,Z2048⟩,Z2882,(R Z5193 u20 20)⟩,⟨⟨(R u93 Z1076 93),Z6486,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7681 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3167,(R (R Z5380 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5768 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1358 u94 94),Z6942,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u113 Z2555 113),Z3712⟩,⟨⟨(R u72 Z383 72),Z6022,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1853,(R (R Z7237 u64 64) u128 128),Z1853,Z1853⟩,(R Z2786 u102 102),(R Z4331 u32 32)⟩,⟨⟨Z775,(R Z6270 u16 16),Z775,Z775⟩,⟨(R u72 Z2084 72),Z7475,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R (R Z2968 u26 26) u60 60),(R (R Z5237 u26 26) u32 32)⟩,⟨⟨Z1108,(R (R Z6628 u64 64) u128 128),Z1108,Z1108⟩,⟨(R u109 Z2315 109),(R (R (R Z7795 u64 64) u94 94) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3236 u64 64),(R (R Z5415 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5784 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u14 Z1539 14),Z6978,(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R (R Z2650 u20 20) u60 60),Z3774⟩,⟨⟨(R u72 Z399 72),(R Z6068 u94 94),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1888,(R Z7321 u16 16),Z1888,Z1888⟩,Z2821,(R Z4568 u32 32)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z6326,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z2178 u46 46),Z7574,(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z2991,Z5284⟩,⟨⟨Z1140,(R (R Z6712 u64 64) u128 128),Z1140,Z1140⟩,⟨Z2382,(R (R Z7852 u64 64) u128 128),Z2382,Z2382⟩,Z3357,Z5476⟩⟩,⟨⟨⟨Z177,Z5843,Z177,Z177⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z7026 u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,Z2674,Z3873⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6122,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R u38 Z1967 38) u46 46),(R Z7373 u16 16),(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,Z2853,Z4620⟩,⟨⟨(R Z985 u87 87),Z6420,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z2229 107),(R (R Z7631 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3104 u92 92) u128 128),Z5312⟩,⟨⟨(R u23 Z1160 23),(R (R Z6817 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R Z2484 u128 128),Z3491,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5644 u26 26) u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1249 u87 87),(R (R Z6916 u64 64) u128 128),(R Z1249 u87 87),(R Z1249 u87 87)⟩,(R u49 Z2523 49),Z3656⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5872 u60 60),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u107 Z1815 107),(R (R Z7162 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2762,Z4246⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),(R (R Z6230 u64 64) u128 128),(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,⟨(R u38 Z2052 38),Z7419,(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R Z2890 u128 128),(R (R Z5205 u20 20) u60 60)⟩,⟨⟨Z1096,Z6518,Z1096,Z1096⟩,⟨(R u107 Z2271 107),(R (R Z7687 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3189,(R Z5388 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5772 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 (R u27 Z1365 27) 28),(R (R Z6958 u64 64) u128 128),(R u28 (R u27 Z1365 27) 28),(R u28 (R u27 Z1365 27) 28)⟩,(R u49 Z2576 49),Z3722⟩,⟨⟨(R u72 Z387 72),Z6034,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1863,(R (R Z7277 u64 64) u128 128),Z1863,Z1863⟩,Z2795,Z4362⟩,⟨⟨Z813,(R Z6284 u16 16),Z813,Z813⟩,⟨(R u72 Z2094 72),(R Z7492 u94 94),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2976,(R (R Z5244 u26 26) u60 60)⟩,⟨⟨Z1112,(R (R Z6650 u64 64) u128 128),Z1112,Z1112⟩,⟨(R u109 Z2321 109),Z7818,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3258 u128 128),(R Z5438 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5788 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z7003 u94 94),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,Z2661,Z3823⟩,⟨⟨(R u72 Z403 72),Z6080,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u109 Z1930 109),(R Z7328 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2835 u87 87),(R Z4576 u32 32)⟩,⟨⟨Z923,Z6340,Z923,Z923⟩,⟨Z2203,(R Z7600 u94 94),Z2203,Z2203⟩,Z2999,(R Z5300 u60 60)⟩,⟨⟨(R Z1146 u94 94),Z6727,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3439,Z5480⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5854 u60 60),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7035 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2678,Z3881⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z6148,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z2018,(R Z7384 u16 16),Z2018,Z2018⟩,(R Z2862 u64 64),Z4668⟩,⟨⟨Z1019,(R (R Z6446 u64 64) u128 128),Z1019,Z1019⟩,⟨(R u107 Z2234 107),(R Z7655 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3134 109),(R Z5322 u20 20)⟩,⟨⟨(R u23 Z1165 23),Z6824,(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u49 Z2505 49),Z3547,(R Z5506 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5652 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1299 93),(R (R Z6923 u16 16) u94 94),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2531 49),Z3680⟩,⟨⟨(R u72 Z330 72),Z5972,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u107 Z1828 107),(R Z7184 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2773,(R (R Z4274 u20 20) u32 32)⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R Z6244 u16 16),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u38 Z2060 38),Z7429,(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R u49 Z2904 49),(R Z5212 u32 32)⟩,⟨⟨Z1100,(R Z6586 u94 94),Z1100,Z1100⟩,⟨(R Z2294 u76 76),(R Z7778 u94 94),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R (R Z3207 u94 94) u128 128),(R Z5403 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5776 u32 32) u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1506 93),Z6965,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2603 113),Z3756⟩,⟨⟨(R u72 Z391 72),Z6042,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1875,(R Z7295 u16 16),Z1875,Z1875⟩,(R u23 Z2802 23),(R Z4444 u26 26)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6296,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7532 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2983,(R Z5270 u32 32)⟩,⟨⟨Z1122,Z6692,Z1122,Z1122⟩,⟨(R u109 Z2325 109),Z7827,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3263,(R Z5464 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5802,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1602 93),(R Z7007 u94 94),(R u93 Z1602 93),(R u93 Z1602 93)⟩,Z2665,Z3831⟩,⟨⟨(R u65 Z437 65),Z6092,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u38 Z1950 38),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R Z2839 u87 87),(R Z4584 u32 32)⟩,⟨⟨Z931,Z6356,Z931,Z931⟩,⟨(R u43 Z2212 43),Z7612,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3033 107),(R Z5304 u60 60)⟩,⟨⟨(R u23 Z1152 23),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3458,Z5494⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u38 Z1742 38),Z7069,(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R u113 Z2712 113),Z3885⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z6166 u64 64) u128 128),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z2025,(R Z7392 u16 16),Z2025,Z2025⟩,Z2867,Z4688⟩,⟨⟨Z1028,Z6464,Z1028,Z1028⟩,⟨(R u107 Z2239 107),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109),(R (R (R Z5342 u20 20) u26 26) u32 32)⟩,⟨⟨Z1201,(R Z6850 u94 94),Z1201,Z1201⟩,(R u113 Z2509 113),Z3575,(R (R Z5611 u26 26) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5616 u26 26) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1240,(R Z6892 u94 94),Z1240,Z1240⟩,(R u113 Z2514 113),Z3620⟩,⟨⟨(R u65 Z239 65),Z5864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1779 u102 102),(R Z7098 u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u113 Z2720 113),Z4220⟩,⟨⟨(R u109 Z659 109),Z6184,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2044,Z7399,Z2044,Z2044⟩,Z2876,(R Z4712 u60 60)⟩,⟨⟨(R Z1040 u92 92),Z6478,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u43 Z2244 43),Z7673,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3158,(R (R Z5377 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5758 u32 32) u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1354 u92 92) u94 94),Z6934,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u113 Z2552 113),Z3707⟩,⟨⟨(R u72 Z380 72),(R Z5994 u94 94),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1847,(R Z7229 u94 94),Z1847,Z1847⟩,(R Z2783 u102 102),(R Z4300 u20 20)⟩,⟨⟨Z772,(R (R Z6260 u16 16) u94 94),Z772,Z772⟩,⟨Z2081,(R Z7456 u94 94),Z2081,Z2081⟩,Z2942,(R Z5219 u60 60)⟩,⟨⟨Z1105,(R (R (R Z6598 u64 64) u94 94) u128 128),Z1105,Z1105⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R (R Z7790 u64 64) u94 94) u128 128),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R Z3232 u64 64),(R Z5411 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5781 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z6973 u94 94),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,Z2626,Z3762⟩,⟨⟨(R u72 Z396 72),Z6056,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1885,(R Z7307 u16 16),Z1885,Z1885⟩,Z2816,(R Z4556 u32 32)⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z6316 u94 94),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z2175,Z7571,Z2175,Z2175⟩,Z2988,(R Z5275 u32 32)⟩,⟨⟨Z1131,(R (R Z6705 u64 64) u128 128),Z1131,Z1131⟩,⟨(R u109 Z2358 109),(R (R Z7839 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351,(R (R Z5470 u32 32) u60 60)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5839,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z7021 u64 64) u128 128),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,Z2671,Z3861⟩,⟨⟨Z495,Z6112,Z495,Z495⟩,⟨(R u38 Z1962 38),(R (R Z7367 u16 16) u94 94),(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2847,Z4608⟩,⟨⟨Z972,(R (R Z6398 u64 64) u128 128),Z972,Z972⟩,⟨(R u107 Z2226 107),(R (R Z7622 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3101 u92 92) u128 128),Z5309⟩,⟨⟨(R u23 Z1157 23),Z6811,(R u23 Z1157 23),(R u23 Z1157 23)⟩,Z2479,Z3465,Z5499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5639 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1245,(R Z6908 u94 94),Z1245,Z1245⟩,(R u113 Z2519 113),Z3649⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z5868,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1784,(R Z7138 u94 94),Z1784,Z1784⟩,Z2749,Z4237⟩,⟨⟨(R u14 Z679 14),Z6218,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z2049,(R Z7414 u94 94),Z2049,Z2049⟩,Z2885,(R (R Z5195 u20 20) u26 26)⟩,⟨⟨(R u93 Z1077 93),(R (R Z6490 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7683,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3176,(R (R Z5381 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5769 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z6945 u64 64) u128 128),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u113 Z2556 113),Z3715⟩,⟨⟨(R u72 Z384 72),(R (R Z6026 u64 64) u128 128),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1856,(R Z7261 u94 94),Z1856,Z1856⟩,Z2787,Z4344⟩,⟨⟨Z776,(R Z6277 u16 16),Z776,Z776⟩,⟨(R u72 Z2085 72),(R (R Z7478 u64 64) u128 128),(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R (R Z2972 u26 26) u60 60),(R Z5241 u26 26)⟩,⟨⟨Z1109,Z6638,Z1109,Z1109⟩,⟨(R u109 Z2316 109),Z7800,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3237,(R (R Z5433 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5785 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1541 u26 26) u29 29) u32 32),Z6980,(R (R (R Z1541 u26 26) u29 29) u32 32),(R (R (R Z1541 u26 26) u29 29) u32 32)⟩,(R Z2651 u20 20),Z3795⟩,⟨⟨(R u72 Z400 72),Z6072,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1889,(R (R Z7323 u16 16) u94 94),Z1889,Z1889⟩,Z2827,(R Z4570 u32 32)⟩,⟨⟨Z920,Z6328,Z920,Z920⟩,⟨(R Z2180 u46 46),(R (R Z7577 u64 64) u128 128),(R Z2180 u46 46),(R Z2180 u46 46)⟩,Z2993,Z5292⟩,⟨⟨(R Z1142 u94 94),Z6718,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3359,Z5477⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5846,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z7027,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,Z2675,Z3874⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z6124,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R u38 Z1969 38) u46 46),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R u38 Z1969 38) u46 46),(R (R u38 Z1969 38) u46 46)⟩,Z2856,Z4652⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z6424,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u107 Z2230 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3105,(R (R Z5314 u20 20) u26 26)⟩,⟨⟨(R u23 Z1161 23),(R Z6820 u94 94),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R Z2485 u128 128),Z3493,(R Z5503 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5645 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R Z6917 u16 16),Z1254,Z1254⟩,(R u49 Z2526 49),Z3671⟩,⟨⟨Z300,Z5882,Z300,Z300⟩,⟨(R u107 Z1818 107),(R Z7175 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2764,Z4248⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u46 46),(R (R Z6232 u64 64) u128 128),(R (R (R u14 Z695 14) u16 16) u46 46),(R (R (R u14 Z695 14) u16 16) u46 46)⟩,⟨Z2054,(R (R Z7422 u64 64) u128 128),Z2054,Z2054⟩,(R Z2891 u128 128),(R Z5206 u20 20)⟩,⟨⟨Z1097,(R (R Z6530 u64 64) u128 128),Z1097,Z1097⟩,⟨(R u107 Z2273 107),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3201,(R Z5399 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5773 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 (R u27 Z1367 27) 28),Z6959,(R u28 (R u27 Z1367 27) 28),(R u28 (R u27 Z1367 27) 28)⟩,(R u49 Z2579 49),Z3733⟩,⟨⟨(R u72 Z388 72),Z6036,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1864,Z7279,Z1864,Z1864⟩,(R u23 Z2796 23),Z4364⟩,⟨⟨(R u72 Z823 72),(R Z6285 u16 16),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u72 Z2095 72),(R (R Z7500 u64 64) u128 128),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2978,(R Z5245 u26 26)⟩,⟨⟨Z1113,Z6660,Z1113,Z1113⟩,⟨(R u109 Z2322 109),Z7819,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3260 u128 128),(R Z5439 u26 26)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1591 27),(R Z7004 u94 94),(R u27 Z1591 27),(R u27 Z1591 27)⟩,Z2662,Z3826⟩,⟨⟨(R u72 Z404 72),Z6082,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u109 Z1931 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2836 u87 87),(R (R Z4580 u32 32) u60 60)⟩,⟨⟨Z924,(R (R Z6348 u64 64) u128 128),Z924,Z924⟩,⟨Z2204,(R Z7601 u94 94),Z2204,Z2204⟩,(R u43 (R u27 Z3018 27) 43),Z5301⟩,⟨⟨(R Z1147 u94 94),(R Z6766 u16 16),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3451,Z5488⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7036 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2679,Z3882⟩,⟨⟨(R u107 Z551 107),Z6156,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2020,(R Z7385 u16 16),Z2020,Z2020⟩,(R Z2864 u64 64),Z4672⟩,⟨⟨Z1022,(R (R Z6448 u64 64) u128 128),Z1022,Z1022⟩,⟨(R u107 Z2235 107),(R Z7656 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3137 109),(R (R Z5324 u20 20) u60 60)⟩,⟨⟨(R u23 Z1166 23),Z6825,(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u113 Z2506 113),Z3548,(R Z5507 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5754 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1304 u91 91),(R Z6926 u16 16),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u49 Z2532 49),Z3682⟩,⟨⟨(R u72 Z331 72),Z5976,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1833,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1833,Z1833⟩,Z2775,(R (R Z4276 u20 20) u32 32)⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z6246 u16 16),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u38 Z2061 38),Z7430,(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R u113 Z2921 113),Z5213⟩,⟨⟨Z1101,(R Z6588 u94 94),Z1101,Z1101⟩,⟨(R u45 Z2307 45),(R (R (R Z7781 u64 64) u94 94) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3208 u94 94) u128 128),(R Z5406 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5777 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1507 93),Z6966,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2605 113),Z3758⟩,⟨⟨(R u72 Z392 72),Z6044,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1879,(R (R Z7298 u16 16) u94 94),Z1879,Z1879⟩,Z2804,(R Z4448 u26 26)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6300,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2984,(R Z5271 u32 32)⟩,⟨⟨Z1124,Z6694,Z1124,Z1124⟩,⟨(R u109 Z2326 109),(R (R Z7829 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3325,(R Z5466 u32 32)⟩⟩,⟨⟨⟨Z139,Z5805,Z139,Z139⟩,⟨Z1608,(R (R (R Z7008 u64 64) u94 94) u128 128),Z1608,Z1608⟩,Z2666,Z3843⟩,⟨⟨(R u65 Z440 65),Z6094,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u38 Z1953 38),(R (R Z7363 u16 16) u94 94),(R u38 Z1953 38),(R u38 Z1953 38)⟩,Z2840,(R Z4586 u32 32)⟩,⟨⟨Z932,(R Z6366 u94 94),Z932,Z932⟩,⟨(R u43 Z2213 43),Z7613,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3037 107),Z5305⟩,⟨⟨(R u23 Z1153 23),Z6780,(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2435,Z3460,Z5495⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5860 u60 60),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1755,Z7070,Z1755,Z1755⟩,(R u113 Z2713 113),Z3886⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R Z6168 u64 64) u128 128),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z2032,(R Z7393 u16 16),Z2032,Z2032⟩,Z2869,Z4692⟩,⟨⟨Z1031,Z6466,Z1031,Z1031⟩,⟨(R u107 Z2240 107),Z7667,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109),(R (R Z5347 u20 20) u26 26)⟩,⟨⟨(R u23 Z1205 23),(R Z6851 u94 94),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u113 Z2510 113),Z3599,(R (R Z5612 u26 26) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5621 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u72 Z1241 72),(R (R Z6900 u64 64) u128 128),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u113 Z2515 113),Z3637⟩,⟨⟨Z244,Z5865,Z244,Z244⟩,⟨(R Z1780 u102 102),(R (R Z7106 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u113 Z2726 113),Z4228⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6186,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z2046,(R Z7402 u94 94),Z2046,Z2046⟩,Z2878,Z4720⟩,⟨⟨(R Z1041 u92 92),Z6482,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7677 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3163,(R (R Z5378 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5759 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z6937 u94 94),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u113 Z2553 113),Z3708⟩,⟨⟨(R u72 Z381 72),Z6016,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1849,Z7232,Z1849,Z1849⟩,(R Z2784 u102 102),(R (R Z4304 u20 20) u60 60)⟩,⟨⟨Z773,(R Z6264 u16 16),Z773,Z773⟩,⟨(R u72 Z2082 72),(R Z7457 u94 94),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2946,Z5220⟩,⟨⟨Z1106,(R (R (R Z6600 u64 64) u94 94) u128 128),Z1106,Z1106⟩,⟨(R u109 Z2313 109),(R Z7792 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3234 u64 64),(R Z5413 u20 20)⟩⟩,⟨⟨⟨Z87,(R Z5782 u32 32),Z87,Z87⟩,⟨(R (R u93 Z1517 93) u94 94),Z6975,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,Z2628,Z3763⟩,⟨⟨(R u72 Z397 72),Z6058,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1886,(R (R Z7311 u16 16) u94 94),Z1886,Z1886⟩,Z2818,(R Z4564 u32 32)⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z6320,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R Z2176 u46 46),Z7572,(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z2989,(R Z5276 u32 32)⟩,⟨⟨Z1133,(R (R Z6708 u64 64) u128 128),Z1133,Z1133⟩,⟨(R u109 Z2361 109),Z7840,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3352,(R Z5471 u32 32)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5841,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z7022,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,Z2672,Z3866⟩,⟨⟨Z505,Z6116,Z505,Z505⟩,⟨(R (R u38 Z1964 38) u46 46),(R (R Z7368 u16 16) u94 94),(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,Z2850,(R Z4612 u60 60)⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z6404,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u107 Z2227 107),Z7623,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3102 u92 92),(R Z5310 u60 60)⟩,⟨⟨(R u23 Z1158 23),Z6812,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R Z2482 u128 128),Z3467,(R Z5500 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5640 u26 26) u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u72 Z1246 72),Z6909,(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R u113 Z2521 113),Z3653⟩,⟨⟨(R u72 Z276 72),(R Z5870 u60 60),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u43 Z1789 43),(R Z7142 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u38 Z2750 38),Z4240⟩,⟨⟨(R u14 Z688 14),Z6220,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u38 Z2050 38),Z7417,(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R Z2887 u128 128),(R (R Z5198 u20 20) u32 32)⟩,⟨⟨(R Z1091 u87 87),(R (R Z6492 u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z2269 107),(R (R Z7684 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3179 u46 46) u64 64),(R Z5383 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5770 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 (R u27 Z1361 27) 28),Z6946,(R u28 (R u27 Z1361 27) 28),(R u28 (R u27 Z1361 27) 28)⟩,(R u113 Z2557 113),Z3716⟩,⟨⟨(R u72 Z385 72),Z6030,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1858,(R (R (R Z7264 u64 64) u94 94) u128 128),Z1858,Z1858⟩,Z2790,Z4350⟩,⟨⟨(R u72 Z811 72),(R Z6278 u16 16),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z2092,(R (R Z7485 u64 64) u128 128),Z2092,Z2092⟩,Z2973,(R Z5242 u26 26)⟩,⟨⟨Z1110,Z6640,Z1110,Z1110⟩,⟨(R u109 Z2317 109),Z7812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3252,(R Z5436 u26 26)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5786 u32 32) u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1572,(R (R Z6981 u64 64) u128 128),Z1572,Z1572⟩,Z2659,Z3799⟩,⟨⟨(R u72 Z401 72),Z6074,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1890,(R Z7325 u16 16),Z1890,Z1890⟩,Z2830,(R Z4572 u32 32)⟩,⟨⟨Z921,Z6334,Z921,Z921⟩,⟨Z2201,(R Z7598 u94 94),Z2201,Z2201⟩,Z2996,Z5298⟩,⟨⟨(R Z1143 u94 94),Z6719,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3433,(R Z5478 u60 60)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5852,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7032,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2676,Z3875⟩,⟨⟨(R Z509 u76 76),Z6140,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z2006,(R Z7379 u16 16),Z2006,Z2006⟩,Z2859,Z4656⟩,⟨⟨Z1016,Z6440,Z1016,Z1016⟩,⟨(R u107 Z2232 107),(R Z7653 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3108 45),(R (R Z5317 u20 20) u32 32)⟩,⟨⟨(R u23 Z1163 23),Z6822,(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R Z2486 u128 128),Z3495,Z5504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5646 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),(R Z6919 u16 16),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2529 49),Z3672⟩,⟨⟨(R u23 Z320 23),Z5954,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u107 Z1819 107),(R (R Z7179 u16 16) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2769,Z4252⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u46 46),(R Z6236 u16 16),(R (R (R u14 Z697 14) u16 16) u46 46),(R (R (R u14 Z697 14) u16 16) u46 46)⟩,⟨Z2055,(R Z7425 u94 94),Z2055,Z2055⟩,(R Z2892 u128 128),(R Z5207 u20 20)⟩,⟨⟨Z1098,(R Z6572 u94 94),Z1098,Z1098⟩,⟨(R u107 Z2274 107),(R Z7776 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3205 u128 128),(R (R Z5400 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5774 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 (R Z1386 u11 11) 27),(R Z6962 u94 94),(R u27 (R Z1386 u11 11) 27),(R u27 (R Z1386 u11 11) 27)⟩,(R u49 Z2587 49),Z3735⟩,⟨⟨(R u72 Z389 72),(R Z6038 u16 16),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1866,(R (R Z7291 u64 64) u128 128),Z1866,Z1866⟩,(R u23 Z2797 23),(R (R Z4430 u26 26) u32 32)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z6286 u16 16),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R Z2096 u102 102),(R Z7503 u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2979,(R Z5246 u26 26)⟩,⟨⟨Z1114,Z6664,Z1114,Z1114⟩,⟨(R u109 Z2323 109),Z7820,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3261 u128 128),(R Z5441 u26 26)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5798,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1592 23),(R Z7005 u94 94),(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2663,Z3829⟩,⟨⟨(R u72 Z405 72),Z6086,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R Z1939 u102 102),(R (R Z7334 u16 16) u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R Z2837 u87 87),(R Z4581 u32 32)⟩,⟨⟨Z926,Z6352,Z926,Z926⟩,⟨Z2205,(R Z7602 u94 94),Z2205,Z2205⟩,(R u107 Z3028 107),Z5302⟩,⟨⟨(R u23 Z1149 23),(R (R Z6770 u16 16) u94 94),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u109 (R u107 Z2419 107) 109),Z3452,(R Z5491 u60 60)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5856,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7059 u16 16) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2680,Z3883⟩,⟨⟨(R u107 Z556 107),Z6160,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2021,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2021,Z2021⟩,(R Z2865 u64 64),Z4676⟩,⟨⟨Z1025,(R Z6458 u94 94),Z1025,Z1025⟩,⟨(R u107 Z2236 107),(R Z7657 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3139 109),(R Z5325 u20 20)⟩,⟨⟨(R u23 Z1167 23),(R (R Z6828 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u113 Z2507 113),Z3550,(R (R Z5608 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5755 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z6929 u16 16),Z1341,Z1341⟩,(R u113 Z2549 113),Z3684⟩,⟨⟨(R u72 Z333 72),Z5980,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1837,Z7215,Z1837,Z1837⟩,Z2778,(R Z4288 u20 20)⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R Z6248 u16 16),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u38 Z2063 38),(R (R Z7433 u64 64) u128 128),(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R u113 Z2924 113),Z5216⟩,⟨⟨Z1102,(R Z6590 u94 94),Z1102,Z1102⟩,⟨(R u45 Z2309 45),(R Z7782 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3209 u94 94),(R Z5408 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5778 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u93 Z1513 93) u94 94),Z6967,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,(R u113 Z2614 113),Z3759⟩,⟨⟨(R u72 Z393 72),Z6046,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1880,(R Z7301 u16 16),Z1880,Z1880⟩,(R u23 Z2805 23),(R Z4452 u26 26)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6302,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7556 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2985,(R Z5272 u32 32)⟩,⟨⟨Z1125,Z6696,Z1125,Z1125⟩,⟨(R u109 Z2327 109),(R (R Z7831 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3328,(R Z5467 u32 32)⟩⟩,⟨⟨⟨Z141,Z5806,Z141,Z141⟩,⟨(R u93 Z1614 93),(R (R Z7015 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2667,Z3845⟩,⟨⟨(R u65 Z446 65),(R (R Z6098 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u38 Z1955 38),(R (R Z7364 u16 16) u94 94),(R u38 Z1955 38),(R u38 Z1955 38)⟩,Z2841,(R Z4588 u32 32)⟩,⟨⟨Z933,Z6372,Z933,Z933⟩,⟨(R u43 Z2217 43),(R (R Z7617 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3042 107),Z5306⟩,⟨⟨(R u23 Z1154 23),Z6781,(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R (R Z2456 u46 46) u64 64),Z3462,(R Z5496 u60 60)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5861 u60 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1771,(R Z7073 u94 94),Z1771,Z1771⟩,(R u113 Z2714 113),Z4196⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z6170 u16 16),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z2034,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2034,Z2034⟩,Z2870,(R Z4700 u60 60)⟩,⟨⟨(R Z1036 u92 92),Z6468,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z2241 107),Z7668,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z5373 u20 20) u32 32)⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z6855 u64 64) u94 94) u128 128),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,(R u113 Z2511 113),Z3601,(R (R Z5613 u26 26) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5635 u26 26) u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z1243 72),Z6902,(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u113 Z2516 113),Z3641⟩,⟨⟨Z247,(R Z5866 u60 60),Z247,Z247⟩,⟨Z1781,(R Z7109 u94 94),Z1781,Z1781⟩,Z2734,Z4232⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6188,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2047,(R (R Z7410 u64 64) u128 128),Z2047,Z2047⟩,Z2879,Z4732⟩,⟨⟨Z1042,Z6484,Z1042,Z1042⟩,⟨(R u43 Z2247 43),Z7678,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3165,(R (R (R Z5379 u20 20) u32 32) u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5760 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1356 u92 92) u94 94),Z6940,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u113 Z2554 113),Z3710⟩,⟨⟨(R u72 Z382 72),Z6020,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1850,Z7234,Z1850,Z1850⟩,(R Z2785 u102 102),(R Z4329 u32 32)⟩,⟨⟨Z774,(R Z6266 u16 16),Z774,Z774⟩,⟨Z2083,(R (R (R Z7460 u64 64) u94 94) u128 128),Z2083,Z2083⟩,Z2952,Z5221⟩,⟨⟨Z1107,Z6620,Z1107,Z1107⟩,⟨(R u109 Z2314 109),(R (R (R Z7793 u64 64) u94 94) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3235 u64 64),(R Z5414 u20 20)⟩⟩,⟨⟨⟨Z88,(R (R Z5783 u32 32) u60 60),Z88,Z88⟩,⟨(R u93 Z1518 93),Z6977,(R u93 Z1518 93),(R u93 Z1518 93)⟩,Z2640,Z3773⟩,⟨⟨(R u72 Z398 72),(R Z6066 u94 94),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1887,(R Z7320 u16 16),Z1887,Z1887⟩,Z2819,(R Z4566 u32 32)⟩,⟨⟨(R Z906 u20 20),Z6324,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z2177 u46 46),Z7573,(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z2990,Z5279⟩,⟨⟨Z1134,(R (R Z6710 u64 64) u128 128),Z1134,Z1134⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7841 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3353,(R Z5472 u32 32)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5842,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z7023,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,Z2673,Z3868⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6120,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R u38 Z1965 38) u46 46),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,Z2852,Z4616⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z6416 u94 94),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u107 Z2228 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3103 u92 92) u128 128),(R Z5311 u60 60)⟩,⟨⟨(R u23 Z1159 23),Z6813,(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2483,Z3489,Z5501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5643 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u72 Z1247 72),Z6913,(R u72 Z1247 72),(R u72 Z1247 72)⟩,Z2522,Z3654⟩,⟨⟨(R u72 Z285 72),Z5871,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1807,(R (R (R Z7144 u64 64) u94 94) u128 128),Z1807,Z1807⟩,(R u38 Z2754 38),(R Z4244 u60 60)⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z6226,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u38 Z2051 38),Z7418,(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R Z2888 u128 128),(R Z5203 u20 20)⟩,⟨⟨Z1095,Z6509,Z1095,Z1095⟩,⟨(R u107 Z2270 107),(R (R Z7686 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3182 u46 46) u64 64),(R (R Z5387 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5771 u32 32) u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 (R u27 Z1362 27) 28),(R Z6950 u94 94),(R u28 (R u27 Z1362 27) 28),(R u28 (R u27 Z1362 27) 28)⟩,(R u113 Z2558 113),Z3719⟩,⟨⟨(R u72 Z386 72),Z6032,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1859,Z7272,Z1859,Z1859⟩,Z2793,Z4352⟩,⟨⟨(R u72 Z812 72),(R Z6280 u16 16),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u72 Z2093 72),Z7489,(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2975,(R Z5243 u26 26)⟩,⟨⟨Z1111,Z6646,Z1111,Z1111⟩,⟨(R u109 Z2320 109),(R (R Z7814 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3255,(R Z5437 u26 26)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5787 u32 32) u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z7002 u94 94),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,Z2660,Z3800⟩,⟨⟨(R u72 Z402 72),Z6078,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z7326 u16 16),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2834,(R Z4574 u32 32)⟩,⟨⟨Z922,Z6336,Z922,Z922⟩,⟨Z2202,(R Z7599 u94 94),Z2202,Z2202⟩,Z2997,Z5299⟩,⟨⟨(R Z1145 u94 94),Z6725,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3434,Z5479⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5853,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7033 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2677,Z3880⟩,⟨⟨(R Z510 u78 78),Z6144,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z2017,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2017,Z2017⟩,(R Z2861 u64 64),(R Z4664 u60 60)⟩,⟨⟨Z1018,Z6444,Z1018,Z1018⟩,⟨(R u107 Z2233 107),(R Z7654 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3117 45),(R Z5321 u20 20)⟩,⟨⟨(R u23 Z1164 23),Z6823,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u49 Z2496 49),Z3546,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5648 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1287 93),(R Z6920 u16 16),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2530 49),Z3675⟩,⟨⟨(R u72 Z328 72),Z5956,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u107 Z1827 107),(R Z7180 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2771,(R (R Z4262 u20 20) u26 26)⟩,⟨⟨Z724,(R Z6240 u16 16),Z724,Z724⟩,⟨Z2057,Z7428,Z2057,Z2057⟩,(R u49 Z2898 49),(R Z5209 u26 26)⟩,⟨⟨Z1099,(R Z6574 u94 94),Z1099,Z1099⟩,⟨(R u107 Z2276 107),(R Z7777 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3206 u94 94) u128 128),(R Z5402 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5775 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1503 93),Z6964,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2602 113),Z3737⟩,⟨⟨(R u72 Z390 72),(R Z6040 u16 16),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1869,(R Z7294 u16 16),Z1869,Z1869⟩,Z2801,(R (R Z4432 u26 26) u32 32)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7511 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2982,(R Z5268 u32 32)⟩,⟨⟨Z1115,Z6676,Z1115,Z1115⟩,⟨(R u109 Z2324 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3262 u128 128),(R Z5442 u26 26)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5801,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1601 93),(R Z7006 u94 94),(R u93 Z1601 93),(R u93 Z1601 93)⟩,Z2664,Z3830⟩,⟨⟨(R u65 Z434 65),Z6088,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u38 Z1946 38),(R Z7339 u16 16),(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R Z2838 u87 87),(R Z4582 u32 32)⟩,⟨⟨Z927,Z6354,Z927,Z927⟩,⟨Z2206,(R (R (R Z7604 u64 64) u94 94) u128 128),Z2206,Z2206⟩,(R u107 Z3031 107),Z5303⟩,⟨⟨(R u23 Z1151 23),(R Z6775 u16 16),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3454,Z5492⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1731,(R Z7064 u16 16),Z1731,Z1731⟩,(R u113 Z2708 113),Z3884⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z6162,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z2022,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2022,Z2022⟩,(R Z2866 u64 64),(R Z4684 u60 60)⟩,⟨⟨Z1027,(R Z6460 u94 94),Z1027,Z1027⟩,⟨(R u107 Z2238 107),(R Z7658 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 (R u93 Z3141 93) 109),(R Z5326 u20 20)⟩,⟨⟨(R u23 Z1168 23),(R Z6849 u94 94),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u113 Z2508 113),Z3551,(R (R Z5610 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5756 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1342,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1342,Z1342⟩,(R u113 Z2550 113),Z3686⟩,⟨⟨(R u72 Z335 72),Z5982,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1841,Z7221,Z1841,Z1841⟩,(R Z2781 u102 102),(R Z4296 u20 20)⟩,⟨⟨(R Z750 u11 11),(R (R Z6257 u16 16) u94 94),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z2066,(R Z7454 u94 94),Z2066,Z2066⟩,(R u113 Z2928 113),Z5217⟩,⟨⟨Z1103,(R Z6592 u94 94),Z1103,Z1103⟩,⟨(R u45 Z2310 45),(R Z7783 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3210 u94 94) u128 128),(R (R Z5409 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5779 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u93 Z1514 93) u94 94),Z6968,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,(R u113 Z2616 113),Z3760⟩,⟨⟨(R u72 Z394 72),Z6048,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1882,(R Z7303 u16 16),Z1882,Z1882⟩,(R u23 Z2807 23),(R (R Z4460 u26 26) u60 60)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6304,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7563 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2986,(R Z5273 u32 32)⟩,⟨⟨Z1127,(R (R Z6698 u64 64) u128 128),Z1127,Z1127⟩,⟨(R u109 Z2328 109),(R (R Z7836 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3337,(R Z5468 u32 32)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5807,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R (R Z1623 u87 87) u91 91),Z7016,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,Z2669,Z3847⟩,⟨⟨Z459,(R (R Z6100 u64 64) u128 128),Z459,Z459⟩,⟨(R u38 Z1956 38),(R (R Z7365 u16 16) u94 94),(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2844,Z4596⟩,⟨⟨Z934,Z6386,Z934,Z934⟩,⟨(R u43 Z2222 43),Z7618,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3099 u128 128),(R Z5307 u60 60)⟩,⟨⟨(R u23 Z1155 23),Z6806,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R (R Z2457 u16 16) u46 46),Z3463,Z5497⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1772,(R (R Z7081 u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2718 113),(R Z4214 u32 32)⟩,⟨⟨(R u45 Z631 45),Z6174,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z2038,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2038,Z2038⟩,Z2872,Z4704⟩,⟨⟨(R Z1037 u92 92),Z6472,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2242,Z7669,Z2242,Z2242⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5375 u20 20) u32 32)⟩,⟨⟨Z1238,Z6865,Z1238,Z1238⟩,(R u113 Z2512 113),Z3602,(R (R (R Z5614 u26 26) u32 32) u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21723 ok21723)
