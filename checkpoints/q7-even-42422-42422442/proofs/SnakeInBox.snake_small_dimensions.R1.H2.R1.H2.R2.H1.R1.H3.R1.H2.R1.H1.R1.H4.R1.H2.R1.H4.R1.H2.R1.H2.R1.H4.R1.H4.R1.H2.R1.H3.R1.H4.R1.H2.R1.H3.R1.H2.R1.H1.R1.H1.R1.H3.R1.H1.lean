import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 8560081976655523119240) (lf 954846689524023320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4362592313) (lf 1044957720103157796) (lf 4362592313) (lf 4362592313)) (node (lf 16577847527) (lf 9002947946860493013028) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 954870333990141982) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 86869472280606) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443769540) (lf 140746078969916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8657952817) (lf 936842186350624810) (lf 8657952817) (lf 8657952817))) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (node (lf 64324987297813) (lf 819750797746552878) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 9002866866674037407752) (lf 1744981) (lf 1744981)) (node (lf 1720445434587889726) (lf 1071954575231516722) (lf 1720445434587889726) (lf 1720445434587889726))) (node (node (lf 1368103) (lf 13825409102) (lf 1368103) (lf 1368103)) (node (lf 33539064487979) (lf 8265096208204882935862) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056403) (lf 9003056024455457079316) (lf 2056403) (lf 2056403)) (node (lf 3506487) (lf 8707746012778725933118) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422538) (lf 756691606870229022) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 140750441922736) (lf 950360687853895722) (lf 140750441922736) (lf 140750441922736)) (node (lf 1049465172316979368) (lf 6789194543922755797030) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 1008913531129298998) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7084387486198430908456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 6125057697579801018376) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846332147) (lf 9003074050948594499626) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667656) (lf 105564793733166) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802102669491) (lf 864791188308672564) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 8560117990604973473806) (lf 729111) (lf 729111)) (node (lf 3252619) (lf 9445831941913494585394) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981531660455) (lf 7084306412609045069848) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 9224227823600260169882) (lf 927843785873408058) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976316444752) (lf 8560054952304818077732) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3195205) (lf 8781695128555888640080) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 548916) (lf 13221666949) (lf 13221666949)) (node (lf 15906218155) (lf 819741997224329246) (lf 15906218155) (lf 15906218155)) (node (lf 1026930679425286276) (lf 1004403883784994864) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 1071947978161750054) (lf 16040943787) (lf 16040943787))) (node (node (lf 927837191354310790) (lf 10200973336) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105564995961004) (lf 8264925065921484406828) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858267791) (lf 7010510420318724866056) (lf 114912858267791) (lf 114912858267791)) (node (lf 134706416615636) (lf 9002839867066505691184) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 4228112399) (lf 102266795671606) (lf 4228112399) (lf 4228112399)) (node (lf 35737953558581) (lf 927847081589604404) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023623) (lf 9002749779680795328532) (lf 2023623) (lf 2023623)) (node (lf 3490073) (lf 9445669815625443835960) (lf 3490073) (lf 3490073))) (node (node (lf 26940786647049) (lf 783709903146827800) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356146207) (lf 8265096221399022469198) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925315) (lf 7010564478907416199204) (lf 1925315) (lf 1925315)) (lf 3473749))) (node (node (node (lf 7305658333200028598407) (lf 15033172003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 7084387480700872769566) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259987013) (lf 950363986925699122) (lf 57729259987013) (lf 57729259987013)) (node (lf 909359) (lf 792726996932493354) (lf 909359) (lf 909359))) (node (node (lf 14295408773) (lf 105563719991326) (lf 14295408773) (lf 14295408773)) (node (lf 64325255864371) (lf 954857684640301100) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395977) (lf 7010564463514253410312) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056315) (lf 9003074054247129382960) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 12885524544) (lf 319523) (lf 319523)) (node (lf 66524279021593) (lf 116556286296116) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368585) (lf 7674647256766074994708) (lf 14564368585) (lf 14564368585)) (node (lf 3227943) (lf 1062963868517138492) (lf 3227943) (lf 3227943))) (node (node (lf 128104984289447) (lf 7822239225953552613400) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691405471) (lf 1004417075643023374) (lf 106115691405471) (lf 106115691405471)) (node (lf 16443613413) (lf 1044925280483246116) (lf 16443613413) (lf 16443613413)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 90067113590792198824411146) (lf 927825094175735832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 70922862567481) (lf 950352991003951142) (lf 70922862567481) (lf 70922862567481)) (node (lf 1908841) (lf 9003056033251550101540) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 1008913530189774888) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 6862972514117985091624) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769480) (lf 1062965523287736382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315726385) (lf 1153014971685634090) (lf 7315726385) (lf 7315726385))) (node (node (lf 3825410057) (lf 11543150636) (lf 3825410057) (lf 3825410057)) (node (lf 34638441930803) (lf 7822257252446690033710) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 6051198666989325418510) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1056889) (lf 8560145031993947045938) (lf 1056889) (lf 1056889))) (node (node (lf 88859811084653856798556166) (lf 6346391613663047041048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 32439015923739) (lf 864793388137316410) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056347) (lf 6789149506826970382372) (lf 2056347) (lf 2056347)) (node (lf 3391803) (lf 8707908142365311565886) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 774706002426953758) (lf 59926672416811) (lf 59926672416811)) (node (lf 614467) (lf 1004407181917274154) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 6789203551122010554406) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723245044522893318) (lf 109964249989192) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35737416622121) (lf 7379562412976084877352) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249124504285802504266) (lf 6789140484234552836104) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 2007157) (lf 6789203556619568693296) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 116559910174766) (lf 1302683) (lf 1302683)) (node (lf 101717107859607) (lf 954863182198259764) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557378146326) (lf 1152999578522845198) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3482023) (lf 1071957873766400056) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 7822176175558769311768) (lf 1384489) (lf 1384489)) (node (lf 35738221977645) (lf 900825486644019264) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564909264) (lf 9445498667844487168036) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293511) (lf 9003083079038570184784) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 12482797626) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 86866519293982) (lf 15906218149) (lf 15906218149)) (node (lf 5302198343) (lf 1004407182319927344) (lf 5302198343) (lf 5302198343)) (node (lf 1941613) (lf 8560145025396877279270) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 109961363914776) (lf 10134659219) (lf 10134659219)) (node (lf 32439284441139) (lf 1008900880973856812) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 6494019600652427411464) (lf 131405532717199) (lf 131405532717199)) (node (lf 974903) (lf 1062946276330930224) (lf 974903) (lf 974903))) (node (node (lf 999886538786652302) (lf 113261912113206) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35737953558569) (lf 927851479636181044) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 6567806583544469602324) (lf 1777753) (lf 1777753)) (node (lf 3490079) (lf 9003074058645175894072) (lf 3490079) (lf 3490079))) (node (node (lf 57727112224777) (lf 819738698689445912) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576148511) (lf 1004392885984198664) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852597349) (lf 9002812838871671652388) (lf 7852597349) (lf 7852597349)) (lf 3473751))) (node (node (node (lf 9740061028098481635332) (lf 1597560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 34637770743823) (lf 7822257243650597011486) (lf 34637770743823) (lf 34637770743823)) (node (lf 57729259970569) (lf 1004407182856798264) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143362735) (lf 8781442906086034505770) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 3691192343) (lf 116558836432926) (lf 3691192343) (lf 3691192343)) (node (lf 29140480991253) (lf 954857687056285740) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573321) (lf 8560117987306438590472) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056379) (lf 7231952437086679138354) (lf 2056379) (lf 2056379))) (node (node (lf 29140078370853) (lf 12885884992) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288719529) (lf 7822257256844736544822) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564270233) (lf 7674674278363839266836) (lf 14564270233) (lf 14564270233)) (node (lf 3457321) (lf 1062977062656868412) (lf 3457321) (lf 3457321))) (node (node (lf 101716705222821) (lf 837753098675372056) (lf 101716705222821) (lf 101716705222821)) (node (lf 105015911309487) (lf 950352990869733412) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443547813) (lf 1153011673150750756) (lf 16443547813) (lf 16443547813)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 6420223629252828135454) (lf 102816082665643) (lf 102816082665643)) (node (lf 96718788228421268288241712) (lf 122606687060006) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121032745) (lf 9445795905419894161444) (lf 8121032745) (lf 8121032745))) (node (node (lf 1400971) (lf 107214597963828) (lf 1400971) (lf 1400971)) (node (lf 131404458746027) (lf 864783491727261736) (lf 131404458746027) (lf 131404458746027)) (node (lf 7181279307) (lf 1153037517043269712) (lf 7181279307) (lf 7181279307)) (node (lf 7047094321) (lf 7674728333653995716650) (lf 7047094321) (lf 7047094321))) (node (node (lf 101715094462601) (lf 109962706092076) (lf 101715094462601) (lf 101715094462601)) (node (lf 93694038668630720082395158) (lf 864786794020339758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 8707601871202370748430) (lf 134704738771093) (lf 134704738771093)) (node (lf 1056833) (lf 8781532982476628590642) (lf 1056833) (lf 1056833))) (node (node (lf 96218610196615) (lf 6862900447727854010392) (lf 96218610196615) (lf 96218610196615)) (node (lf 105015911211163) (lf 7600959380553625829434) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 8707610890496253411364) (lf 6241820749) (lf 6241820749)) (node (lf 3309885) (lf 9003074061943710777406) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1122437) (lf 13087473688) (lf 1122437) (lf 1122437)) (node (lf 33538393350181) (lf 774706005379743774) (lf 33538393350181) (lf 33538393350181)) (node (lf 1613893) (lf 1044951123436044330) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 8560090982201348735014) (lf 7181262891) (lf 7181262891))) (node (node (lf 96217938911367) (lf 113257751363651) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477613) (lf 864783495485456424) (lf 4362477613) (lf 4362477613)) (node (lf 12322920481182758551622) (lf 8707601867903835865096) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 66528306045013) (lf 7674647272159237783600) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671579283) (lf 12482723892) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322675) (lf 900822184887795764) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023641) (lf 6272631656766815633428) (lf 2023641) (lf 2023641)) (node (lf 3293449) (lf 8560145035292481929272) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241189) (lf 7379472332187444281368) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564735) (lf 1008916274136842312) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 7010555471708161441828) (lf 1892581) (lf 1892581)) (lf 3457353))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994347) (lf 86869472083998) (lf 34637904994347) (lf 34637904994347)) (node (lf 98531217785703672605851654) (lf 1044957720908464176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429720636300764741676) (lf 8560226090190170095654) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (node (lf 102266796662930) (lf 8264961094718503436332) (lf 102266796662930) (lf 102266796662930)) (node (lf 8781650092566125265038) (lf 8560054936911655288840) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306077753) (lf 8707718983484380266544) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191210140077751713934) (lf 105565599039546) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 66524279136297) (lf 113254932774964) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 6567833605142233874452) (lf 5973385241) (lf 5973385241)) (node (lf 3178789) (lf 1044939574134423612) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999369) (lf 83567984410648) (lf 57728185999369) (lf 57728185999369)) (node (lf 4228341791) (lf 1004403881100640264) (lf 4228341791) (lf 4228341791)) (node (lf 7315693605) (lf 7674674287159932289060) (lf 7315693605) (lf 7315693605)) (lf 3391835))) (node (node (node (lf 9740205152083657170948) (lf 107212584878104) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61027123585063) (lf 864777994974527518) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035271) (lf 1153044112502423608) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407076245678) (lf 8707664936990316838954) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10268893319) (lf 95668786282536) (lf 10268893319) (lf 10268893319)) (node (lf 33538930286613) (lf 900815587817979950) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159329751240) (lf 1044909887320457224) (lf 123159329751240) (lf 123159329751240)) (node (lf 17248985325) (lf 8781478939281100046386) (lf 17248985325) (lf 17248985325))) (node (node (lf 88255274414891845003001860) (lf 123158724870216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565532897448) (lf 864791192066850870) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007699) (lf 936830091722719252) (lf 1007699) (lf 1007699)) (node (lf 3326251) (lf 1071986461069115452) (lf 3326251) (lf 3326251))) (node (node (lf 128105521160357) (lf 837753101628162072) (lf 128105521160357) (lf 128105521160357)) (node (lf 864796144299327662) (lf 950357388916310052) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7047274567) (lf 8707718976887310499876) (lf 7047274567) (lf 7047274567)) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 837765199746654346) (lf 7084306415907579953182) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 141300197695665) (lf 1071979318001647654) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608430249) (lf 765703200144965670) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 13086851124) (lf 13624500363) (lf 13624500363)) (node (lf 131404458745999) (lf 1008898681950601256) (lf 131404458745999) (lf 131404458745999)) (node (lf 1053955576127045770) (lf 1071986467847127148) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380159482921353264) (lf 8707908131370195288106) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 828746454143238280) (lf 11543707692) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407757334) (lf 95665565302830) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109332) (lf 765690006005432334) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926620958785) (lf 9445777898717966041138) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 100617059360903) (lf 8264852997332330070040) (lf 100617059360903) (lf 100617059360903)) (node (lf 1126004372998078634) (lf 954865381221695546) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 6789167521225479897124) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 9003056050843736145988) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1220741) (lf 11543085091) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 7084333437505344225310) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377215173) (lf 1098994318964588586) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 8707691956389057855526) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 86871619387416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 927833887450169384) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858300615) (lf 6494001586253917896712) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724918087124272316468) (lf 7010591507102250238000) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12550627467) (lf 13825065012) (lf 12550627467) (lf 12550627467)) (node (lf 9076626847213796245654) (lf 1008908577555300404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 738671706776043540) (lf 1728663) (lf 1728663)) (node (lf 3277077) (lf 9445615772429915291704) (lf 3277077) (lf 3277077))) (node (node (lf 31338833174537) (lf 6715398552731947221016) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592315) (lf 8265096218100487585864) (lf 4362592315) (lf 4362592315)) (node (lf 1925351) (lf 9002803831672416895012) (lf 1925351) (lf 1925351)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 1597516) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 819741998700740638) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503843527) (lf 1098994319367241776) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 9003074048749571244070) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 95668115193886) (lf 10268876947) (lf 10268876947)) (node (lf 1089973376620322962) (lf 837764096744439852) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53331750412365) (lf 792708305234821128) (lf 53331750412365) (lf 53331750412365)) (node (lf 113643749955258445950812216) (lf 9445669811227397324848) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6510092313) (lf 116560715481146) (lf 6510092313) (lf 6510092313)) (node (lf 66524279119913) (lf 954876376337989684) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 6789203541226405904404) (lf 8120901705) (lf 8120901705)) (node (lf 3309861) (lf 1153025966801928252) (lf 3309861) (lf 3309861))) (node (node (lf 92919941079177) (lf 6863008534118911098904) (lf 92919941079177) (lf 92919941079177)) (node (lf 4228243487) (lf 1004396184921784334) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 9002839860469435924516) (lf 15906709733) (lf 15906709733)) (lf 3408225))) (node (node (node (lf 92919001325701) (lf 878304192522305566) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015240155307) (lf 7822320294045380313118) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912455598217) (lf 122609505796156) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976881) (lf 8560118005998136262698) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671546503) (lf 105564391079976) (lf 10671546503) (lf 10671546503)) (node (lf 64325255864341) (lf 6863008546213539004462) (lf 64325255864341) (lf 64325255864341)) (node (lf 1745107) (lf 7674701293364533772296) (lf 1745107) (lf 1745107)) (node (lf 17181868268) (lf 882803388063383602) (lf 17181868268) (lf 17181868268))) (node (node (lf 125355869667493) (lf 15033172044) (lf 125355869667493) (lf 125355869667493)) (node (lf 105565532782744) (lf 1008906378532192310) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827019) (lf 8560145015501272629268) (lf 1827019) (lf 1827019)) (node (lf 3391797) (lf 1153052355081388092) (lf 3391797) (lf 3391797))) (node (node (lf 128104984289417) (lf 900803493458673688) (lf 128104984289417) (lf 128104984289417)) (node (lf 860289795624386718) (lf 122606552842276) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16040927463) (lf 9445615761434799013924) (lf 16040927463) (lf 16040927463)) (lf 3375473))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 90117) (lf 90117)) (node (lf 8560118009301034123400) (lf 1008889885857775640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4362592305) (lf 1062965521542905892) (lf 4362592305) (lf 4362592305)) (node (lf 16040911015) (lf 9445669804630327558180) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 1008913529518686238) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221927) (lf 927828392710619166) (lf 131403519221927) (lf 131403519221927)) (node (lf 7969930299079227113608) (lf 140751649374268) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449747505) (lf 1044928579018129450) (lf 7449747505) (lf 7449747505))) (node (node (lf 1677893641) (lf 123156577386536) (lf 1677893641) (lf 1677893641)) (node (lf 93091568007182266614972436) (lf 7084387489496965791790) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327403610181) (lf 8560172030501967134728) (lf 64327403610181) (lf 64327403610181)) (node (lf 1720445434319454270) (lf 1098976173398392882) (lf 1720445434319454270) (lf 1720445434319454270))) (node (node (lf 30239724216359) (lf 123159530176596) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064487963) (lf 954863184614424630) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728667) (lf 9445777882225291624468) (lf 1728667) (lf 1728667)) (node (lf 3522871) (lf 8781532989073698357310) (lf 3522871) (lf 3522871)))) (node (node (node (lf 873778601320824964) (lf 3383707) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1417261) (lf 774706000816341022) (lf 1417261) (lf 1417261)) (node (lf 140750441873584) (lf 116009885728810) (lf 140750441873584) (lf 140750441873584)) (node (lf 1049465172316979368) (lf 792724797909237798) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43432789794827) (lf 1008913531397734458) (lf 43432789794827) (lf 43432789794827)) (node (lf 1450033) (lf 7379535391378320605224) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 6272631650169745866760) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662515) (lf 9445795908718429044778) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850651272) (lf 109962840309806) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015777091751) (lf 900819985864507444) (lf 105015777091751) (lf 105015777091751)) (node (lf 974919) (lf 8707691943194918322190) (lf 974919) (lf 974919)) (node (lf 3293443) (lf 855785088431390776) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583082487942) (lf 7379454317788934766616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 35738222026805) (lf 8265096210403906191418) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709958062288) (lf 8707628904894762926116) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227973) (lf 9003056057440805912656) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 1597492) (lf 13221798021) (lf 13221798021)) (node (lf 11879686309) (lf 837756396002246686) (lf 11879686309) (lf 11879686309)) (node (lf 8412670170696942895236) (lf 116010288382000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846250155) (lf 1098969576328626214) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842271574514024582) (lf 100065759117336) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105564995961000) (lf 837764092583641132) (lf 105564995961000) (lf 105564995961000)) (node (lf 131405666967695) (lf 8560036922513145774088) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023543) (lf 9445561724836340236336) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 105565330604086) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 31339772813353) (lf 1008911876090232884) (lf 31339772813353) (lf 31339772813353)) (node (lf 1630359) (lf 9445471637450629873684) (lf 1630359) (lf 1630359)) (node (lf 3522841) (lf 8707908139066776682552) (lf 3522841) (lf 3522841))) (node (node (lf 57727649128485) (lf 7822203197156533583896) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592303) (lf 954876378753957966) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 7674647265562168016932) (lf 1990851) (lf 1990851)) (lf 3539285))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (node (lf 34637770743847) (lf 7379535385880762466334) (lf 34637770743847) (lf 34637770743847)) (node (lf 40136939708425) (lf 1099000916571226162) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 7010555475006696325162) (lf 7449731119) (lf 7449731119))) (node (node (lf 954846693886673028) (lf 109961766567966) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538661834789) (lf 94566053675052) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 8560090965708674318344) (lf 5436448841) (lf 5436448841)) (node (lf 1007675) (lf 9445804919216218685488) (lf 1007675) (lf 1007675))) (node (node (lf 352291) (lf 113262583201856) (lf 352291) (lf 352291)) (node (lf 94298575369917379513745432) (lf 123153356161076) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564368537) (lf 9002812830075578630164) (lf 14564368537) (lf 14564368537)) (node (lf 3260711) (lf 1071971067906097212) (lf 3260711) (lf 3260711))) (node (node (lf 101716168335497) (lf 8264961083723387158552) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691372719) (lf 1071979316391034894) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906676933) (lf 1062939679261163556) (lf 15906676933) (lf 15906676933)) (lf 3195235)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 90068884532267570048622626) (lf 8265096191712208519192) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362575921) (lf 950356289538883622) (lf 4362575921) (lf 4362575921)) (node (lf 8121032807) (lf 9445777891021384646692) (lf 8121032807) (lf 8121032807))) (node (node (lf 2885804043) (lf 107213926858796) (lf 2885804043) (lf 2885804043)) (node (lf 105015105904807) (lf 7084333443002902364200) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262142083443753096) (lf 1071972722542493758) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315529777) (lf 7674701312056231444522) (lf 7315529777) (lf 7315529777))) (node (node (lf 84628054252196339615170568) (lf 100067101294636) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772796967) (lf 8264979110216524578862) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 6272631653468280750094) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8658034785) (lf 8707718984583891894322) (lf 8658034785) (lf 8658034785))) (node (node (lf 88859811120682653817520134) (lf 6420178589958019465240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 94905178124558541550665754) (lf 7600923351756606799930) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021966727823514) (lf 747687702123823140) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3195197) (lf 8781695118660283990078) (lf 3195197) (lf 3195197)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898341) (lf 7600833264370896437278) (lf 33538124898341) (lf 33538124898341)) (node (lf 1614019) (lf 950367284923760682) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 801731997163995174) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911371) (lf 13087211596) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719401) (lf 864783492532666408) (lf 3288719401) (lf 3288719401)) (node (lf 12249124504285802504260) (lf 738665109706276872) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 66528306159701) (lf 801737494722134064) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269907) (lf 123156980039726) (lf 1269907) (lf 1269907)) (node (lf 135802102669479) (lf 1008906378532012084) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777875) (lf 8560145012202737745934) (lf 1777875) (lf 1777875)) (node (lf 3514795) (lf 1098979471933276216) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 8264898033328603856920) (lf 26940786663461) (lf 26940786663461)) (node (lf 11658630518499585720364) (lf 927847084408291392) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 843877) (lf 6567833613938326896676) (lf 843877) (lf 843877)) (node (lf 3342663) (lf 9445804936808404729936) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 13087752250) (lf 2617368583) (lf 2617368583)) (node (lf 1062946280693907620) (lf 927828389891833886) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6912811079) (lf 950367285326413872) (lf 6912811079) (lf 6912811079)) (node (lf 7315742797) (lf 8707718977986822127654) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013707411) (lf 10201169944) (lf 12013707411) (lf 12013707411)) (node (lf 92484965266054652776169490) (lf 94566053478444) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297862) (lf 6789167505832317108232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880247) (lf 1098975073886765104) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552459926) (lf 116560447045686) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953558553) (lf 954873077803057204) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 6789167512429386874900) (lf 6510288981) (lf 6510288981)) (node (lf 3522847) (lf 9445831945212029468728) (lf 3522847) (lf 3522847))) (node (node (lf 31339370061833) (lf 837753097467363352) (lf 31339370061833) (lf 31339370061833)) (node (lf 4228341815) (lf 950352988990685192) (lf 4228341815) (lf 4228341815)) (node (lf 7047258181) (lf 9445534696641506197540) (lf 7047258181) (lf 7047258181)) (lf 3490135))) (node (node (node (lf 9740205152082650513412) (lf 878288798956634136) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61027123585067) (lf 8264979101420431556638) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135754527527676485877828) (lf 950373882933149752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407344877774) (lf 9002803834970951778346) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3691241495) (lf 123155906297886) (lf 3691241495) (lf 3691241495)) (node (lf 64324987412517) (lf 1008900882584829996) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329751240) (lf 8707691939896383438856) (lf 123159329751240) (lf 123159329751240)) (node (lf 17249034485) (lf 7674674294856513683506) (lf 17249034485) (lf 17249034485))) (node (node (lf 88253503491431971867082756) (lf 13422395464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288719513) (lf 8264979114614571089974) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 8707691946493453205524) (lf 761939) (lf 761939)) (node (lf 3162411) (lf 1071984262045827132) (lf 3162411) (lf 3162411))) (node (node (lf 97318121808009) (lf 7600896311467144855576) (lf 97318121808009) (lf 97318121808009)) (node (lf 105015911309471) (lf 1004396186398179364) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369543845) (lf 7231979450987862016036) (lf 15369543845) (lf 15369543845)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 756691602306826270) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115691389105) (lf 950363986120392742) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047028777) (lf 9003083054849314373668) (lf 7047028777) (lf 7047028777))) (node (node (lf 1663115) (lf 107214866432052) (lf 1663115) (lf 1663115)) (node (lf 105015105872015) (lf 900812289283096616) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167996939) (lf 1062977069569114216) (lf 5167996939) (lf 5167996939)) (node (lf 8657707057) (lf 8707800044979138199594) (lf 8657707057) (lf 8657707057))) (node (node (lf 101715094446217) (lf 11543347244) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407855654) (lf 7822320302841473335342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 747675607495917582) (lf 134704470204565) (lf 134704470204565)) (node (lf 8657838145) (lf 9002947954557074407474) (lf 8657838145) (lf 8657838145))) (node (node (lf 100616656707719) (lf 7379409281792660979736) (lf 100616656707719) (lf 100616656707719)) (node (lf 138001528610987) (lf 7822320309438543102010) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843423) (lf 8781397866791225835556) (lf 1843423) (lf 1843423)) (node (lf 3277119) (lf 9003083069142965534782) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 783713200071098398) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412161093) (lf 1062965521945559082) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261412394) (lf 9002812839971183280166) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 113810124955783) (lf 1008922877850550356) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477609) (lf 900812289551695912) (lf 4362477609) (lf 4362477609)) (node (lf 12322920481182758551566) (lf 8781388844198808289288) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 66528306044981) (lf 9002812845468741419056) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10671579275) (lf 12885426228) (lf 10671579275) (lf 10671579275)) (node (lf 7010591510958326464662) (lf 102259682132020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 6493992585651732906004) (lf 1777815) (lf 1777815)) (node (lf 3260687) (lf 8707718987882426777656) (lf 3260687) (lf 3260687))) (node (node (lf 31339370061863) (lf 774702703892070424) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356244535) (lf 109959216463944) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 8560081973902582349860) (lf 1925349) (lf 1925349)) (lf 3375437))) (node (node (node (lf 10134560903) (lf 13422362691) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349391) (lf 6863008537417445982238) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893181639) (lf 1062965522348212272) (lf 13893181639) (lf 13893181639)) (node (lf 15906726061) (lf 9445669805729839185958) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801155093) (lf 10201530392) (lf 46732801155093) (lf 46732801155093)) (node (lf 133053390700723) (lf 819749698234925100) (lf 133053390700723) (lf 133053390700723)) (node (lf 8781650092016033906830) (lf 8707628889501600137224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621024313) (lf 9002866888664269963312) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 4362330137) (lf 109963645616186) (lf 4362330137) (lf 4362330137)) (node (lf 66524279136281) (lf 116553870311476) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 6789194534027151147028) (lf 6510288969) (lf 6510288969)) (node (lf 3195173) (lf 1062953972912341052) (lf 3195173) (lf 3195173))) (node (node (lf 89464347826477860678582280) (lf 954846689523826712) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 34638307647519) (lf 950349690858405902) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852564549) (lf 8560118002699601379364) (lf 7852564549) (lf 7852564549)) (lf 3490139))) (node (node (node (lf 92919001325703) (lf 1008913529116033048) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049777679) (lf 7600923336363444011038) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 116011227922492) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976937) (lf 9445534699940041080874) (lf 7449976937) (lf 7449976937))) (node (node (lf 12282175639) (lf 11274715176) (lf 12282175639) (lf 12282175639)) (node (lf 64325524332597) (lf 927837185984856110) (lf 64325524332597) (lf 64325524332597)) (node (lf 15034097864) (lf 1062924286098374664) (lf 15034097864) (lf 15034097864)) (node (lf 17181917428) (lf 9002839868166017318962) (lf 17181917428) (lf 17181917428))) (node (node (lf 88255274414894044026257412) (lf 13422755912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105565532897432) (lf 7822320307239519846454) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007691) (lf 1044916484390223892) (lf 1007691) (lf 1007691)) (node (lf 3211569) (lf 1099008059235991612) (lf 3211569) (lf 3211569))) (node (node (lf 128104447385737) (lf 864774696439644184) (lf 128104447385737) (lf 128104447385737)) (node (lf 864796144299327646) (lf 1004400584444756004) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047274535) (lf 8781505953182282924068) (lf 7047274535) (lf 7047274535)) (lf 3457387)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 1053944579064430763) (lf 7379454321087469649950) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 106115624272048) (lf 950356289807319082) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108474212521) (lf 7010528451209908797478) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1417355) (lf 116561319460916) (lf 1417355) (lf 1417355)) (node (lf 7010555477762724118670) (lf 92367030222888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388921925) (lf 6272559592575707807752) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380159482652917808) (lf 9003056036550084984874) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 972861642219094152) (lf 11677368366) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015777091763) (lf 8265096203806836424750) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098995421161226388) (lf 8707628892800135020558) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8657838145) (lf 9003074055346641010738) (lf 8657838145) (lf 8657838145))) (node (node (lf 127005875364007) (lf 711652312061558808) (lf 127005875364007) (lf 127005875364007)) (node (lf 1126004372998078618) (lf 1008908577555447866) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838173) (lf 765702100633337892) (lf 8657838173) (lf 8657838173)) (node (lf 3522881) (lf 9445777908613570691140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1351813) (lf 11543273516) (lf 1351813) (lf 1351813)) (node (lf 11879686315) (lf 7600842271570151194654) (lf 11879686315) (lf 11879686315)) (node (lf 117111478853765) (lf 1153037514493132842) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 855775192826740774) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394254614662) (lf 92369177608216) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751783081) (lf 927833890268758056) (lf 106114751783081) (lf 106114751783081)) (node (lf 131405666967755) (lf 6567788562548890320904) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724904574675183108148) (lf 7674674293757002055728) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269909) (lf 14227767348) (lf 1269909) (lf 1269909)) (node (lf 9076653869361651826838) (lf 102262634922036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 7010501419716539875348) (lf 1827015) (lf 1827015)) (node (lf 3293461) (lf 8560226100085774745656) (lf 3293461) (lf 3293461))) (node (node (lf 57728185999399) (lf 6862972505321892069400) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356211759) (lf 1008916275747618888) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 9445525689442251440164) (lf 1990887) (lf 1990887)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 13825065027) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 7822239229252087496734) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893165191) (lf 950360688390766642) (lf 13893165191) (lf 13893165191)) (node (lf 909419) (lf 9445804913718660546598) (lf 909419) (lf 909419))) (node (node (lf 14295408787) (lf 10603626526) (lf 14295408787) (lf 14295408787)) (node (lf 33538930286643) (lf 900814488574951468) (lf 33538930286643) (lf 33538930286643)) (node (lf 5436465229) (lf 8560081958509419560968) (lf 5436465229) (lf 5436465229)) (node (lf 113643491687329514818043960) (lf 8707908134668730171440) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 158336117375006) (lf 123157785346106) (lf 158336117375006) (lf 158336117375006)) (node (lf 66524279119897) (lf 1008919572671742004) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973286937) (lf 801722101559345172) (lf 5973286937) (lf 5973286937)) (node (lf 3326245) (lf 936856480001851452) (lf 3326245) (lf 3326245))) (node (node (lf 128104447402149) (lf 7084369463003828371480) (lf 128104447402149) (lf 128104447402149)) (node (lf 96111964126363120197550110) (lf 1004399483456716814) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16443580645) (lf 9445561718239270469668) (lf 16443580645) (lf 16443580645)) (lf 3440993))) (node (node (node (lf 110511187370117) (lf 878307491057238046) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524510351) (lf 900806794946347038) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 129756532932668) (lf 128106595131529) (lf 128106595131529)) (node (lf 8657952873) (lf 8707691958588081111082) (lf 8657952873) (lf 8657952873))) (node (node (lf 12282224791) (lf 109962437656616) (lf 12282224791) (lf 12282224791)) (node (lf 33538661720085) (lf 7379517380278345973806) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 8560145008904202862600) (lf 1728707) (lf 1728707)) (node (lf 8657952831) (lf 936846584397135922) (lf 8657952831) (lf 8657952831))) (node (node (lf 1026915284316102788) (lf 983116) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1531963) (lf 100063611813942) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 9002866873271107174420) (lf 2056415) (lf 2056415)) (node (lf 3359031) (lf 1153055653616320572) (lf 3359031) (lf 3359031))) (node (node (lf 128105521160329) (lf 7822320290746845429784) (lf 128105521160329) (lf 128105521160329)) (node (lf 1581121) (lf 950363985986175012) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 8560226089090658467876) (lf 16577798375) (lf 16577798375)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 155653) (lf 155653)) (node (lf 8560118009301034107016) (lf 83570937397272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738222010417) (lf 1062972118612672548) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781927) (lf 8707908128071660404772) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812294652502150) (lf 107212987891742) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015240155279) (lf 954849990474891294) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560226109437932765320) (lf 140752454680636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8657936489) (lf 1062942977796046890) (lf 8657936489) (lf 8657936489))) (node (node (lf 3825410069) (lf 11275272232) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593222676) (lf 7379535394676855488558) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 8781695088973470040072) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720442135784570942) (lf 1153019369732145202) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 88858040197222780681601030) (lf 14228062292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 67624059232307) (lf 1008906380142968886) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056395) (lf 6272640672762163413028) (lf 2056395) (lf 2056395)) (node (lf 3178809) (lf 8560226103384309628990) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 6862963501421172195358) (lf 26941055131685) (lf 26941055131685)) (node (lf 565315) (lf 122606955495466) (lf 565315) (lf 565315)) (node (lf 128108541313192) (lf 8560081975002093977638) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 43433863667727) (lf 109964249628744) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622125) (lf 8264979106917989695528) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249052440094493458500) (lf 6493992579054663139336) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16577880243) (lf 9445804915917683802154) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 11677564974) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 100060658843700) (lf 105015777091735) (lf 105015777091735)) (node (lf 581655) (lf 855761998687207438) (lf 581655) (lf 581655)) (node (lf 3318163) (lf 1044936275599523896) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981128999046) (lf 756688305382555672) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738222026797) (lf 954865383637680186) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668568) (lf 8781415881189735350308) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293509) (lf 9445777915210640457808) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 864777994169122846) (lf 130304007577765) (lf 130304007577765)) (node (lf 1026937276495052932) (lf 122607358148656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 1153012772662378534) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 102264782405656) (lf 3422724115) (lf 3422724115)) (node (lf 105564995944616) (lf 900814488306352172) (lf 105564995944616) (lf 105564995944616)) (node (lf 131405532717255) (lf 8707610875103090622472) (lf 131405532717255) (lf 131405532717255)) (node (lf 991351) (lf 855780690384879664) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 109963377180726) (lf 105014032031887) (lf 105014032031887)) (node (lf 31339772813337) (lf 105561169854516) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023575) (lf 7010510426915794632724) (lf 2023575) (lf 2023575)) (node (lf 3359007) (lf 9003056044246666379320) (lf 3359007) (lf 3359007))) (node (node (lf 31338833158153) (lf 8264925054926368129048) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592287) (lf 1008919574282502222) (lf 4362592287) (lf 4362592287)) (node (lf 1089999768121016514) (lf 8560090981101837107236) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 15033983072) (lf 40133852209157) (lf 40133852209157)) (node (lf 25841409253391) (lf 837756397210255390) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259986953) (lf 116010825252920) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 8560081977201117233194) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 10603823134) (lf 1237015) (lf 1237015)) (node (lf 33538661834773) (lf 8265069181109560524844) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510223437) (lf 9002812823478508863496) (lf 6510223437) (lf 6510223437)) (node (lf 2056435) (lf 828760191998033970) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 116561118134336) (lf 417827) (lf 417827)) (node (lf 94300641436780481776877608) (lf 7084387493895012302902) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15101272265) (lf 9445534687845413175316) (lf 15101272265) (lf 15101272265)) (node (lf 3309863) (lf 1098992666072973372) (lf 3309863) (lf 3309863))) (node (node (lf 128105521160359) (lf 819738703118647320) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691372703) (lf 950352989795991572) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676901) (lf 1071946878650122276) (lf 15906676901) (lf 15906676901)) (lf 3309923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 954846691940007960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8657575997) (lf 1004399485067329574) (lf 8657575997) (lf 8657575997)) (node (lf 8121032805) (lf 8781713118765142343716) (lf 8121032805) (lf 8121032805))) (node (node (lf 1171595) (lf 900827139401121836) (lf 1171595) (lf 1171595)) (node (lf 96218744414351) (lf 7822203205952626606120) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 1071979319612260414) (lf 1663051) (lf 1663051)) (node (lf 8657903697) (lf 8560145027595900534826) (lf 8657903697) (lf 8657903697))) (node (node (lf 84122774184073) (lf 102266124582956) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638441930791) (lf 837765196256067630) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974708232082422267924) (lf 6567779558648170446862) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8658034753) (lf 8781505960878864318514) (lf 8658034753) (lf 8658034753))) (node (node (lf 88859811120685952352403462) (lf 711652307498156056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 94905178124557991190806554) (lf 7822284280641524072506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321749) (lf 7010510435711887654948) (lf 6510321749) (lf 6510321749)) (node (lf 3244349) (lf 9003056047545201262654) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 7822194193255813709854) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630403) (lf 950373881993625642) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 7010564480006927826982) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 1008919579315667022) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362477615) (lf 7600923341861002149928) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 7010501413119470108680) (lf 1695823) (lf 1695823)) (node (lf 66528306159669) (lf 7010564485504485965872) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1269899) (lf 11677925422) (lf 1269899) (lf 1269899)) (node (lf 105015642841255) (lf 100063611633716) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 9445669792535699652622) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 1153022668267028536) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 774702702281457688) (lf 31338833174565) (lf 31338833174565)) (node (lf 1423172670715281452) (lf 1008911877701107776) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 876647) (lf 6789194542823244169252) (lf 876647) (lf 876647)) (node (lf 3408201) (lf 9445831958406169002064) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4764852231) (lf 12885426211) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 954849988058710046) (lf 1433647) (lf 1433647)) (node (lf 4899528711) (lf 1004410480854859824) (lf 4899528711) (lf 4899528711)) (node (lf 7315693645) (lf 8781505954281794551846) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 113259898847256) (lf 12013723795) (lf 12013723795)) (node (lf 133603213631667) (lf 6863008545114027376684) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 765686707470549000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577781943) (lf 1153018270220517424) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459918) (lf 123157516910646) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 66524816023607) (lf 1008916274136809524) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 765693304540315668) (lf 5973385289) (lf 5973385289)) (node (lf 3277089) (lf 882809985133166652) (lf 3277089) (lf 3277089))) (node (node (lf 57728186064937) (lf 864774695634239512) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638576082975) (lf 950356287525617672) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258149) (lf 828752495416639524) (lf 7047258149) (lf 7047258149)) (lf 3539287))) (node (node (node (lf 79791760605869319544422404) (lf 107212584681496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049810447) (lf 837756400163045406) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485877768) (lf 1044957721445335096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131407344877742) (lf 9445525692740786323498) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268893331) (lf 10604183582) (lf 10268893331) (lf 10268893331)) (node (lf 64324987412501) (lf 819750793317351470) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027440328) (lf 9445561702846107680776) (lf 14027440328) (lf 14027440328)) (node (lf 17249034477) (lf 8560118010396182773810) (lf 17249034477) (lf 17249034477))) (node (node (lf 88255274414894044227608610) (lf 113263120072776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 101717107875993) (lf 837769594302578742) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 9002839851673342902292) (lf 761931) (lf 761931)) (node (lf 3195179) (lf 1099005860212703292) (lf 3195179) (lf 3195179))) (node (node (lf 128104984289445) (lf 7822257240352062128152) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911243935) (lf 950356289404665892) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041038983332) (lf 7674701308757696561188) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 6715371534432717832222) (lf 129205167038635) (lf 129205167038635)) (node (lf 141300197744825) (lf 1004407181648838694) (lf 141300197744825) (lf 141300197744825)) (node (lf 66527500509225) (lf 9445831934216913190948) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 107215269134388) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 92364077432872) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772278987) (lf 1071984268823871592) (lf 15772278987) (lf 15772278987)) (node (lf 13577380159482921549904) (lf 9002947950159027896362) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 119309428007061) (lf 113261241024556) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855638) (lf 8265042160611307880494) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109380) (lf 8707610878401625505806) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8658034785) (lf 9445669812326908952626) (lf 8658034785) (lf 8658034785))) (node (node (lf 127005875314855) (lf 711652309108768792) (lf 127005875314855) (lf 127005875314855)) (node (lf 138001260109995) (lf 8265042167208377647162) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 6494019616045590200356) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 9445804926912800079934) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (node (lf 59927477755949) (lf 6715398556030482104350) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926681079912863791333380) (lf 1071972721200316458) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 828753594928267302) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198697607) (lf 116561319755860) (lf 113811198697607) (lf 113811198697607)) (node (lf 11215908654132681343016) (lf 7822320299542938452008) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12322920481182758518798) (lf 9002749773083725561864) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 66528305913909) (lf 9445534703238575964208) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12550660251) (lf 13422362676) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651925158) (lf 927843783054671924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 6567779561946705330196) (lf 1728711) (lf 1728711)) (node (lf 3293455) (lf 9002866893062316474424) (lf 3293455) (lf 3293455))) (node (node (lf 26940786663433) (lf 774702706844860440) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356244527) (lf 8265069196502723313736) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990885) (lf 8707655926492527198244) (lf 1990885) (lf 1990885)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060971) (lf 7084369466302363254814) (lf 61026184060971) (lf 61026184060971)) (node (lf 15503794375) (lf 1062972119417978928) (lf 15503794375) (lf 15503794375)) (node (lf 15906676909) (lf 8707908129171172032550) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981059645083369476) (lf 92369580261406) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 133053122240658) (lf 7379535393577343860780) (lf 133053122240658) (lf 133053122240658)) (node (lf 1712209) (lf 9445498652451324379144) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950943320) (lf 8560226095687728234544) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6509813785) (lf 12482871354) (lf 6509813785) (lf 6509813785)) (node (lf 35737953542169) (lf 123151745384500) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120967257) (lf 792714902304587796) (lf 8120967257) (lf 8120967257)) (node (lf 3227941) (lf 1071961172301299772) (lf 3227941) (lf 3227941))) (node (node (lf 97318121824421) (lf 1008889885857579032) (lf 97318121824421) (lf 97318121824421)) (node (lf 4228309039) (lf 1004393985898496014) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 8707691955289546227748) (lf 7852564517) (lf 7852564517)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 107212585238552) (lf 110511187370119) (lf 110511187370119)) (node (lf 61027123585039) (lf 7822284265248361283614) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595147913) (lf 122608297689148) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657952877) (lf 828755793951522858) (lf 8657952877) (lf 8657952877))) (node (node (lf 10671546515) (lf 100066832859176) (lf 10671546515) (lf 10671546515)) (node (lf 31339638464533) (lf 1008901980485484590) (lf 31339638464533) (lf 31339638464533)) (node (lf 696403) (lf 1098953083654209544) (lf 696403) (lf 696403)) (node (lf 17181917420) (lf 9445561725935851864114) (lf 17181917420) (lf 17181917420))) (node (node (lf 125905692598437) (lf 13825065036) (lf 125905692598437) (lf 125905692598437)) (node (lf 101717040758936) (lf 8265042165009354391606) (lf 101717040758936) (lf 101717040758936)) (node (lf 1007643) (lf 1098959680723976212) (lf 1007643) (lf 1007643)) (node (lf 3162419) (lf 1153051255569743932) (lf 3162419) (lf 3162419))) (node (node (lf 101716705222793) (lf 8265006119719660945432) (lf 101716705222793) (lf 101716705222793)) (node (lf 864796144299262110) (lf 1004403882979688484) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7449927719) (lf 9002866882067200196644) (lf 7449927719) (lf 7449927719)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 1053937981860438154) (lf 756691603917439006) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1153027620231119024) (lf 1004399485335765034) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108541542600) (lf 8707628905994274553894) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1417349) (lf 123158389325876) (lf 1417349) (lf 1417349)) (node (lf 8781505959783715651750) (lf 6863008542915004121128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 666607515668217864) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679219) (lf 9445777894319919530026) (lf 7852679219) (lf 7852679219))) (node (node (lf 972878684850667668) (lf 100067235512366) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107957927) (lf 1008901982096457774) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 792711603769704462) (lf 729159) (lf 729159)) (node (lf 17248821441) (lf 9003083062545895768114) (lf 17248821441) (lf 17248821441))) (node (node (lf 127005875298439) (lf 6420223625954293252120) (lf 127005875298439) (lf 127005875298439)) (node (lf 1126004372998013082) (lf 102262635069498) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8657838169) (lf 7010528450110397169700) (lf 8657838169) (lf 8657838169)) (node (lf 3547567) (lf 9445831951809099235396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 13087637548) (lf 1613957) (lf 1613957)) (node (lf 130304007577771) (lf 8264925058224903012382) (lf 130304007577771) (lf 130304007577771)) (node (lf 1026937276696404162) (lf 950357389721616432) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846282987) (lf 1044926379994873894) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837190347636870) (lf 94568200896536) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106114751766697) (lf 8265096200508301541416) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858300559) (lf 6789149491433807593480) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662549) (lf 8560118009296671146032) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261716) (lf 15033172020) (lf 1261716) (lf 1261716)) (node (lf 9076653868811560468630) (lf 900825483422728244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 7674584206371291693076) (lf 2023647) (lf 2023647)) (node (lf 3375385) (lf 8707800052675719594040) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241161) (lf 7084333434206809341976) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356211743) (lf 1008919572671742028) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 6789203550022498926628) (lf 1892547) (lf 1892547)) (lf 3375445))) (node (node (node (lf 11208417415) (lf 13826023502) (lf 11208417415) (lf 11208417415)) (node (lf 34637904994319) (lf 8264961087021922041886) (lf 34637904994319) (lf 34637904994319)) (node (lf 15503777927) (lf 1004403883919212594) (lf 15503777927) (lf 15503777927)) (node (lf 909415) (lf 6567833617236861780010) (lf 909415) (lf 909415))) (node (node (lf 10268876933) (lf 100066161770526) (lf 10268876933) (lf 10268876933)) (node (lf 31339638579237) (lf 8265042159511796252716) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465225) (lf 8707655911099364409352) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445145505848) (lf 9003056039848619868208) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 158336117375000) (lf 12483231802) (lf 158336117375000) (lf 158336117375000)) (node (lf 66524816023593) (lf 113257751363636) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901657) (lf 7010564470111323176980) (lf 8120901657) (lf 8120901657)) (node (lf 3162407) (lf 1153029265336860732) (lf 3162407) (lf 3162407))) (node (node (lf 101716705222823) (lf 7379517368183718068248) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691405495) (lf 950363984509779982) (lf 106115691405495) (lf 106115691405495)) (node (lf 15638241477) (lf 855774093315112996) (lf 15638241477) (lf 15638241477)) (lf 3473761))) (node (node (node (lf 110512261243017) (lf 900827138461597726) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221931) (lf 954849988058906654) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668971721) (lf 129757338239036) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944145) (lf 9445561721537805353002) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282159239) (lf 11274911784) (lf 12282159239) (lf 12282159239)) (node (lf 64325524299813) (lf 7822239238048180518958) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990867) (lf 8707718961494147710984) (lf 1990867) (lf 1990867)) (node (lf 1720445434587955310) (lf 1044932977064640562) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 125355601207428) (lf 116562057658446) (lf 125355601207428) (lf 125355601207428)) (node (lf 34638710399027) (lf 7822347328837284118582) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826971) (lf 8560172037099036901396) (lf 1826971) (lf 1826971)) (node (lf 3408183) (lf 7674728344649111994430) (lf 3408183) (lf 3408183))) (node (node (lf 6789194545579406164104) (lf 8265042148516679974936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356260921) (lf 950373881590972452) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257863) (lf 8707800041680603316260) (lf 15638257863) (lf 15638257863)) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (node (lf 32438747504683) (lf 7822347312344609701912) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362575929) (lf 1099000915631702052) (lf 4362575929) (lf 4362575929)) (node (lf 15503777959) (lf 8781695104366632828964) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812294652502148) (lf 878301994170105896) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458762415) (lf 6715398561528040243240) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262138234951729288) (lf 1044951124778221630) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315726417) (lf 1098971775351881770) (lf 7315726417) (lf 7315726417))) (node (node (lf 31337759285257) (lf 95669054717996) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 837765193303277614) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9445777875628221857800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105473) (lf 7674701316454277955634) (lf 2105473) (lf 2105473))) (node (node (lf 88859811120685952419553314) (lf 15033368672) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576115755) (lf 7379562422871689527354) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 6494001601647080685604) (lf 1663131) (lf 1663131)) (node (lf 3277113) (lf 8707800055974254477374) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350187) (lf 7379472335485979164702) (lf 33538393350187) (lf 33538393350187)) (node (lf 581699) (lf 950363986388828202) (lf 581699) (lf 581699)) (node (lf 128108407095464) (lf 8707655927592038826022) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9961448981879698046982) (lf 1008916280780783688) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3288719405) (lf 837761897721184296) (lf 3288719405) (lf 3288719405)) (node (lf 12249124497688531386436) (lf 6567779555349635563528) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16846315699) (lf 9445831937515448074282) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959676955) (lf 113261375242286) (lf 3959676955) (lf 3959676955)) (node (lf 135802505339063) (lf 927841584031383604) (lf 135802505339063) (lf 135802505339063)) (node (lf 974871) (lf 1062927584633257998) (lf 974871) (lf 974871)) (node (lf 3350935) (lf 1062950674377441336) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652230) (lf 7600815246673852039192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 33539064504365) (lf 1008908579166224442) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589668560) (lf 9002776810074652622884) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342661) (lf 9003074071839315427408) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 13087719478) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 900806791724957726) (lf 15906250925) (lf 15906250925)) (node (lf 1630279) (lf 950363986791481392) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 7231979452087373643814) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82814444134824463330082835) (lf 105563317338136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 94563100688428) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 8781397851398063046664) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 1044931877553012784) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014031999119) (lf 12214435894) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524279136309) (lf 109956263641140) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002143725928598) (lf 6494019607249497178132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3473695) (lf 9445777902016500924472) (lf 3473695) (lf 3473695))) (node (node (lf 57728185999397) (lf 783709906099617816) (lf 57728185999397) (lf 57728185999397)) (node (lf 34638576148527) (lf 1008922872817385556) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 8781451909986754379812) (lf 1876069) (lf 1876069)) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 983107) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810471) (lf 7600896314765679738910) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120437257) (lf 950363987328352312) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411798191) (lf 8707655929791062081578) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 2080579607) (lf 113260301500446) (lf 2080579607) (lf 2080579607)) (node (lf 64325524299827) (lf 8265096202707324796972) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510223433) (lf 828737102253850632) (lf 6510223433) (lf 6510223433)) (node (lf 2056427) (lf 7010591508201761865778) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 94300641436780481642561560) (lf 7600896327959819272246) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 15101272217) (lf 828743699323617300) (lf 15101272217) (lf 15101272217)) (node (lf 3326247) (lf 1153035862406725692) (lf 3326247) (lf 3326247))) (node (node (lf 128104447402121) (lf 7379535382582227583000) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691307167) (lf 1004393987374891044) (lf 106115691307167) (lf 106115691307167)) (node (lf 16443547845) (lf 1098968476816998436) (lf 16443547845) (lf 16443547845)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 1008889887468552216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362543153) (lf 1004403883113906214) (lf 4362543153) (lf 4362543153)) (node (lf 8121032777) (lf 9003074047650059616292) (lf 8121032777) (lf 8121032777))) (node (node (lf 1269899) (lf 927848737165393964) (lf 1269899) (lf 1269899)) (node (lf 105015105904783) (lf 819747494782468136) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302231115) (lf 1153029265336983620) (lf 5302231115) (lf 5302231115)) (node (lf 8657903665) (lf 8707718980185845383210) (lf 8657903665) (lf 8657903665))) (node (node (lf 101715094462613) (lf 105564659515436) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307680295) (lf 8265006131814288850990) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 738668408241160206) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056865) (lf 9002866889763781591090) (lf 1056865) (lf 1056865))) (node (node (lf 100617059377319) (lf 6715326495137909162008) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911276715) (lf 8265006138411358617658) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 8560036937906308562980) (lf 6510321741) (lf 6510321741)) (node (lf 3277117) (lf 9445777905315035807806) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723179) (lf 8264916051025648255006) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663171) (lf 1004417077522071594) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 7674647266661679644710) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198697611) (lf 113257751363619) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288703017) (lf 7822284270745919422504) (lf 3288703017) (lf 3288703017)) (node (lf 61028331806735) (lf 8560027915313891016712) (lf 61028331806735) (lf 61028331806735)) (node (lf 64329148440629) (lf 7231925414389403238448) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1532059) (lf 12214255668) (lf 1532059) (lf 1532059)) (node (lf 105015642841239) (lf 864793387331960884) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777863) (lf 9003056021156922195982) (lf 1777863) (lf 1777863)) (node (lf 3178761) (lf 7674701319752812838968) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 6862963498122637312024) (lf 22542605918217) (lf 22542605918217)) (node (lf 1423172670715232300) (lf 927851479636213832) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 106994141370981130044981282) (lf 792723698397610020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424585) (lf 9445804950002544263272) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 12885450816) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349415) (lf 1008893184392462366) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302181895) (lf 1044951123838697520) (lf 5302181895) (lf 5302181895)) (node (lf 7315497005) (lf 9002866883166711824422) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 116558433779736) (lf 12013756563) (lf 12013756563)) (node (lf 133602945163411) (lf 7379517379178834346028) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125297806) (lf 7010528434717234380808) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 135805928259766) (lf 8560145030894435418160) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 999903581552427150) (lf 12214796342) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 31339772715033) (lf 109959216431156) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 7674611227969055965204) (lf 8120901717) (lf 8120901717)) (node (lf 3293473) (lf 936853181466918972) (lf 3293473) (lf 3293473))) (node (node (lf 57727649128457) (lf 900803493190074392) (lf 57727649128457) (lf 57727649128457)) (node (lf 4228341807) (lf 1004399483054063624) (lf 4228341807) (lf 4228341807)) (node (lf 7315693637) (lf 7010591500505180471332) (lf 7315693637) (lf 7315693637)) (lf 3359067))) (node (node (node (lf 9740205152083657170950) (lf 878307490654584856) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34637770711055) (lf 7379562407478526738462) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485861384) (lf 1153037515432656952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407344681134) (lf 7674647268860702900266) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10671562903) (lf 94569274638376) (lf 10671562903) (lf 10671562903)) (node (lf 33538930286629) (lf 837765192095268910) (lf 33538930286629) (lf 33538930286629)) (node (lf 15034097870) (lf 855758700152324104) (lf 15034097870) (lf 15034097870)) (node (lf 16846332141) (lf 8707691962986127622194) (lf 16846332141) (lf 16846332141))) (node (node (lf 88255274378863047984037892) (lf 116561655005256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288604825) (lf 8265006136212335362102) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007709) (lf 855765297222090772) (lf 1007709) (lf 1007709)) (node (lf 3244331) (lf 1153049056546455612) (lf 3244331) (lf 3244331))) (node (node (lf 101716168319113) (lf 8264979098121896673304) (lf 101716168319113) (lf 101716168319113)) (node (lf 105015642808479) (lf 1004399484933111844) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892455) (lf 8560145024297365651492) (lf 1892455) (lf 1892455)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 6862945487022662680606) (lf 102816082649227) (lf 102816082649227)) (node (lf 141300197744817) (lf 1004417077253636134) (lf 141300197744817) (lf 141300197744817)) (node (lf 108807751456828358694338600) (lf 6494019617145101828134) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 109964249595956) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 954855485616848936) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893197963) (lf 1099005860212703315) (lf 13893197963) (lf 13893197963)) (node (lf 13577380159482921549872) (lf 9445669807928862441514) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 119309428007049) (lf 123156845821996) (lf 119309428007049) (lf 119309428007049)) (node (lf 93696104703966975552176150) (lf 900815591039369262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972894631594852500) (lf 6494019603950962294798) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8658034753) (lf 9003056040948131495986) (lf 8658034753) (lf 8658034753))) (node (node (lf 127004935774343) (lf 7822131139562495524888) (lf 127004935774343) (lf 127004935774343)) (node (lf 855786745484361882) (lf 900822188109135930) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826975) (lf 6567806592340562624548) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 9445669822222513602628) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 6862972508620426952734) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926681115941660810297348) (lf 1071979318270083114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 8560118003799113007142) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198828687) (lf 123158389522528) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524526761) (lf 8265042157312772997160) (lf 97318524526761) (lf 97318524526761)) (node (lf 12322920480632667160590) (lf 9445471630853560107016) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 64328208916533) (lf 828759092486406192) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 12550627475) (lf 622644) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925142) (lf 954865381221548084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 6789140490831622602772) (lf 2023635) (lf 2023635)) (node (lf 3391763) (lf 8560172056890246201400) (lf 3391763) (lf 3391763))) (node (node (lf 57727649128487) (lf 783709901536215064) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356244511) (lf 927851482454802504) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 8781442902787499622436) (lf 1876163) (lf 1876163)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 622659) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994343) (lf 7379517371482252951582) (lf 34637904994343) (lf 34637904994343)) (node (lf 13490512007) (lf 1071979318672736304) (lf 13490512007) (lf 13490512007)) (node (lf 130307833233580) (lf 8781695105466144456742) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10182981059645284720644) (lf 94568603549726) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 133053390676114) (lf 8264979109117012951084) (lf 133053390676114) (lf 133053390676114)) (node (lf 44535523156041) (lf 6789194527430081380360) (lf 44535523156041) (lf 44535523156041)) (node (lf 113643749955258445950943288) (lf 9002947953457562779696) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6510092319) (lf 113262180548666) (lf 6510092319) (lf 6510092319)) (node (lf 66524816023605) (lf 8053686324) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288921) (lf 7010555462912068419604) (lf 6510288921) (lf 6510288921)) (node (lf 3260709) (lf 1098982770468175932) (lf 3260709) (lf 3260709))) (node (node (lf 101716168335525) (lf 83570937200664) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228309023) (lf 950352989393338382) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 8781478931584518651940) (lf 6778560549) (lf 6778560549)) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 107212987334686) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524510375) (lf 7600959365160463040542) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 116012436029500) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976913) (lf 7010591503803715354666) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282159251) (lf 102265856147496) (lf 12282159251) (lf 12282159251)) (node (lf 64325255864357) (lf 95665565106222) (lf 64325255864357) (lf 64325255864357)) (node (lf 680003) (lf 1152996279987961864) (lf 680003) (lf 680003)) (node (lf 16779215084) (lf 855781789896507442) (lf 16779215084) (lf 16779215084))) (node (node (lf 94569275629700) (lf 14227767372) (lf 94569275629700) (lf 94569275629700)) (node (lf 864792845495894168) (lf 900819989085880374) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12765696388744587329562) (lf 1153002877057728532) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3227955) (lf 1099009158747635772) (lf 3227955) (lf 3227955))) (node (node (lf 128105521225897) (lf 864774699392434200) (lf 128105521225897) (lf 128105521225897)) (node (lf 864796144030826654) (lf 116009483075620) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6912794663) (lf 7674728330355460833316) (lf 6912794663) (lf 6912794663)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1053944578930204810) (lf 7600815249972386922526) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 140750441922744) (lf 950357389318963242) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108541542568) (lf 6567833615037838524454) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11543855236) (lf 13087211572) (lf 11543855236) (lf 11543855236)) (node (lf 8781442908838841073806) (lf 8264961092519480180776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132727140421) (lf 8707529810309797806088) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577896691) (lf 8781713122063677227050) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822186296669536392) (lf 102266258800686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107957911) (lf 837769590141796404) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 8707655914397899292686) (lf 974937) (lf 974937)) (node (lf 17248813248) (lf 9445804920315730313266) (lf 17248813248) (lf 17248813248))) (node (node (lf 819750800968704134) (lf 756688303771942936) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1126002723126591642) (lf 7822347331036307374138) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8657838161) (lf 7674611236765148987428) (lf 8657838161) (lf 8657838161)) (node (lf 3178821) (lf 8707908152260916215888) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 11677491246) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 783713204634501150) (lf 11611234469) (lf 11611234469)) (node (lf 954873085387358340) (lf 950360688256548912) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943819) (lf 1062940778772791334) (lf 16040943819) (lf 16040943819))) (node (node (lf 927837191354310794) (lf 95667712540696) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318457409704) (lf 1008898683561574440) (lf 97318457409704) (lf 97318457409704)) (node (lf 131405666967751) (lf 747672308961034248) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443547861) (lf 8707691961886615994416) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 983092) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 105558217064500) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 8560027921910960783380) (lf 1826967) (lf 1826967)) (node (lf 3424537) (lf 9002947957855609290808) (lf 3424537) (lf 3424537))) (node (node (lf 31339370061861) (lf 7379481339386699038744) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592311) (lf 123153356161100) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 801730897652367396) (lf 1990891) (lf 1990891)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 61027123601455) (lf 819742001653530654) (lf 61027123601455) (lf 61027123601455)) (node (lf 1646665) (lf 122607492366386) (lf 1646665) (lf 1646665)) (node (lf 909391) (lf 6789194546121779052586) (lf 909391) (lf 909391))) (node (node (lf 14295441557) (lf 102265185058846) (lf 14295441557) (lf 14295441557)) (node (lf 31339638579221) (lf 900814491527741484) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223439) (lf 801715504489578504) (lf 6510223439) (lf 6510223439)) (node (lf 113643749955257345633878072) (lf 8781713125362212110384) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 303139) (lf 109964048269376) (lf 303139) (lf 303139)) (node (lf 66524816023577) (lf 1008922871206674484) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272277) (lf 7231925398996240449556) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 1044949469739221052) (lf 3211559) (lf 3211559))) (node (node (lf 97318121824393) (lf 819738700165857304) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691405487) (lf 1004407180038225934) (lf 106115691405487) (lf 106115691405487)) (node (lf 15638241445) (lf 936838887815741476) (lf 15638241445) (lf 15638241445)) (lf 3490145))) (node (node (node (lf 756688309476966532) (lf 107212987531294) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015240155303) (lf 1008893184392658974) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 134155384815676) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944113) (lf 855777391849996330) (lf 7449944113) (lf 7449944113))) (node (node (lf 6715326495144419672198) (lf 113260972589096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325524299797) (lf 8264961095818015064110) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728659) (lf 8781505937789120135176) (lf 1728659) (lf 1728659)) (node (lf 1720445434587955262) (lf 1062947375842558002) (lf 1720445434587955262) (lf 1720445434587955262))) (node (node (lf 125355869642884) (lf 123159127523406) (lf 125355869642884) (lf 125355869642884)) (node (lf 34638710399019) (lf 927841586850152502) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728715) (lf 9445669795834234535956) (lf 1728715) (lf 1728715)) (node (lf 3424567) (lf 8560172060188781084734) (lf 3424567) (lf 3424567))) (node (node (lf 8560118009301034123428) (lf 900803496411463704) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362592317) (lf 1004417077119418404) (lf 4362592317) (lf 4362592317)) (node (lf 15638257831) (lf 8781587017975575740452) (lf 15638257831) (lf 15638257831)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p28077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10cc7cd400d801a1f5439151158232046c0798370a227150c08d51098dba197c8848814a223164c2b385a4998f341465981b1198d1ee641187b8a21b1b14886510fa2161a6a886c6610d361c0c885d0ad0ff1442634d87ff90021ffa883c6110db9441621c85149f8f165c7e346719c4a0744338418383060c62881d0fb0db1440635486f2866b12342c543338666151419a50ff81be03cc2b1811ca147165c85150fd898602fa87dcfd9101d43e61ab90f78d6a1b62879c12721e5402e27c900aa1eb15a408e50f3862a0e2c3be8789903e1e22878c031013d1dee411877aa1df10cc77c50ed85923b9a85ac1290b2e03bc2b38fbb1fa2169420a90b5027943ae0468022a1d318d432b50558db241543bd50e78dc6439636c90e38dfe4386856880c8f8b208c3e285288f3b178432b479b8f3a1e6a86fc0d10279437641487bb90021eea86dc08d013d436632f84b09f8b1b1c1a38fc4a1af1c742d250d58ab2434e30786dca1a30f7420d50cf825242ca866c55309ce1682310c5ff0c41432e7dc8022a19302ac01150c78b2e0f847e3474b8f3a1d2a862c5890de5430e17e8dcaa1830c543bfc8130efd1cfe409873ea17f1ba43794ffb9ff6208228cc4f90a311f7e27c8514810f1f843ef4085810a003c04350bd8bb2188285dc6891e4942e63308700a16f0d1418a50b58242023402890a6a167165c1f280fb02951e0e3ce8782a16318ec10e50af8fae42b64118820a157037c09e50a98d920f5c37f50a781ba036401150a588a612223dfc46f0f5b1efc40f87aca1470fac07d8fc68e931f843a450a18fbe1f8440b4ffb90461e5a40dc5931ff505be017816e8ebb158428b46078eba206c39746058c0e18142a350598c0e4162067c5bf019e0b5a84fc05503451d063f08740a13b1d0c3a8509b8bfe42662ec861ea12f022c05350958bb2195a83ec23d20f9424e2ed861e800b057c165800502e542460d482c4a11f18ec0488241043d40be301902e8b5717fc2d5508d84f2422e31d821aa00f0244803478d812208723aac78d0ea942262da861ea04f18ec81347858c82086a2d5c059034d061e0af87850f0e206c3fb875d0eae061c0c285ab000205c2843c0910431421619886cea1070a042ff81e120891e3e3fb878ea103032c168507f811609941065071812a41c283ec63b0cad41ee11d9079825e1ba41ce50778122027a83ac6a305a941ce35382d48f4b1f543d2507184f60872837d03d0ea141b62da85bf0cad41ae04a8220a0d3104c14282c2a0cf08ec10f506588ae008a831c4250a0a10da830c15f044a022c104876f10161d540b9505f8bb20794823505d80320b52066c31f019a0b5282dc5610a8d416602f81a49fc701047f142d38d463eca09cc6a305a504de09c81370045415e18382d4a0ab208c40647218ede1c847fc50538dd20e7a828c5bf0cd940662ef90188f1b202c3c6504f807e17a411f817ea09b190c2c547f590161fd23bac22320311d0e40d87748e5b1cb43a148098d7603543928808a097177c0be50498bca05f2823c5ff0c3d11162158444900f1fdc403504580b2068a821c5e902f14106048821ea07f032c804503d90361d7281dc223204540e602185eb02f91d862f4803b02f91c8639087608fcf40cc31687710e4f16bc39387e68e9b1fdc3a65037807e40d62f4817ea06718b410550318c6e18e42c5502f8c6a19b2816c6a70ded40ae217858aa05317a4351817f00260b523b6c75f103a1db2812c1d52049409e13b821aa04b090c811c03b02ed408606282caa03f04bc1cd501d8bd2406280dc5e90486406601d817ea02f07b480850158856010c2f58440a02710ac02185eb08853f8631d821e8e77010c7f047258e4a1cea808c5df02f11dae40d876aa01f17940bf500d8a660cea805c5610a31402635182d6a00f09e410c5005808617ac0bd50038722162a800c80b0ea93ffe06582d69ffb0b4416980130b6a05fa7fdc55f0b453fe60b1804b04ca06223a2c8230e8903062fc8fca817f02fc00b80c09fe73fe42718ff29ff33fcc26d896c9fef04ac09782d69feb138c3078f9e9fe725d426e896a9ae735cc69f82ff1bc135ce17e83011ae53fc602485f303113fbe46988c10d6a233a50dc20303fa177c30e47b18a5a14ac09680990b151cae40888130f31189e3138a1b0c2229ea394c815102e1ca439587b10e8211b4292810a944320043d846278c26183c51046258c4e16c43124fed8b2613e42af85469fd706dc0d58cae9fa304a40a44c4d8b2a3f42625cc4d1896151a7f4c64304393f9e7f386910d163d0a7f3cebd0d0e3afa7f2c63d0cd5122e0998022890b122c29784849fc710ac28985e708893f862f5817e8c7b18fc31e858a9fbf04ac09680229fbb15a40904fdb8fb23f6640f87be9faf125c2694fd58dd23f4e108839c9fa3114c2684fcf8dd21bda338ccb919ae06ec66d466f8c8208821ccc6710b7219ba091c219043a04bc32186450b150466091853302310e5e1cc8589072d3f3607a813102a13f2e2ed861c9f93194c32a85c49f8f04d40a54fc585920c527e1c55d06a61b627e0c67d0cee3da27dfc969130e3ef60ab88ec9f7704a40a54b719f7a3eec5b8834516893ef64fb89e50682275a7ddc35506962cb27dcc08f0126162a7dbc5b31f6b00fc0bf4fb381960b527d8c15f02dd) (q (ReplayFast.packedGroup 6 0x1b149034f1f929624a433082c91e3d482636286d9101a42b4903911b13c1481e2c69174a40b1b1436c880d0ef642b490191750ade1bfa901ca0b170248060748fc4a3ff47fc9018155119e4804465520391d22394900c4e50f2947fe4a6897913061b1c8f651fd8b26169c2c5849923f712f47e883f8a3ef47dc4ae51f98b22128a8fbc6f30d520ec4362895923eb153c8f9d1750db215bc87151eb86de04bc01c80e3003a032c8f5841507be301a8f8c54f23df1ad48f6c59122e947ae1b7803901c6032c09791e98dd20e6a8f3c60f0f5947962a785910d6a1b1c8ba51e3886614228f0c2bd05763fa28efc9e102aa296a850c6d918ff42842d04c6391a623b40aa898698bf1a947d94c078dd2301a104c08b04a60822603c39f21621bd25f9cbf318fe2fe41758c5e97e7301c63182fd17e5301e17382e3180d42c612090b0a3bb0b8c79051db87be3f4a8ecc14b01ea475e01c80e2a3ab1e0c41651d387963f128e8c5890279473e7e191cda1c2446a8e4cba5239228328e5d11b0d920f2c86051c99706446c1e580e905921b24860d0c1104d44ce899911aa38f0a3c12551c580fa0db40798fdc887710ec070875c9017202c3eb51c38bfe069a34bc6d10d2d47063308702a37f176437c51bd88c61f128ddc6e3079e1bfa8dcc2df071546de02a9130a36b018c242446188c21b6a8d9c52f099546c635490bea1730f3c85c51af8d8a1b628d6c6190c3617128d5c5e10d811e9e31a85c4883b0aec20e475b8f4e1d6a8d4c5e30881469e36383470db504ce09980ad029146963318698a34700c486d51a18a0e466e8a184aa8f5f141c87d86d488db1f3c3d787ab0dba11b4072833f2335467e36487ab104d1d2e3a58818a33b0d1c36c519b80c604828ccc4530995465e0798120a32b01cc078811aa32718441ac86dea32315cc254518f807a10fa8c6c0ab0162008a8c5cfdf027946262f58444a30f03bc7e851858a8a04828c1c0ef024146061b88120a2ff03c489c517d88a613ba8bdc05503fd45e63dd88290e0545de2dd86c08f7f10cc2c887bf0a1145d6881850aa2e703a41a2810aa2e300f4220516f81d21b243d4882b0df945b625890dd0df945ae0598fd0a2d320947ec850aa2cf15942d1516581f63f428b1c063090d458609786e922b9457e02880808e8f1eec3a3515d8dea1bcc2c585e10c72195a880c6090c36186436a911f2201456e2188609090d45662b986fca2af085c1ce51559f72027a8a9d0a921c23f0a8a8c0330101453e396882ca29b00c404f80170101452e37186c50e161bfa264c63d0992126228ac3530a29452622984cca28f00dc21f51458a86133207bc0fd01ed128e21985090946450e3db87c08f2b163435a8794a283060410047ad8b2210cc3d685088aef15dc415510d81ea008a869c7ab104e1c1283fc5e70881418687d85069fb704bc09e47958b423f6c2854385870a1e522d7c71521a5003600685aea0671b8c37f502188a216ba803c5dd08813fc636a852308d53fae24784b090471ee4258481f8082110240ec66107aa1c0a409c5dd087912062298480902319642684805806600dc28b480180ae151a07bc0f7004510e627c84388fcf058c3f347f78e1244323fac25320c11ca62ad87288fe70bfc3fa416f8bae05ba3f8c23b200d1fbe0b0907e8fcb06d47f547e382ca40823f0c1bd1fe11f560b19032830b05840c242cb82ca0b2a0c4c161031106360b0818c841b058c106420982c60822107c163041d082e0b1820a886b109421a4437884a10da286c4f50a1905b60af816c82e7057c0b9450b89ea142a283c4f50a0d05c60af817082d7057c0b545778fc215da3d4c7e10f511f3640e87cc8fa7207440247a1903a1e823c5c81d0f151d4e40e87528c67200431947b790021eda3b4c8010ed11eae40987aa8f9f204c40847cb903e1f3a3e4c81f0f91031e40f80c68f6b207c3da4779903e1de23cac8230f951cde3ca87368fa31e543f747a78f2a1e9a228c7d508a11d3e3ea874e8e6b1f5439a47318faa1cc23c9c7f70f251e1e3fb87868e731fdc39c46338fe618ca3e7c7f10c6516be3f285ae8f9b1f8c2d745778fa615da3e5c7cf0aed1f263e885768a531f2429447c78f9a14a23d5c7c70a511ea63e5852888a31ea422847378f561142063c737018d44fe2f9818b82c2062a066c6a3019944f6094913b81de052a7e1c6c71f851d7627c875ca1af164c86b4fd18b2e3f427ebc5951fad10f6215843c888710ac22145a78b26169a2d1c5930b45146e27c851a8a2f13e428b4499885e126221fc42b087d11062158440899b165426645a98b2616a2267c595099d132e2ca84ca89a3165426844d38b2a134a0a7c597029d05262cb81488297165c0a54fcd8b2e3f3289cc023214e03b408d45a58b2615942d25137825203ec1f781518b2e05427ddc5971f7544d609a83ed029b165c0a65133a1c21b62898c03100fd44be2dd861ea25b03a418c510589f21afc882512b8a8a0472894c59508a6151a3fac2f9060237323d1c7f50f451eb63d6846aa24f150c24451258e561042891c4e70d3544867fd8410a23f1b9c37285c4a23b162437b47af90261eba410d0e30db9202e41188210dfd1dde4058776a2371b8c1e586c90dfd44661a885158d8e1b72284c4f50a1110e628a84390cad445e2c985a48e47) (ReplayFast.packedGroup 6 0x44a42a4836f0072038c00c82930102032427f815b082a04ac5928453003a027c34085e10d821a7c89485650b2a1bbc2c5848d23d6192435483e706d203442628c6314fe28044ad898314fa1a347bb46818826105437a824b238e161414884d2898b13fc37785e10d821a7c894856516310a4e1b784150072038c0958b25019213fc2ca815b07ce104c1b491eb01a2131414982010c12385434086f30b161b0425e84c70d3e169c59985468d030dbc20a803901c62c94209815b098a0a4c1008e15051e0a64010836923d642041fd81a90dca1b9c36091ad08861a048f68755126a24dc219893a8eab3e747ae87551bf11a066d58709130a25744bd894f12e610cc1648f110d023aba592c59f0dea1be4372859d8bd21b02262c36f02b60f9c209841506d247ac068833f0b3a169c2628201052a133c2c286f30d522c94631870923ee29f42aa854f130529f620a86f30d520ec419f8a7f24091316209859d06de10542d3803901c604ac27f80210b2a056c1f3836923d6034430481e51c2a29f437986f50b161b0484784450b760a7c30e84c509062cce2a48b1998c60cfc20a86f30d522c9458c8a00964b3a9c49e4b19882a1bcc35483b1067e29fc5dd8983234e1644575d0fb0a1529fe20a86f30d520cfc38a91fe94030ec419f8aeb14fe1c545e386c7240e280253fcbbb173629fc58c8a0295d73a9c5aa4a7d8b0a447c33484ce8b3b0dbc01c80e3025613fc010859502b6104c20a859d0cd212ec14a858b0402385488f459d89aa0dbc01c80e3019213fc2ca815b07ce10541b491eb01a22bac269848d0b0a1bcc37a86a90c921784360869f0a8e15242ce8a7d1e423ddc5248b2516662c644e84f21966e274c5948b1914992e66371915294fb2d847bb8b568b3b105437986a909aa0cfc53e85990b3929f620a86f50c921bcc35484d507620cfc7908a7d12f63ddc4c24a7d8c92438c50087090d8e47d2500cb99140229f458cc6e31631438e36384d50e121b648df880f0ade1ed42544f2189aa0ec419f8bbb09d22f1c3848f209eef164425491430a153c865bb8b8323f22dea5e3c3b1067e252c4a786c523e52efe2b7917497772e145b5870924092bae26a836f0072038c09584ff004216540ad83e7082610541d8836923d64204068852f088e116422984b9222e162c37086e5223e3854100828b1e421bbc7e485e315d62eec6d5870f0e122e125ddd20b17752bae5758bbb0e1e483c2a586c90b1a202a5ddcb4d16be2d8c4ea8b550ab6479a575cdab0e1e1c245d38bc715d62eec5df82c9074e43ba790c413082a0ec419f86f904961aa475a8f211eee438c2aa8715237f1b1c87250e38aaa1c543ca91de9eef3ddc861ca5f02aa27927bbc24b21863ddc5d2858d0a961b24387880a9eef0b241d38f76a18728c40aa89b49eef3c14755868f1df93c867908ba7170a3ddc5754f218e123c827bbc3a7059236fc75582331dfd3c863628f2116d62dd4568860f074e3dba790d0e31e3b1b647e1854f14153ad67538a4f16c62cac58c89d49d4f1c3c7178555242138be4eb815514a138562ed91be96331c248a9459d98c615542ce81550d8a233c349c70b240d167638a85550f2a23a22cdc1551181056e01c8413082a0dbc1b491eb2102038c00c801d004204ac064859b0dca1b9c11083f9027e05242ce86ef0b3e2c6405e8e2f0d2647b40ad474d8446027a0b1c163044a05ba0adc413082a0fec0ad8ea71ef63ad4790415b8352385478e8ecd1d1237a411285d502da1d5c3a6815a9e3b1d546d48eb5870224c23aac5d50eaa39ce11582311cd9385675a8f051ce6372c11385d50eab05b43aa83ae8d271a4c6d5cdab1c2a430c7824e1585ce0bac6f44dab9c2a47747bd46939b563c743498ecb05c636e2349c6930d023ddc1718e13098638027bbcf6509863dda78eceb30d1e1a0478b85f91e3936ae8fd82e705fa36ac34786811b8a17e46e351fba3f63aac3478efd0bf21a0478051fb8e12253c164895c9c5f0dbc1b4859b23d61b847178f1f0e2a0ec419f85550d8a1bfc41387cf0efe1b6435a8fef1296256407491d29e3f15541d887090d8a3c7a8dad1b502153c7e49d89370b1a3ac6272880a9c5f0da42cd86e1076226142c6854b0e1e25ec4a784e50d92202e40585a09633171432a809e8b3f1794909459d8df21b042f4824b013d166e1b780e30256032427f801d00320da48f591c9082610541d8908101a20cfc37986f50d5219242f0908f0d8216ec2df81a723fa162c246849923f63c7c8f692152432167c2ce859b130a142c3e087b709522e745bd8b19059239bc758824f1c5d48665d38a0f170a2f1c5df855101d20b242c8850b0f7a1dec90bc6c9062948561b780e306d203448f580c921021c2478f5213849205fa8f6c709127d3c7e27f84150dea04ac8e4801d0de6178436085bf0b16126434f91fd0d520ec419f8f1f23da2cec59b86c523e947b637a91c90b161bcc2f086c10d3e1aa48f65211a4161b1c903920f93a60554526520b9392055452051eda3920fe40a484c70a8e15248f6920b241e2d82905d20b127547b65af8b5516c61b148f64f1f89fe04ac8e4801d1e3e47da8e4c59707f13c7e8fe86f30d520ec42c5849907f2052426484c70a8e152478f91c9130e483e2c6850b0f7a42b4906d11b129d3c7e9028f1f2417))) (q (q (ReplayFast.packedGroup 6 0x22c638e85a690330dbc1b4800d02b6206449f48af825604f240ccfdb0e3a435c09e85a70b4a15242c4812b09aa1bd437982d10c921784354843d103227fc3968a049033034c4578b9d10322e5a457c0d30592357c4bd843312e5056e1b4894f02b60da44a547c3825204f20adc369125e1ad42a7800d06de0da438e813d0b4e16942c484d50dea19240ad87c290331644219919b0ea91f0e4ee89df0e5b164421991a082b704f42c486f30dea169406985e1087a056c4a389450866183c6be4705871a254a246c225046608c4742444d845608b476440ff819203fa0adce1522ee1872006c36f001a12340ad871d08420af401c844c8db71b6c1ec83cf14a51b6e51a83d115f11ade1ea83cb07ae28da346c60f0fed128e2518b6d079e2c02251c3d5161a0f2451f448d825247620adc03906de056c15e844d813e0a4e008801d01c5056e006836f23d60da419f84210e0e056c1498e2f21861134230c9f102aa29b2226c3cb14fd0a4e5b18b85174e0b244cd91ca82b70dbc00684210e0e47ac0688369067e056c226846308c2123449e86b516360f1c88d91d50945056e1b491eb01a20dbc19f85550d5e1a3435b815b2412155436281550525056e362815a8d6f155436392070d091abe2cd88da8d1b155419f86b50d8a1a1475982928d0b1a1459989ec8d0b446c1e588271d5e1dfc4cb855181d6474a230c0d108c61234068844d0d8a28043718461104e20ac3e7877f0e921b7430483cb0946293c53e80eb024e018c18c81430302028414d8201012208fc7db821e89471ad4901448d97021ad45954463889a1b1450086d9101a42b437184618dfe446c1e88292889b1b145008b6b13de2e8c59c8a6b0d6a2efc8a9444b8aaa28021c6c4f508c21ef43e18fd90f8a1cb4407810b08ca1b6a149ca4114ba2f1452d415b963e2dac5e28b68818f0104222400d82b60f9c209841507620dbc1b491eb01a20cfc149848d21ae169c2a4856508c60032032c6c913c9003600685230d9213545bf8b7716da2e0c371865f00ca1c045bd8591091e1eb434284a280cb135441487bb0962123c5bd400d8aa200345bf8b7716da297c5c184490dc6197c07384f521a500364cd80c7001a2d845e180651749031e5a78b97176e019616486e31415003627a800d16762d74371865f0892434a006c4f50d1a2a0c5d088b1115e049c16486e3062a1df43c0877f16461e2406387410e921ea441386b70d5e0e348b9814308961134382862f01160194006468d89aa11243e385290f061eec18a82c90cbe3fac5ce4551941a275c4f289f1141227fc27a899b059211244f0831488c71b1423185510d1a20644e789e70d6a27ae384913293c31e0c3e348198e12183c36e880d215a446c381865f13d515464e989e1132e27ec075855088c71b14231881916fa2dcc32f87090c1e1c0c53bd0e10db92066074881916962e4c3848ea69033206459b87090c1e473436e481981d21546384860f0dba20343bd90ad1f8a1c0c32f8b9e88c71b1453b868c88c313d4286846302161cf439687c510321182231c46308d21542591c4f50efa1e047ec87410a1a042c23187a894ef03a42d384d501a21c245918a770cbe1c0c41387cf0e7e1dfc28a810b063218240318181040200fc5924a7796922e4453b86b517312c8e38484f50c1e1b74394880d101e42b43e28fd90dfe118c2b785088d1b1c24346880d215a1bfc38186e30cbe2d9a346c6d90dba1ad43078b228aa31f1440686da891b0a4c0ad83e7082a0ec41b791eb01a20da419f848d0d1a15443628bc71776477a759c15513c12eee5e3871517763abc4cb911b01d6209c3bf8fc49d5f03a4753cfc51bf31dfc413911a97772f1c5dd89ec978f15545e2c6b50d252eee38a85551776209c37f86e10de60554354869314d12eee2aa87cf0db21ad4599c15514d115468618a7f17422e944f8865f09be1c3c2a8858d0d922c6638190af0b4129fe4cd82c90d921b8c53f8314933703ac074899a94ff1dfc413870f0dfd1a3619f868d170a2e9c5078bc505921b8c36480e91417197c18a91d50e091a36068833f0d8a1a343548a01141615bc38486d922ea20345d1877b2405282e50087090d8a4392500c54f0aba282a3aac5910a151a3e23e84710a8d1a368408039164a1a322fec5fd0bf6151a346c7091b551236149815b07ce104c20a83b106de47ac0688369067e1d5435486f30dc200e459280e300421a342468b5b16c6293c5af8b2b13aa197c38486c501d642a427a854f22de209c22487cf0efe2d348809141063112361b7815b082a0da406891eb07ce0cfc3aa86a90de61b84246468d86de0da406883b107ce0cfc0318a7d091b3c7c717429382b60f9c209841507620dbc1b491eb2102034419f803901c60064592829300c607ec346848d0de61b843478a0114fa38bc19f836906de03448f583b107ce420420a81fb08261a3c50080631e3e29f65b18a4f16be2cac4ea87090d8a03ac2a786ff229e042a500cdab0e1e318c35a89828d1f1d546d5870f129a1a3c164895a8d1f3c5c3478eb2891b0dbc01c80e300320a4c346815b07ce47ac0688369067e1aa424687559d6a3a9c3718b388d1b435c2b280808d03138c3df44c58c9e3fd2246c36f0072038c00c82930102114c20a8b25019213fc00e815b013e1a042f086c10d3e) (ReplayFast.packedGroup 6 0x3a9e2a984e7101538c604882209c5f00dc2ee8e1588f61102705cf3d1d761a2479d4ab78c22183c55b4db99b72283c1a28b849b730d1c1ad89e296671b145994da7857219b26cbc27d043935f606f85169abf357c6e98d8f037232ba6afcd5f035a07146614d5f99d206bc71b4d518ffe1f726a4c45f0c3934366e081411a19351e2f185e70df132e63078a9293af275c0e181b7039e32824ebc9d7039206c465c49d793ae3292671cce31d0637841128ec699c7338c11382311b41338e6d9822b1cc932ee67181c9036232ea671ce31035e338a647cdc106fe365a63fc1b102d9082e131820a96fb15545be4bc79d3a08ac7054bc5916e183c4534bc39cc636c41158ec4977f2efc5e18df1046a37725e1c23104663d4a5dfcdb11da208dc76248ad915a139c27288a4915b229c26e88ac97772eec1c3837d1d052eee7a883811d192e864ad88c502aa237a5bfc00d06e92dde020837494670f241e38a3296e7369c70782291b71297e13e878494a331fc36e407980f201cc01149d7837a361a4e8c1eb02ed1d06528874114bd26e65b18ba705922e124dbc9b906a60d1c4db49b993720d6c576498d931a272c6e482f91a69272e17b82f51ac526367798d59060236f2436c5e502f1155e2af911688cb17ec36740658d8a0192181c4e5119501062ab84150e0e2dcc49e836f08ca275c2aa8b77131a0da44e4886d001a01044e5911b1056021c18140418f0204d4374839b073a431c0a69075012a14cc07c85190fbe0104011455786de11944eb8b73127a0da44e4833f0e2a15545bf83038606163c4e8430386061682232c46516e6143e387893c88cb0da44978b7711b624fc00684650a1e10ac36385570fae1f6c85687cf1f861aa428c80db01c204a427c8ba08aaf2dcc49e8557172624da287c1290a1e04f25dbc6c5206511965bb800d09f20da423285170fbe038406d86a9125e24fc46d88431f861b1c094880d215a2e865db80f91742008a5dbd0c7223624c25d0c597011a3ee40a686e107621bfa5cfc58f0b412e66375858a9727163c27285a088cb24fc1b4800d16ee14cc497856116e624f42ab833f11b624d47dd8129218e105409e893101a2446c41386c701d21f3c39f8515021611a42328c8f0f552e4605980ad00452e0e01f80430a2d2dfe36387d70fb642b43e7911b0db246c44e54b7d8e2a1394850431782c2059418b4b7796e624f41b7859a96e700345b3c55f21ad2d2e3c08fbb0252038407c90eb02992cde3c089d31f7604a40a680e101f24322599c6d921c21bf2592c49700452c8e31c8498960315842444a83807200f428b4a7f80721f0a53eccc90206351a245c781029e053407c848a93a73eec3c081290a6603e40a68517011a00f4011459f8076167a342c08d01790c0e27289d082b70f84210400d86de056c181868513ae112c1b489c913aa00347ed89cb0f8626341e489d70d8e275c38a89d30b1a2744526c4e514131b8c40546858606056c342893c93234744379498f87c204d41cd477d8a66150c2434685860600340aa87c311b50c0e4c783030d0a0cfc3be836f02b6112c526498f86061a142c6877d0d6a0dbc0ad844b001a0da419f8a0913221c1c36286d9102e021c2d08a8314fe29f43e183d1131d2a0e27289e8932328244c883030d0a1df435a836f02b6112c0068369067e1f0c21082bb0e2a231453f86db14f926465048413082a0ec418186850efa1ad41b7815b089600341b4833f149a1b1453e87150db229fc40687450ef642b438186ff0cb215d437087c30dea0fe44c8908f01d6050c18c80a103020a7a53fc6c50d6a44ca53ec6c513b21c2c8734a6d8b7e1b02526c6b501a61a4e36286928d0b1df4181800d06de0da47ed87c323be1c2c3424a3f81d6282e88d91d523a5266e01d8b248f0304c407a814a8efb0dbc00687c302b6318a3a0c2c914d90c0e0ad800d06de0c0c3e18c6288c70274011430382b6260c0068fdb0d6a282c0698a3f06d2056c1b7844b149a003409e858902560b4423186f5211e253406982c906063522231c33f0e0e118a181c33f0d8e034c35a80e905920e346ad81a906fe3f144cd877d0f021dec6a887791fb21d0440683030eaa14348b991a70b9a009c0b18a5b8eb610d2526c15b12b528fe00687c294170dbc0ad86b5141227bc1b489e30d8e003419f87c3133215443bd880d0e123c72504c00d1fb5280607a90c693e31cc43f649eb898613ba4f0c48f0965277e07c910c939f138c247844921b1266e0f484131a7635bc1718d5c9033153c2ac89fa8a531b1c4f5446b88d628842944705816e05320adc00d1032266c2a7815b126e1c7409e85a70b4a162426a86f50de61924354872d1269056e1b7800d02b620644cd86c7067e1ad44e780d301d21c142a7871d0b4a0e344b5470582b60dbc00688191336273c07480d30e0a1ad42a787550f7a1dec8e949cf8e0a1f0c38e813d0b4a162437a86491192169c26a86b50a9e1cb44ca80eb07923f143bd880d0c1e469a382c54f1fb60cfc38e813d0b4e16942c484d50dea1bcc32486a912621c144f3872d13d11c1636380d301d2153c382499b86de00343e1899b132e3f6c0ad881901d229a452691d30efe209c384911a933724ec0068fdb12b2056c1e480eb10321b1c19f82c9062a1dfc41386e30e1242a240cc8191309)) (q (ReplayFast.packedGroup 6 0xfb47e343898d8a13d42a785910f521b7436c84270be2013c2e486e30c2206243af87cd0c96196c24887cb07121f22237c4e308dd29b62d98a6ca3ff1b14371865f22d911be2c884330aba4354307880f102a3f645108509020611ba8fec3a5056210428fdcfdb007247d28fcc56509d2168a8fbc55d01a647ba8fac6e91faa0e7410b809ea3e70ee41df8940a3db03ec1f78fbaa3d7197c26d86989fcf42b43e2857123a5382e2c891e2819303e4064802298ff22e40ab88d08d273f9c70546818aaa1a4a2d7c54d0d01154e2a985ae8f2b15543ca47bf8a9a1efa3d6c54d0f592f6e1df8bda9763137c5d8481d8d922072600c0f50291272e2e68c7e85f30be460044758a5e11d236dc2dd13951136112844c8d6f1adc36d45158aba145239bc4270e6d11462138450a3b31c348ec4ae58b1a2b928dbc1df236d365e2fc909881ff014c07f49d18c82365a40cc03513a105be2ae881882bf057c0b75027847a409a846c23d2119479e07790c6a3bf157c28b51dd8ace435a882c5612209476637183b923a71b1437f4b2589a2133c22d8b24a0b713e482d5103a206141a8d3c4f90993162c04b84c8a29f04d40a44fa18b82170c2de85b71e013b568e886f69c1f383c76a82f305fa375276acf271ee60bdc6f14e518a620ce2707cf491c1e0bbc7b94d058abe1f7a447c65f111d331e6828cc7037a07246c9498d9e763b540d98e50914746c438e914f23621c74383842b0b8616dc6be898d1146217c434854f0b1a1b148d38ae50fae42b48e986e11f41474e40586fd07a2197c425885d239716548bb51a789ca2162451c42b1afa22dc459854f0d8a170c2db86c1113a1bdc35a86e10dd2228c1e886ff104e1f3c36a91930c122f14444807d234d3e8636086f69f3f3e7c76a86791f4126364c691b10de210ac6be85bd0b6e0dbc1b584150c3e217c4348843106e211c35a861107ae3e324c6d1b10e3a1bc4376842b1afa1c1c2e1859f2396034409e8ff710be21a442186b5131a30041728f2aa397167c21785c309f600848e591770b160b5c09d91d9116e22cc44e86b5131a474c6b651d990be21a4421854f0b1a1ad4362898d22ea474e16e8d40a3971654432885f10d2210c42e854f09be1e528dfc66d09a546c621591b1222235f48df51c783d605ea8dfc5c10b8600842de85b70d8242fc16b899b1e0236ac42151b1802a170c01085b7229e155c36080e31321453e43281551061395e2c486f49c0f14442a34d059a0a395c0d78e06973317042e185bd0b6e22dc450889d11463c045054b7d8b1e2df24ebc42b085e13ec5cc87de8fcb275c8a787e51b1e070466151a7885610b42b48486a34338c4125519b8dd21bd28bbc42f09f645ce09786e90b1535f62b18d7ca2a710bc27d81290b15453e4eb8cdb1b6606bc7124f018e1e3c028a1c13b0b15450637a91338736419e858839e9e03171438488b69de33bc47808dd705c63ca2780c2dd05b63792778cdc71de20bbc7804c4582fe0af40be4c2587be108260ec2a71ccd2fe6048906695cb152c2d04ac19b663af41778ec6945f16542c98597145e2b940528ac097df15748e68514959b0f5c1e88acc97d72fbc5fc8c2504622faa5fcc22717f12fbe6228bef04563072858c09121620f7c8474c7d801e315600b809e980b31f46028231046e3152602cbef046a3012894c03d221b178c222510187ea063c19c50ef97fe43ae617822b18f1439e2ca859309dd2c763878709163943962ff81d50bbe05ec00781a2991b09b46464bab8cca2eaa871c39d21b3024485846478c8e17123f0c1610fc1434e0c88060a13b015403f4bf9844a2fe263ecc7d188a08cc5fc4c578b261c7a620c5ff034130de2ef81f3006a05ea5f3c1e717cd30563988758982316e432b4c0f87c6106a53ac05500a20a7a537ca75086629ba5fac3d116c92f9e2ff805503492f8e316820c85970b2c84e817297b3180c0d04bd180b2067a51dc65f14752f265fc8c450356304250ac0330105149e2938a1517a231040d681c517b1285629381a917de2fd40d981cb17ce28545e44bd1835206ac0df81c1181e28545e84bd98352149c6068bcf142b01542ff81a284d70f641ea8a1484bf097c5ec8275186d097e135826917c5030e62b8c1504be030a60acc151891315e5f18c8d04ba315a1c2c5c300450e0e1c183848d73175434e86b8a1930f141df83b914a53e76108839e97b70f5c1e58a6084e301247ce40c3849a09d41388bdb0186303260ac24d04c2096c5ef80c31829430e30181a2a17301240c550a98c5e0832850c04b04e63e72819c05500453f1654483d114213e762fa81889eef023405d4f2191aa3c7e481815511753c761c08ba098db180c82240c38b2a165c04a80590185149e2938c6d1882070c5fa4c0185e20bd46f345278a4e31440e38bee8a4f06fc0e68c00862737bc17b8f8c86230c4c293831081ff043407f4f11804e3ec26accf111ab20bec6de4f1185ca0b8c69b4eeb8cca1c026e8c6c50e121bf26b4cf111ad237441748eea9e233c446b082f51b853c4616e82df1a792ebe2728bae9763136c26e8bb0975f137c2738bae9aff35fc70182f51e813aee23d85dd006e110a23ac54308ea046a396c54d0e593ad637190b89d6703ec1f2814e896320a441587bb010e12c428e85a09d5f197c4e786c922f1) (ReplayFast.packedGroup 6 0x4fc5d086c50dc6474c41387cf11a2157494686d8a5370b5c19685bb0b864a6a957c0e1209213e409d908f17d6338c2c58ab70c7210e22b6cf271d7e08c46ea41259fb60492255c3d907ae2bfa253c4a70ada12aa092c125067e4abc78ecf1d027e4ace1e88ba0a55f0cfc0208369234e4ab44f792b316d54ab636286e323a6209c3e7877f0db215442ae89e295af2ce456b8aa50c9e05a41578db4a34f0f441eb8b6a9e7b0f444ad4f1d827e2e8478f86e30c22474c87086d685370a748d3829a9ad704fc4a68a3f1741327e64f8d6a9c2b13cc31286929aa7027c83b8fb90dd62dca198c2e507022ce2092cd53027a04b409585890b0e15f4092813f24f235fc37a86f720121afc70a809f24fe0cc411d82b9082e49ec337cf231dce3c7473b433191a249e495c824b08360ec41f192970cde16e42e0861f01ee1a4c27784f308a6416c19884d29c2b49e401e843b09e62adc3128f3d1e6e128479d4d7f9afe027412392ac9aa7354c6b4d28d11a1354e09e812b027e4abc2c48587025a35a415e86f720121afc20d83b1013a385411f8c99256e27544f786e323a6209c3e786d70d12354c75b82e51d514ade95b92b9a566253295bc12d024a4adc3ae842b1fbe03dc0c98077067248a4198c6c301420cc295bc4f308821a4c28b81db256b14c429983389c2b04f409592af0b12161c0968d690dee402435f8e15129a2344959c13f0aba14a45d04e15857a027409e812d02564a5c2e08fdf24de064c28b81ff1c2a07f26b4c13f013e003c01d803d00622a0c21d851b0a5e13cc80492b1057602e426691091ad22754564864f25154ac610281fd0bfe3f2a957cd7f057a0274956d277084535fe2cf928f211e04f40968587013e195c01e8a83087618d4067851b0a5e13cc26586f1221235fc90f8b38a557157429452778de24a3c93b4ab58c222ad2954d0e121a932e63088cb8a00f11dc80345eb8bd63ed2953c0cb07354a9615d841aa54712f42c552a1857a108a79fc4f31e7d4a7e0ef81e122f94a764fe835b16993cfe9448f3e9e7b13cc9458f3d09c627f2607c2b9181d4a6e01181fd03fe01dc30e52998a6214cc19b52978836092c1f18220a4df14cc298926f06714a562c99154866b164c09d833509514a1e1e883d71281327e0828109193d49e693c89d506b226aa6dccdb9250e2752949c35312991d2e2f3803d08890cc62ae80e70db21d2c0a1432f86620cbc2a352918a5a162a947c5e10bc6146a64ccc99174135ae6b5810319d54a2e279928b251b0d6c49e528b9e7a4a262718970a50f0d4c5954bb98a9e15645dc5285891e136433284b10e054a0e26c8b9e8427084c1ce52818dca49f293fc5e902f949f616b8daaa4f70f441ec8b0aa4f30d6c1b08a98a02b402c80a4e6d9d1239b41188da8a4ef402c220851aa4eb0d6c8fb5273927a47dc4c152718c921cb2937c193004549b605a8022a36b10c428291b481030204102526b8d8a47da8bdc3cf10154036298900c810345ec04052698db204143aa5239a4723a62933c3d1176d03260948fbb029a0234064517d890e45f424252658bc6031a8cec6c72339498e02a8082a4c3133c269845309e5405680a851aa4bf1b1485691baa2d30f4436286e30d6a45a437f5055868e415292ec36b025e1ba47ed83dd21a2037492dc39d24b3024411d809e8713158c1c452578d6a142a21cc561087149567d990750b6a16fc32b86f6a4a70f445045251810a1f9478f524f81be48bc402811aa49b45fc09050618d6a4182925c60f0c2223ea331c66313c1492600780110171491e15982b111dd3e7609786e91f3949163fc87fb215a1ed437f91918ade4642921c2d70679490606d80e1004548fe09783e91fa91936326864b0f9948f62ae835f0db91ebe2ac859108661ad43d7523b891e11248ff4fd389c6257a77fd1d702793bbe6da844d1ccd32667938e7b07023bba649cc53192619fc64c4e85825e3f4a693cd271a2208ac68d4e719ce23a3c78583811ea539c677f8e8506fa39c277fc38706fe3bfa91cce7b0da23a8291bc42d09f6151a91ac64f0d3148ce2c790cca46342642ec8c10a45f35f42b1907f071145fe299917e96e72dcc9178233044a3a82917cee1045a39aa916c52b0a720472895c531225548ae0788060a1a7115c8694615886618547cd51138a6e13f416b83389ca303cc72881209d8714bc8894eb99d72101c2078ecc9d733b0c2058f2c8807100c2038401081e3b12201c4031d72102c791440388060ffc75b522988ae0182913c3c50772290a244c4890906177422252258ac6480a911c0510062020a459c0df1166429a44ec89d214d48862b4811b023a01f41b8521f9d2e3c541c08f66a43b23a40ab8982a1ef153c87b521b927a055c46d5219825e0fa48fd52158ad235f406f84790235442627284db12fd208e8ec86e307460b243e4c8250f120e2a36fc4f50b221f22038c65f00de1a6c28e88230ff101be3629108800301bc00080708daf1b5c28f86de8f7f138c30787bea4272034908d0ad23b1483e362920b8cbe1c0c86e89e0a0c316442a7860f0866418436f50558d8e41542a85209815e3f5a902c0f100ea046a10bc2170422027a901cd7d07121afc8b851038ab2164421986b522051f2e32f89568713037c28c43178d8a153c36c86ab062e0c641c483148be3)))) (q (q (q (ReplayFast.packedGroup 6 0x31a63088c1c8e47183c39149ef820a04243df49ed86b641824d5c43313d910f66a3843c8d571c7421144918102112c248833f001a1aac4d586b10c2227bc60ec6c50dc60f444104a778d8a29dc75a46ab8102124435586b19fb631545bf46ab8102124419f844b0d8a1aac5d191f716711aae362800d067e1b8c1e891d3104e1f3c36e8611157a47dc54c449d8b6616e430f449191a21ac42488361093a0aec78f449d89221ac4040849d0d2e0f746dc46978dd204bc1ce8fdb0072496224ec361089649ec24e8697057a2a92248c0810d56124409783df23f512462258f3d0922256a355c6b101021aac09786e9183a31a420b8c7118de1bd4123915c98d31ba4097839d012208ec6344c1d8d8a0f6460e46ab889604fc93d86aa98d304bc6338c6902460e7262ac6e9025e0f749538efe8d631ac4468431787a21b8c8e988270efe1f3c415882501d60c5a60ecb1b23ee2bd2358c6b10102434494986c524e5218623f86248d6302043588353129a020409f86b108360ec422583e31742127609386e323a604144128829130624ac7ec86df0ffe164433087550a121b4424e849b0d291a5e225813f122e2e8432786e323a604144128829130624ac7ec87ff0cc20a9c34b87548d63106c1d8844b027e1aae5d084918d8a039c09386e323a62094413882b130621844318fd90dbe1f3c3a484f5091e124493481430f561ac4355804d08de1b7430590208f0b2b9c5d18b1b0cc2193c10382a70f092fce36291c0947f1ad45d189fd94162e023c2cedf0f0a399a402cb5f157a18446b9466f807e403a293caf515922ce414dc2070c9e3072092c08d017102065b381250d52020414d812f1fb61ba485f80e1082e496a14dc081024a1aa409f829b0df21bdc20c84170dca1b9c8e88bf901b60b5c6b48c990cde193c93d82b9122d0a6e04081250d5211ec07080db0a4e0a6c20c83690de64124940893c853702041238081024a1aa423d8d6901c2245c807829b082e42346ed8e7d04563cb214dc1250d5204fc23d80db01c2403c451906d05ae02046b484f9083e0ccc37690270cde49ec0cc893d00462fcc7dc4081824a1aa4040829b025e3f6c37490bf01c21bdc20a873da3ea438a14dc0810e7a0a6c09286a90dee1b9437c91d101b60b5c07086e7010210541b489fd013628fc81c817d0fbe16c42db91050bbe14c42999241067a066493d866d100928fe04d86f70dca474406d82d701c21b9c1258e31114603dc9208199067a14c436687df223e44142ee925093fb245c0bb90770c9e39c456b429b81020a6c39ecd6b16ed0a6e09286a908f603840408369209224f414d8415063636aa14dc1250d5211ec070808106d2228c49e873d053a026c92080f70ca6108437689fd03320a6c19e429d8d9a1b2c7e4429b8332036c16b85bb0276423c14e829b0b2a19aa4fec369067e04fc93d8ba11e3e1b14371861123a6209c3e786dd0aba2342402c4f3156e3e147c586831d9d1cf623d80e12092036c48b906d1e9249f223dc51b20164a3c8b841758d8a3d148e94081824a1aa427c841b076205d40978fdb21a21ba41ef80e101b636e436286f7216223442cf839f0aba28bc16382d50136170c920847b0dba182430880811e3d11ee073880d0ef60c544a64081810201dc102417588360ec409286a9027e27f406880e101b6201404d847b18aa1bdc37282d7047e28fc39e809b01c2219492080f702e928fe93c817d220a38520bac1750326447c36683388e7b36e41fc88a324821cf44ea89ef147e278a39ec1910d8a04fc2ae873d0406182436e880d215a2e8488d894c8e7b039c0318a750216196439e90ad0e0531562cf847b824a1aa44fe80e1100a026c23d86f70dce4a5c293447b88f6149e6b5893c88f7049435489fd01c2201432a809b01b6106c27c83e310ca490407b847b24f224f462a85611e3e35fc29385fd213135fe78f8f351255315655b8625010a2b046e98ce903823c7a23dd29b24de064c3ef81fd03fe11ec8b849fd9afe3b52402c9170c9e20140bf900f220a177c94584f31fea27f2402c1250d52108c40280db122e193c70786ed1146315427c802320ee2fac7dc4e0f9c1e24f283fc6e7043d3d263769231255d3d163088a769e6b18441558ac0900b49dc76a412596ce0492262c55f0a3241fc8ef444188f2201422042cd9e923b043448f44824b049407080db098a04bc79a86e9253a0f7492d82cca53b1ba4097928d24aa41d4624d0bf0dee1054120839c859b3cd426286e9025e0f741cd831f06420b341ce8369024a036c07084f92432024483b90d9042a1bdc28886bf11463c7c01185c5125611741ec82ab1892151a946c6e9073e0e6c85884150de93cd6262812f024a036c07086e91e6a49641cf839d07ba105c83a90be9e6b1314868841b07be23444a68fc312563c7640690ad1039131695684c506d20cfc78e44c5824a4ab4070813f251a35a42628f4b082e4acc79a44c59ad23f8c288903f0d7e1314622929ca48b491491a529d9dea3cb46ed82e312791316378841706664ae493c82bd03c24a7c48b84f3098a4a7295cd2b90c9e245c15e8f1ca57304fc7998c9904ee49ea956c13f1b72469c5d092ad12792f862ae80e7021528be04f907722aa02342ca8beb145e13bc8848be0a56f0264110505b88ae416a946c41b0762) (ReplayFast.packedGroup 6 0x7fe15d81df238a07540f0927b231e13cc9448f7d1f0a3cbc67c8ded1e9e11a41778b4c818302041c180dd01b203446dc80c103fe018c1c286c5062e01d424f812f0dd224f42f4809b0122186e92a839e8bd3034445990a723e222841a88888893f02046dc838301a203041c286c5083604fc1fc824d0936127c293c6cb16bd127e1ac91f11305126e5528a9f01d6186a1c2c1ff0182020420d83b1070603740688db921a20f8c2938075065a026c0bb893d0122240c3088359070a1b1491891f10f090e166718916865b034424f88b3113a153c2c8850b0f7a3f64856880f23262edc5524317956e18942f484f325120cb47af8f3b24fe0e120ffc1ff01020e0c06e85270ad23f7429c853f01e20c5c37491771f7244e218bc53f0a720394060808108360e0c06e8db9027e0fe40ca824d01363ee40bb86ed15ae186c24d8b5f062e2caa24dc49b1416354c568461b9532282c54f4527818202041c180dd156e18942799289065a3d7c79d927f127a0e161778dfa83ff030404080f31fba189455b81ff065b13cc9448f5f1f46149c79d41ff8706020407980c11fba189455b80dd24fe1bc427992891c2a37ec7af82ef1279065607280f11732429a060c19501020e0c06e80d902760cb4031807d00e6030437481ff073e49547d9809b070907fe06e80d901a2024401188b30f7e229a060c0811b720e0c068832d00c601f42f484f300e6065420d80dd01b204fc84083f91146126c853809b011a024406081fe8bd32d7c3df8b4c89371ad451f80eb170107fe9448f3f1e263d9416d893c818313cc378903701822f9c14a8693164a44247cf860f16ea0d1c5a640c183fe030414f432d832a020420d83831b720cb424d86e907be1bdc2cf820503fa17fc2ec81a70c3a03c47ee449b832a02041c180dd1b72126c2b48fdd01ca14e429f854301e22e642448c7122fa186c30c90a7223e3ee224dc0810836065409f83f9070636e419686c50762037406c84f31146126c2f4809b011a1b6c337817f0bbe080c34982950da22c9473e46db876207f414a8b2513061ad45958b4d1d5e2d6a2f4c02322fe0644090852f2456028405a91090bd21ad49078b5a8bd3483c5e0449b89e6037406c80d10936026c04680910bd219bc0bf85df04060a5459287f48bd32ee410281fd0c1217fc36a861d101e17647ec8b730eaa2b9a24dc4f3004645fc0c8812103fa286c101852f0b3e17e491580b50fe90cb609d841b01b21bac83a832d07be0e7c827820503fa4ac430c8fdd01e2069a196c6eb01ba03641968fdd01ca14e429f80f11732432a196c41b027e0fe495890370bd2026c36088a30b76008c0c88a1a832b02041c1841b07c6471486880dd1b720654196807309e6127c04d849b0dda167c04f8a2f011a024c29a84cd221231ac63b852785e624f2265c0d905ae429c04d906c865b106c1f191c521a203cc06e80d902420cb472886db0326126c04d849f91661ad444e449ba0ee1e1435a8526832b02041c1849b1b7247145dc841b07c6434406e80d901a2127c20d83e3238a434407981210a5e0cb472884f3032a1b6c37b85850dce19b426587f5a2123ea47d386791dad1b6e296852b0dda228c7dc926e865b0b5c19685bb1435126e6dc841b07c6036486890090d5247145dc80d10936127e03189830b22142c3df87bd172a497c58a449ba38a037406c92b11ca240dc2f4819301360e143604383810236e409f8fdb23a2046409e922d006215f4095812d07061aa437b859f11464554123841b1c1e127c1fc824d09362adc3128d73100a2a64365cb2b16720c5e1a88316893f106c0968587023200c407983e3023a1b2c29785691fbe13cc55b862500aa13346b99109131a2a621c1c081027a04b409585870afa0464018922d23a23f6c6dc8383082e455415e8247057238c437b84ab11461d2c24d84f3156e18947c48f7f09423e121c1c081027a04b40958587023200c48e88fdb1b72106c7078e310d8a0b4476a86f7209244a485888a30706126e2b4920500450e0e5dc84f3156e18949118f3f0daa325c6c08e091eda3e8c6978f991d363c5c76e86db101a00ac2eb849b093e0e0c3fa4ed58102106c7ed813f07f2474409e8e0f0b0e15f408c8031245a49fc37891551146092c14782911fbe015c03a84d309e62adc3128e7da2123e7a718c119006244ac079811d0a5e15a42798ab70c4a488c04184cd00aa442419c90091f45383e08c803100e604b409588a3004536e66be856301be42ac901842b087648147ef4d7f8a9e45d26b5c00f013d15ce04686ca894b15cc2524d0781d64302637c24310311b2e02880b88d630cec19986cb05ad124606f8d7d06de046403e8037245d020604084910d621c7486b8565087a31bc31288c90e46233a637c71d0b4e135486b8565001a1fc4355841f05460aec1d88c6f137e26c433086c50c9e4912637c60f0fee22fa3f8c00d25411ac686b871d0aca10f43f8833f001a1ac4312855d24963e6c64c8c1d0866254a3f8d0d70aca1c742d384d50a56164c35587f1010a18949258c6e8fe3107c1d882a3087a0af415d91610fe215746838d6913de244449189530cc23ad488592349ad325bc34689289a0f3ce473e8c9908662444491820712a532664b789590c1e3072638c47908ee0814021c043231131be7a381091a0d)) (q (ReplayFast.packedGroup 6 0x1ed4293c5270ded1a4e49a860f086230740688fdb1261192e0c783850b22153c2b385a309aa141c32586c522ea1b64068880d1fb642b48ec89528c970e142c8854f23f21b141e291750db203444068fdb215a1c0c8ec87ca8c3b24cc1a389428a0f16442198506894b1ef43e090ad0f6e129437f423f847e41da302c22322a90cd61a386c50a9e164419a91748bd348148c545a986b21482283c60f0ab2141a1c2c385127914768ec842f9ff647f21c5c3e91d090e160c7838507161b141ab842f130643dc8f8880d01a242b47ed91d912b510be2b4886501be10ec9028fdf21550e2e362835712e2440c9128982865f1b1409383d10dc630748e98825104e1e243e786d505e60b841c5418f810210bc2d480a30c0a23341e2818f0bd2136c32f86c50e0620a43dd8feb0a3a209c3e78fef0db1063e0518605119a187446484db0cbe0f14362870310521eec7f5851d088e20b43cd88270f9e482c05288bf014223041ab86dd0db2184435488bb201634140c7832f1189063e460835708760f144188127104647f446188bd1036063c04d8479248203dc030461d878a1b14466865f22f2273a1d7c127075d18160518605119e1b148fc88c90c1e1ebc4604605878a028c30288c511820d5c37484f90d8a47e47ed881b1192038494a84d521aa203440790ad0f6a474c38191910cc2192445f86f724323e7435e8fb28c0b1b148ec88270f9e47e446490d50bd30d5c46045a9810210bc05188c68ad7159427485a88a4f192425445078a0e1f047ec8a21101e3fc2290c6110dad132e1ce84c58c8a126225cc60f0a2912ae2af8518894f0b1c7ce449f885a4192051c15301450e0e1ad83531641028e1c180a2892f06240cbc7370ecd028e051893324d62592051c19701460cbe09784f90b261ba42c59177087615948fc813d1f72036c011849908ae18e432286f7073a0e7c19790748863164430791e30f5a3f64291880f21a90cd60688fda832f0e0c0cb893312be27b44b24197814604bc21880d10dd2164c27c858b01c23f4c8bb80e70aba257c362860f21aa203440787290f7242b43da806300ce273c47c8963092e125440d9241013e12f425c83350c921bdc35f86bd0b8a065c03080fd12863ecc40e8f9d12410cd619a84a70ad646f2218c55f15061312051c15312a2028c1c1c35b1265028e09380e70aba24cc427884d0d8a282c37183d1183a47dc4a191d30c1225944128827105220ac2af881b0f6a1f3c39f87ff0e92135436c81430d521acc356860f0c1618443ef851912be23e421880d123f211e45f08963008e197c1c180a31242063c24f91eb246a192c326890f0e4e1d7c15b8771227e0804106823f1c2d127e34484a6893708946f44463891e1b7a217c13f070a054c63f43af8dc615dc8ec43858102259a1c1c4db014a050c3a38662866303dc82d432d9e560bec6ec40c19ab2373477282e91acd020604091dd01810c4e30281a483ff38147a181ad1ca9074e2de85c30d9e48da0cac5b70b7a18720c0c42f092e429a0aed2590572436c15040c78b7a10b42e0842f237d030604080c10302031c06c815d025e42fc37490752281057604080c701ba037c0c080c101a21b148d38195067e0dbc0ae849b0dc618448e98c1d104e153c3bf81d316bd065609f841f08460fe412682bb0572126c0bb81950a4d074e8f885511701031e0c080c101023f6c09e85890dea423c09582d1018e0dbc09691b1093618440e98625246215a4902846283a7360c7b78f1906623a720c0c0c101020dac07990ff24ba107c21183b107c6031c068818103a63f7403a838483a710f455b86251e8e074c5af87231699074e1ac84ca832b034426583591e5a376c17e82e31e9640fc77a418186d6031c92e90ff238a13cc21e92891f2e3d9c7a081d305e60b6c7d6903f1e29031e2118119027a48b4018857d0b12455412386f481830204060836b018e3f6c06c929c818f0204060836b0d8a0dbc19f849b0c22031c06880df02ba3074290854f13fa2d7a0aecb3923e22e8a063c3fb010203041b7836b093618448d384150832040409e812b05a2031c3128569240a228c7ef809d006200ec918811b177e2b5c0728ad114162b22063cecf1af23c247a882af05ca0ebc0ae874f0f210306040838301b2030420b8181018e04bc374839d073608ec92a40c7810236e41c180d10302031c36280c1082e0374840849b234e18440ff819500ea0cb404d8177057e0934293835923e2373c0b48ae6832b15a415180dd1fba14e429f8543032a122404d84d509de0afc8aa92090dc2196488791d2818f0604060841701020e0c06e8db9057a0aec25586972102228c0ff856900fa3f7429c853f0a86065424484ef092e455404686e50dce134c8d6866d0efa16c406341ffa31e13cc9448f7d1e9e3cbc78382db03a72d7c2198b4c8303030420b82a301020e0c06e80d901a236e4079925d0d6206040ff83131fba018c24f82b902ee24f4265861106b2074c3b488150dae1ad45d18ae707a205a46e744cb957a2a942a7859122d1127e040925d07060364060841701e61ac46dc81ff06263f7402a927b070b0afc04d832c8627497406c80f30d620c4c19b853102420c5e02a8a148627189455b925d01b203cc35880dd207e0b5c2da85c30dca05f437b84cb033249ec49e83131e61) (ReplayFast.packedGroup 6 0xf7c10f4d6389860e62390c7210fdd191e27d84fd0afe16043234d598942119c21a4d538446195a347c68f0c49350e299832900b92dd63848b74965f0b941be9227165d017682c81a500ba151a257c4af124d34de20982c28bf708b42fd4d2f9a8634bc69b82fd05c6358a6a1cd431aa6379c1768dbe9aa70b9417f8dc89a8734d469c82e71a8134de6978d5b05d635d2697c30105f60ba47814cf9802e004403f45fb8ba205cc3a8876b0c5a1fba232c5fb2112119264cc1130279325e23e862498ff1754180802b02e12d6e0148b5b00d531c62e6817098d706b40b840078312001c106470587ce1c12634c56521ad319686e8eea988b429c3e14c3f80a21a12600c0b7226d2fd626d920a97c30c6c1684bc192c223940ab89789773486c4994bad98fe231a5d1cba3175a350c1728dca975b0bec1718d64974737a46bb82e91e092e6e67b84691eb92e6622a8486972b007c00a809e9703179c8b84b7f805e1d4c3d0815f0c9e10d224ac49509a52dde159892096eb1c443878bac96e7136c9074ab787be2ada5afc58f14a12d6e60a815e969b092c37b8fcf0dce0882528c55514a12d2e81c817d0bbe121a448c891231a2bb259ec0352095086604a8218953f44f409487c30f022a7a59cc5cb0fc210d43d0875e96532ca46e48f0305de3bca594cb291bce0b747954b2985b60b8c6ec499d8232048406e85390a7e03c44ce4b25825e419a4edc9db18892c862cb915295231ee48568a908db315741af86d8962b0dac87f4aeb8b1204ac3fb4ae78252436c0a44ad7809609640c44ad19b5a374c0db8d88959304a40a6408187f602045b84abd8d920c6210dc64304352ade15c841a956b1b24389880a95670f0c8e04aa596ee0dca500c12907c228047ed8a9f96963bfa548c4b50966148c8ac44b78e06437425b4a3f9ace35b417e8d36945f191410e4a218242106c02a81df0345286e5bf83728cc7136c331454d8a9a382a50ac569240904c60988c009407191495b446d8ab211b21c6c55b071927f63878ea693f3153c90349ef8b323e824f6c1e1058527a6010801501c5276e00a85c4939740dc33786f6939313fc27e82d4935715a48be48898aaa22221c1c383139a0d1c4ed46018c021b3a4d3c03b047d20460508810934313ec815452186ba14824cecfdf0b1526363078694916731dc1158c2c914f3dcc74382291d9517a6079836d0bd1227635a919c9113163492b4191832248aa057c0af24d91fae3d087ea883b0f8c1b4841c909b0664915418f8d6a063a3fbc53901e2432a155c2ab0fed116622c85469047163c94245a98aaa163435a8aeb0b5120863718790902b14c48c24805826e455c01147f58c2244623e5c4e524a511be4f7846e8f831f044d0835913991f061ad836115211ef601385d102e11ede15687f687830ef41e047ad8c1e448a3c8c6c510411e1601f81768ee326ac4f4476986ae0d741af899e8eab153c35a90548e9f01c45aa474980e22e6a3a3c07113f11cde0388a028e5306d413847238566184422046df933a02944d346db832648a236ac61105661a6a365c03f24fd1ace2ee861e830703ac1e981828d5b209c3e786d48863138c218469780a2008a30dc9cb20de44fa2f4d101066d0f061e08af88a33016405c4507855a22fa253c12f2155110689286d6870b18443078ab2866b159c2d1433188760cc4920418f89c6141a040c34d06ae0d7c4e44071831e0e142b385a300e235f406f85190856179c220811b027a480c096843b22fd01c6038833501022592038c18f070a159c2d1833500e21a5c2f492030d660cd4038818f070a159c2d186970bd2480c362812f1fb6037406c861b129603ac1de896f21aa20343bd90ad062a207425345e9831e0e142b386ad1afa037c21d842b0bd11ab619a8071129603ac49d86ad14162562356c33500e2063c1c285670b4647e426a894b077a164c040812f1fb645dc06e80d90c3625f4907809b01420294853892900ea03c486991808c371ba483b861a894f129c4944697867e0d341ab8b291afa037c34b8d7d245e037c01b81188d2f11e408c4071866a063c1c2856701e601c49278697031e0e142b380f300e2493c19a859301021ab41b6811d024201cc35992190dd245dc8538fb901363194160840b187d1ab60c783850ace03cc038924f066a168c26a86ad24321ace4b7855919311ab648083c5056635a234bc35712751a4e3078ab480e3063c0798335070a159c2d184d523f2471490a8693120201c44be469386ba0d5c54b464b87ae2fd21d7c12f23f50cd604083af0c9624cc4a186b501d6282c19a89508c97063c1c280f30ace192c19f812100c6047406883af01021a4c3df895e8d27063c32583af01024714499835911f1192e362818f01e60ebc2a783850ace168c26a80810c961a4c0688fdb023a0db434b8c1d0c22183c5544697970e418459746938a9e47bc2188b3c8c9702040c783af0a9e471432588f918d22542325c081075e1b142a78fdb01a247bc4994071891e0acc3088070875f0ebc1a68357125e063c1c283af067e159c079812100c60474068835d069a0d5c32587bf1269192e0c788f3238a24ba1d7c54f031e0e142b385a309aa192c35a86930c961ad4354859109ea063c1c285670b4613548fc86c5078a24e4247865f075e1c0c49888250dd2))) (q (q (ReplayFast.packedGroup 6 0x28c2596c7350ec92c9e14190c295ef0dec16c4af380aa46dc0d2808301e643d24f8c4690052193c59c489f805a418a088c053022201fa44dc035238d226630b89f100d9225e32b86e71f71225635382d69013141401680c50d3a0bb4404443fa45e10fa28cc2810a3122462eb84370eb6057a36ec71700e102ae05586dd12791c4e6b48ae48dbb1b74385893e8dbb1c4c44886dd227a0ec449990cf125e1b24411893691231f0c06c80dd01de3f44421918d12351c4e36e871309b224da389c7130dba1f0c06c80dd01de3f44050913d11262b943eb8a910cca224448d48938f86037c07a48918e262b943eb90ad23da0fb4448918d2236224a36ec6dd127120861f38af68dbb03bc7e880ad1306210c62244b5825242aa055c4b50156159c077924f113635fa25ac0ab113e4444383833501de3f44050913d076247e490a8b5316e62d62055c93701de159c25a91f90f6e477444f86c522221c1c89e80ab0dba2cb45a08ab315e51b760778fd10ace4444383889f0d8a12d42c886dd23f21edc8ee80ab0d091b7641387cf104a3f642a78a1500a235cc02d80d1067e14248ad86dc815703bc7e891ed015602c485392208f6f3f442cb801b003e074c8f680bc896b227c25a8895104a3f646bf88991766225a25ac89f0a9e0cd426a91110e0e44f41d891dd096a2d245a0860f0f6e2bcc8f683ed164e2cd41a68820896b227c19a84d522221c1c0778fd1014244f41d88b2d10521eec5b9865f096a11245a34b2d8d8a0ec432f8702913f0cd426a91110e0e03bc7e880a1227a0ec444f91f916ae2d74247865f17ea12cc36487bb165a20a485187010dc62cea44fc89f1aff0cd40778fd109da260c0568c44992b19e43448c94912b03bc7e880ad1306165c8ee87c301ba03640119177112a47644494bb38252437c2a64aeb826a162a31fc63f0931274e38c89d2956b163c26c8dca90bf04a41f0885e942f0f3c1ec8a168fdf1c244824267879e0f641ea8a17219e2a72003c5f50c5e099c00345ada07a1dac7fc85ad0fdd293638686c50e0528fe7bc8e8904ce391251ac3570d8a1c3435a8d7e940327247d986a70b15261603e8fdc930703c48b5497789fa0b5a4b7c0f30676048418b811c92cb03bc0a4494ba48e243c15788f8877723841dbc07112c1025e04b80bc876b0edc1dd8a53076a28d21ddc3b3077628da3fbc61312e50f060788800870b0e14482861317650ede1db83c08c3b18744b4430f870e098c1878af881db03b43fb463d8c7a12ec24c493b8d8a43da494c145254524064808fc11ebe19cc7b049019ec63dac3438f70889b2404246844d1cc124066d78de30452366a474cf2d1bd206b472247f38ac6037c7ed8d7d2156046408e91c9006e2baa356c6c50d5a499a3f5c1c50372362a196ca3f0fe60cb23bbc2fd1b790b2e1738b288427084c17082f71b7d084e6e682eb1dc9083e0658fb307ba0b5a09bc023026e084a005c0250b9211a428284370fd6185a002c0050ede083c001800b0595001680087770009233e01390b920de3ec23dcc0ef229d148e3dc90ad1fd6148c37e485f827a1c6601c80c881eb03d44b28719127642fc37486f50bc21b0435186e9025e44ca38cc0f512ca37644678719130a217c308890090bf24ec46787190c12166442f8985149a252c3638fdb01ba25dc3078b7d12de1aa42b4807d22fa44347e748cf930a293455a894a8e3326142aa8a4d12961b1c38386dd101a42b407a89651276217c8f388e9149a252c38383d70e3224a41ef8d8090bf233c49d80f512ca217c38e898302aa28044744dd98e3a260a526ca4d01ea259449d8c5598aa3f6a6b2c36b21a1293607a89651276479c4748707130a1c744c185551bb224a45268d649bb303d44b2893b07ba36061d7893a9acb1c1c1ec871886870f8420f41838686060a5f9c35321a925661f3841a927726143848985127623a44ac8d810aaa499c526c82b010e2e4c4bb493b927603d4867896492772fcc49d88e901ea259442f90b513062934385898492772fcc4a5893b01ea25946b291dd130535964ac89850aa21dfc413871522352fce4a588cf01d224ec1a2895905920f2c36483150efe209c88d870913091f2616487c92235293689e83b114992ad61a3893a949b03d44b291dd130625dc2c78959130a155437186c51d611c665f9898481eb03d44c18159119e48744c285550e3244f41d889771aca2ad43628a4d12b1372e332848f09623baa4bec13512f9359607a89830b1e25da07acdc90e0e03d46b288e89b9303d447485991b032614038897692fb0fb47ea40f581ea37244b740f5930a1c5c0948d81129647e44bb897d077e2dcc050814901ea03bc77f4dc9930a36044a58717069a1b1c86a880d215a1c5c09486c715664764494895907da47ea6c0c98501f647b47dd90a312520ec44ac91d90e1a20b43cd8d81119e0d7c1568411074624ea6c0d0a312b226148ec882d0f36209c3e7870d0d8a03ec7dd83b112760e8c1ab8d808d1b0ab43464d81a1aa10444b782b31b0135a654887d6956b2ad46b488cf243a0fae1f5913c956b252c4c2898312ee139436483fb0b1e15541a6871f156a2df437186a9217e25626c1c0fb1f7510be217911a9b0347144804d7381e201d47ee4d6d9eea37a41168e889ad305644c14d65a222054c467421d843a) (ReplayFast.packedGroup 6 0x15543db928302b221c23dbd2110fad11b6224885108da1c5c22488ad09d621742e085bd0cd61c7c32f8faa8e37170c2db85c10b7a3c0442e866b0e3e197c7d7446d90ba22dc38d84df116a2b943eb90ad136d112642884490f6e11b442e47b790ba1edc1dc88310cbe1c5c3fc88548893214442e844908db22a438889b710521eec4e788aa8893214442e8717089221f426e923b10fd112642888a502a62174418860f09ba112438b842b0ace35f46e491d90d8a13d423648a58b321b744524a2582b221d24fec1571069271607781d29387477c81b8d04937f0a5c05e49bb908e433c41a483b81de20ea3bbcb2913761ddc10949bb96520bcc109483b803e006c41d434986920acc20849b787721c024dac0fb003e006c8f680bd1fa126c6074919f22351c06371865f0e0124563748914934304bc1f947b78ace03bc3db49898ac6145a48ac597026a2682447c59322ed222e7dd8fd107ce1a120f9c1f3167920ee89e8fd110470f9c05e4821885635f23dcc5810af6151a2a9c281208914962e48469113d14267ee8569224d11be284846f0aa60f841f283e7076212d43dc8aff16162bd44e287090a491ee638a891d123e15545db882b010e2e4c41189c08a1314242a9c3e71259142623783e107ca0f9c1d887091042154c2848aff0f722c2a284c0f50d8a1c241f283e70762163441d86e3176e202c4fe8825104e13544918fd90f9e1cfc48e8fc30a2a03a41a987c30c1203448da85088aa70f9c23788210e120f842a9888b161520862aa854f1635154e1d88709176e209c3e786c508de0f941f3882116362bf44e187f501de2a341b78985162602ac1a3855290430ec43848bb7104e1f3c1f283e7123a227448d446f98d20ec4237882107ce223c38483e515f647744df852515e1223e1f3882118d22c5a410c82107ce1c24496482187ca0f9c48e846f2236209c3e786c90762223c2928bf31041223e237911b104e1f3c36483e507ce223c86a91dd136d223e8ee89c688df1c741f083e507ce2be42ab8b09222e1b242b3856513762c34582870908dd22360468d6b0d09222e584883b87ce0f841f28af90f86034436a8aee9047149448d446f88de2c1a3dcc52515e91ece37181748e4f05842fa87268f5f1ebc6b3810919391ebe082810319cd1c4e30884df14a11a360fe91c30409193626f865f0e25156e1e585258d921ee488d444f87aa208a18cc60f0f21034e069864d0d1a1ecc2c9844f0632159c07781d308be35fa18cc71d089e166445e890f0f5e379c2ad891912260efc30787f909c61e4433083190dc6241c292890c8f67034c32687b3121e435c2998ae68f670fec88b85331f763f4429585a70b4a164c2769161016e0fc23d7c34b069a26d2346c0d3121519362cc864d11ad034e06987b323da1a342af8a2d1462113c22f8ddb14461b142278de70f5e28a2346d1ed14621b143468989089e164c6f390d7121e0d7c86a880d215a476451286e91fb62f6441cc03922a91a366f391dd121e47b422787b3144628c41ab86c50ab2435440690ad23b228940978fdb21560344516843114510e360d68ebc84a31704335888b111e3bc2069c0d31232094448791dd219e26c44c44251917a241c19a84d50d1a113a069c0d304a22cd422789070786379c33087f881a70944483890f0e3a04046f3844f0aae31541c68ad915d22b2c0698eb5104a3f642a68ae2871b155c1c686c51bce288c5168a2506b624ec87091ba871b1b142ab844f0b32379c073807110720344563838d15c120e66f3813d1336162409586f320122e8c563438d8d6a0d6c1c6425181f63f44483825109aa19846f3844f0b4e1c7448783c312321fe6362835f25522932128c9070cc2379c22790a304321fe4487871d07ca169c6b18f951d4a0f3c128826315b23b8c72d860f21063eba3fcc44f12321a361e1868c8f73475407482c9216d1b5635a86c7068e27e2319c36b232d11b62368826889f244422786330daa1ece2cc864c8dab235c89e83eb0f720ec40508de71226242c3648bf523f22452326cde7122601c448c4633889e4774488844f121e16648fc8de71226243448c89150dba0ee45b988d70142461a293c0ef0be1113e22789108a4b02dc89a444f917a1594446859923f2168c26a83199bce244c48a891900e21b1432f88d7063242b4548870301420ec456443198d8a243c1af848f1bce20343d987f9247a1b6435483190ade1b8429343198d521834305890f0cbe379c36a88d70d8a123c41d88391ba245b441388290a4a113c3bf87bb13c202847e88ac901f60ec44858319062a1a7431986490c9a1d7c0c48fcf049a0fc2319c65f091e47ac1568ad70ebe1d943e68735212e18ca4d9d06f0fc12236634888c936316646f389b300e226d2446c9b10b32379c56f888d144e01c456d488d95be22346f390cf10be2b3c56a80e914162b126f3c70912312e0e5c190349bb728c43078a269bb311fc2794dcb81e204826dec3e3213d36062dd86cd05ae0cda6b4ce370386388265fc7eb197d34767118d1d04ca3982681ce171c460e0470f4bd989fe13e42c18efe97670c8c5ec4b598066038a5a9c1131fc6121a4f4c9e90f852d267ed87c307f12b9e0948ae7007204f25a3c4331a050ef636480eb077a0e8c37182c921e52d06500839e9677155c0064b3582a6)) (q (ReplayFast.packedGroup 6 0xecc604819b186a147c5e581c5004e054461188ad115230cc0b587570eb21e1c3c7873113da30c43438c2d10ba2f5c02382050c1e01aa102c3ab06f613f427f836510fa0c1c1f8820487fb0c1c3de419b82a21a34204819b027e0ecc6048417184e05041fe8bd68813066c32c81510766302419f857f0a6a14e42958c3b0df6309c204851903c2420c2de8bd709a62f2c09081c502121b7a28cc51918751ef608483628337066c0a8868d98460ecc604833f0a7214ac161840703be2f2c09081090cc226f2204c15118460ecc60484090d1a1ef42ff81e1213e2f2c0e28a8b0cca2ab23decc310da62eac588468d8cb20ecc604857f0a6a134c84185198cf630c20cdc19b184e0544330852b082e445c58e8c3a833719640a885830b0214e41d8839d0296066c1e78a3b076630242bf853509a60ff604685188337198451b4151876630242c185810afe14d429c8283050209fc2698bd7184e05441ce819b02821a34533419b8766302413f8281184e2f5c0a083b3181213f42c1858104fe0e7427f8c23184e0df460f82d903360ff415d82b90a720a040a885350afe0a0c269868d143e28ac0e388a9213230c2346c3b318120a0c32f8c3487fb308c1d98c0904fe309c1fe85830a720a040a88bd70a6a15fc14184d3186a0504184c65f14e5081661383fd067e14dc29c8c1f066e0df41848b6480032f2c0138c1b037e22b419f8167040a000461987bd04661d643468731008a01a2000c3b3181217fc01388ad09f244a42ec8c2b0bae05c43ac87311a920002346c1bf067e059c0b587570ea61e1c3b98363056a0c1c126868c937f117c234918f185526de023806a87670ecc456c2ef18450ece1d9830b183e13f418388ac87670ecc61148b78d2e2f5a1d9c8b70eae1e1c0d684f909fe101c1d9836317ca04048eb43b3880e0eca4dad1290d0e30ca45bc1ad09f222dc48ac4f90bae17446159129186522de635816d005e30ac89488b59152308a456c4ff05a91a5e01884fb09fe023434b48ab9152300c1178be8915308dc1158c32914b14ac94848a382a601a2450c5b10b6619b244ec4f90b15131e00d801f01710c9619283270f710cb64b584e512e10be62ca8535098e162a165c32d113a0be469c82f71ae9084e165821316511dde00c801d01710b2e1658776913f176c360489d865a0be417782f31a812246013816b111f3054036488b830a1db43ea43938726400a28fc1df0a3d220e156892a90ff11a421b487d86ca0eac1838af690bb02342618059137d15162a28d42895f0984257485580522ce2423c5d716fd16a638a85a88e471c5c3914523805e148a404c5d310110ef61a083bc832301cc0c8483b805e22422e7c5cf1ab11ae617586b890631c44559467189fe19c20dbc229036d208e20a8b3a90430a545d940fd8ba6227a03bc0fd00ed031e063807e8f83090c80b44c5849221b204cc09909891da604c8a2e80df1c24037472386ba1c8a218c54f08611c6e38491fe8dfb1b147f346db8e122dca338c5392225148638b85208cd7153c44e464b8ed21f0203bc0770db5170e1e2864a8b7b17fc0f38dbd17cd16de083806c8a47175c52d815e8a3f01545934297807a44a458091a8839b0a5c63641b784a6022c5f141b3836606dc33881cd0396330a0dbc1b3197a38840e78e36836706cc28f81b5036e33a228fc1b319ae06f475e41b3836606ec0dc8cda871b147c1c68ad1036606ec6d9451f8a3e35a40df81c71c49147e6c48d87039a363a1c6c1ab03620e32258c5970b1614e40a5430386062342247c5d11e21112e2b4807b0235061e0c38362885b03ec35843b3820a0d8a064c129007e1e042cb814b227614cc07189d7019109462da912e80ff01fc12883b302ae21921d9c2511146214203fc88f00fd094641a891500ff01fc42541d38cbe1c443814195839a071c65241478b1e123c25885230dfa1f5c28f85a080ff01fc43440bd8d8a1554371870b22f501fe0ca88a3032a006c03f883521ae14cc445407f90ba01fc44187150aaa1b8c32f8dd11056021c941887e80ff0ecc0ca90cf04a20dd40ca90cf0b2e10b40e9842b164201fc211841b0dd6051c3ef844a80ff06548678597085a074c2de8251003600540d285c10cd6007c03f814702ba02f203fc37b032a17045fc842b219e165c21681d30b6e16f4128861f0036005403f877d09e200842e182d910ba2b24432841713de137c90f4251832a433c21685c10b7a19ac1bd80210b860b6442e842b003e16dc4f487df16421bac7d0871b0846107c8f082bd13b611bc12882070cca3a9238dc19513d23e842168b2108561f7c37086eb0d52433c2cb81d301ca217419f80410e361554410842108de19945994821803e006c15d8413017a2b2238dca0b1141112e59086e10896217456483b110ca137c38586c5101611b62c680f4885b065400f801b0a663f444118fba876720ec0cac851032a21a438d882110ba1c5c432856510aa20d4423846d069a0ecc418884701d2157459086e10aca10ac216870123a21e4441380d10c121cfc8b1810a90ab26d441a48218dba216238dc19510a21c6c3db856908da27f23dbc15910611c6e42889b513f911b62cb89c48893445c3758b20832b2144224846d032a22dc4108a24832b11b42158d7d10a211240ca87b7178a1c6a3dbc85d1f42) (ReplayFast.packedGroup 6 0x30b2062c4fb09fe01bc01b80550046026c0a8400982a2088c015814b1862173418081730eb21e943ab87390ea240f40378001184213f427f850501fa117c06b81a903c6302406a8009018a44fc82b8c1e829701bc0a882230002308427c81fb1d7630ac01785d702962f940b68c390a0a0c040b987590f4a1c9407e845f01af021408080d6829701bc27c800104ba308205dc45f010901be05d8c1b000230840a581f71796009c2c1858100de420c8348c09184e06bc1308751207a06ac161839d04ce23c2037c0bb183601bc0008c210b0614e45eb8167082610640a48c271876050438788ea82cf2f2c0a580bb1836000461081f705860d8c5e580bb18360004610814b03ee01bc16181710e3e30ea0a5cc311796009c0e482610eb21cc405d8c1b000230840a58c3502ce01ac023804917ae30240ee86030aa5059e1b28bca829700046108bcb004e02ec60d81c904c21d643988751207a052c10286731865052e0358047009219ec5eb8c09187606ac0ee8419058502ee05d8c2d02961a0c61a414b817630b40a586911861052e2fc819b179602ec6168027038209843ac87a509f214d42958c330b9e30ac2ee803d0912110a05dcbcb004e070413087530ee61d643988751207a02ec22f83651862052c5eb804700d2059c1d98c0882cf04040a882230002308412c8185056a0c1c1fd8372829702ec0a5845f00de130c278414b979602ec1b28c3108be0eac61a40bb9796070401382610eb21cc44db8bd70ea240f40378001184202ec61889eb186a096c33c8c0920be30ca05dc1c1004e09843ac8731136e2f5c33f8c3510ba1022037cbcb004e059c0378c1b038209843ac873102d602ec6188365136e052c5eb820110ba19fc61a414b979601bc60d81c111f601bc60d8bcb017630c427c85350a56121c89483668177306c0b583fd039a30d423b84e9004e07041308751207a073461a825b1812000461081e50bfe1d6439889b717ae01640d283230b0614e4046814b017511de1d58c1a839b070401382610eb21cc44db8bd7000230840e684099812012403541cd83ca07321fec45f18360eac61a85f9033605440b3824a8767000461081e50c490eae01381c104c21d4481e80011842096c60481e50bfe42f433c8c3284b7096c394416b89f230b43488c3102d6117c2338813185505ae0008c21004e070413087590e6226dc0358bd7009230240f285ff039a426461a8677186501be5e58001184205ac03781a903ee07746188c090092009c13087590e620d94035420589f208120b5c52b0832445a037c2a3179600042c1857f09f214d429c82c302d613541b181c9035e30c460485ff21060a0c13f86252136191c5eb814909a6309c23b85db028230ac61c80f511da239c281806e86c7009c2c1853904c21d443ac903d0e6206ac5eb8149008e235445188f884c30544111836282d72f2c0138151044605ac1308363922a3ec2130cc2d0afe14d43a88759207a1cc40d58bd7099a011c47f84dd00d506ae1268289050230d41388c0882e305440d78c09050630d433a8247186505ae5e585350a5607240d78c31181218942ff817082a305440d5909102d505c6359848282d70004610816b004e00ac5e5826117c905ae0d581510002308416281f5179607dc61881ab02d617540a8800118420b1416081dd06c6093460489b302e10d9627c89be86c70bf4611426189f2097627f81e782262d620dfc46910a906ae0b586a902a20004610858108321bca0b5cc3902d6178427e84f90d8105ae45a816a82db13f427c889e82d730e40a880011842379c61d84191866174427e84f90d82176c2f380d3186205ac615802f186205440008c211bce30ec20c890f0a6a14ac4778fb103ea07743ac8bcb090e3024398846900922b740ac806c82d700046108583035207241bc8c991795054660d81511862070c611823109f2000461088ef001a102c4874151984608c46f38c3b0002308427c8151181206ac477800d01a61c7a0a8cc230462000461085830b02079447781c117962f9c191831d184e0e7460f82e306fa2b0a000c167076630244568c2302a2306c2028231037e0d942ff816b0eae1d4c3c38773056a09340b68bd704c2097461a8c270336092c48788ef0b7a2f2c0848000833713f427d85d90f4d05b62ff8c23183610142d59045060e079c1b18109179505ae0a88c1b037e308c11888ad02d605b40cd85d118650d960a88c1b18620d941b3c68918650d960a88c1b037e22b46118231186217340b687530ee610141d98c09056a19fc126902f1869066e27c802f03350816234819ba25230aa0a8c8ad0766302427e84fb033630d4301851f1796009c0e2820507f6054431a85c50b8e17642f08171186230e43ab86d10f0e04241b34151840a0fec1d98c09033630d428f8bcb038a009c0a88c23115a22a40b587570f0e0d940f083fd18810d961d98c09033630d428f8bcb004e07141028c23115222b40b58757100e1e3c3c383fb09fa13fc618836518560eac61c86d10d7221f460f43ab89f21d2a1b2c3b31812066c61a851f1796009c45681c5184622a40b587590f4a30cc23485cf185a21745eb804716b508166118407076630240cd8c350a3e2f2c30184fd09f614d429582050c6a17142ec85e10bc630c461c8c2b090e1b442348ba8840b))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4a1d9c8a521ad04161d98103020a332a1d9cc9b0212352a1d5c73b17061f7a1d0c5fd0c450d9e0e58dd4866f14e429b833686cb00d40bb43478a7a0cda19ec0c50835061e18681868347169427640c585720af40d1833d018a0f741a38f21094e23c447a87ef01ea23f4481881d0a9613948578b9e86c701c44824347834603141ee841705720af448288f30aae23c447a87ef01ea3c7433540c58346105c15c82bd11e623c447b80c50aae03d43f78eb5104e1f3c8ee88bb120a0d6c49d40c5857a0cf40d18f2112060ae406282bd106e0d1c07a854b0b1a23dc1d887ef120a1b8c362826710150d1e87f87f2868b155c88880e2867b0cf40d183e507c20af41a287ef11ee23d42ad88ba868b0ae40d183e5096a0cf423783e1082e03143e18243048e420437a86f90d421b0445086611de10cf615e88f2861316ec82841a3a0f6068a17bc6e904760e72135c39720e60e72133c4e511f9098624384ec83470af44798243057a0ae4062826705ee09ac0d1826107962a1a17bca8904c2068c135426784ce031415c82bd05ee2414184878103460b4419e8a9d068e373c1718ee6867b0cf44438a9e867b0d1c8764309818a0af44828707057220dc46a88f111ee3ad438e88271e42240c3bf85550aa2026c19788f5249603cc2b48d73214e047217bcf231bba0c2417b82f51eae40fc6b743099e46377416e8ef684cf031420f41a38f0203ec0a7842d1b024112062c2670832104c06282bd057244442ab8a1b21ae14bc29885330aca169c37986f50ca6195427686c10b761a8c6d3833d208a068c26980190b0e3bfa133c4190826031415e82b92222155c50d85850b12169488b85a7216614bc298853304cd09ae50b8fc484cf3bfc09e801901961ddc276833d2186134a130c3cf07aa2a72062c413057a0ae413088f104ce0dd489e80c484cf0dac79090a304cd098615e8419082609ac1b590cf120a1c24130426b84d60af41ba426b882644f415e826b11a90ad6384870f157d09ae15e89050e12106415e890511e623d40758a0b11ee091c8cd426184c23c842d286250c4e3e3a130cf210b3201c447e40c584d60314543425d934a10cc4d4407986de01e408c4219a2161a52102c7a30ca107ee35a90f721f614320f9cd05103e12aa0f6cbad03da05640a988ea83db259c0f2c15511c1078e26184ec839b17340e48fb0835716c4608419b8bbe07b430f418ba366168a0a8ca3302a229020b8c3c7147905ae2f9872082cf0b2c7ff821282a30f241e68aec8297073c67b411f855a246a083c2c913c903f627f897681af472c03f40d5851e0862062c3d7142101be23c9146806f3254649400b8c060a540d3400984aa42a2000cc230b06160427e84ff00160e741cf82d506360f740048c1b00022fa42cf8c33006e00045f4803b0012306c610840509f213fc5e5802b01c62f9408382f1139900ae29c852b0241002e27e84ff05ae002c0008be90a6e14e401d802b067203140ed904a805700045f4859f186600ec004802b1835002e27e84ff05ae307c611800117d213e400582e70b3a30e2005c4fd09fe0b5c60f800117d2167c619803b0012306c0058c21005700ac012c1f12095002e0378bcb00022fa401d80091836072c005904b0049002e611800117d203140ed8c090616002a062c009183600045f4859f005630ca037c009183600045f4859f186600de0f9802b8d1230c2012cc3100c600045f485350a5640e4615848708d22a4a005c2db125d00260008be9048600045f4800b208600245e5800117d2002c81b8be5004a06a40ea81e903da30246108c31009217cc0158c2b08d216dc397903d03160c1c1859029183d00ae000873b17d1002e004800117d230e4005802b035207540f481ed1812308461885c90da217ac61885f31796012429a852b1856121c01484690c2e1fa43f6903d0e62062c0368345169d00ae000878517d1002e0008be9001630840f4802b202230c2015cbe500022fa40058c2103d240146158505001214e4295811b0a6a14ac0048609090e2f2c615846909f2040c4fd400b80122f2c5f2802500022fa427c85390a560cfc083811f005606a40ea81ed181230c402485f30b921b440058c2b2026117c44c402b80122f2c083800117d215fc27c8535200a30ac28289a9037207446048c3121ca420c1418c3509a6197c503400980022fa440c800104862fa2000c4f909fe0004610806f0012079c5f24009829630c403780011842160c29c802b006e2f5c0a480091836070c1308751207a031460481e311aa050433f8c27104230d2004c5830a7200dc0a48bd7001230e40378151000230842c0857f09fe14d406a8c090a3e30d426980d704fe0ae4613814101fa41d41d090c9061103f6613802b029630c42e68151044600046108307063a307c17481730ea21d0c3f1837d1845035e02a81f509fa13e40d185b10d8103560008c2100de07d401b8bd70056052c61881b10be6012c1308751207a03540c440c58be62b5a01bc69700dd00260a882230056052c61885cd060205cc3a8903d00de000461080091856031460480d703ea00da06bc14b186217cc0d8806f0ea240f460d8ad7116d00de0a58c310be606c40008c21006e2f5c0258ad70312306c06ac24d04de34dc613403780de00dc0a58c3109f201440418479136a) (q (ReplayFast.packedGroup 6 0x2e12034c1a903ea07a40fb81dd19ee37a47b78e450092009c0e687590e6201a213fc35504fd130e0ad8966892f0b0c24b8ecc82b70954867834302b60af48f3837486ab191c1a58354831317dc0278188892f17e44b342c58d1a23aa12acc83190a45820f1c97f09ae25c20a5c2230589002e0a58c830252002c88b85a7222214cc2af8565027a3eec0a4918f007202347ae915f1026078c04f8cf7016e1ae47bc84971d12130c072c25501ca3b3212ac255124a03d421989228987433c23787f117a228fa24bc64320d5039611182c30486091c0d48de91eea123c33987511ede40f43b589ed10a9002e0058694809b2ec45da84e31779002e0a5804d180203947b38239009a002c4b388831d9a0b0c8e283031256261c1af86c50e8508e64bc84e30659013600580e51ece259c11c80b7230e09342568129009a138c4bc40e5801613cc22f84c30a2a02dc8c38c01049a12b4094804d9a5232040a68149130e0ec407286c511a215744ad894d23b2209c3e7877f0f56013424b4515816e461c6008b8f16de27d42ad8b42892f03a41a985150fea2af430584968987002c094823901f60524298892a84730fc47ac86970f7a2c3a005c6950d1e433c0058f6706061d1c4ad400b82521c14867800b1eb21ef4350400b88de19847bc84c31a52052407c800b1c8a099412c8e891d9a297c11c84130fc603123a3c94d0ab624f2350cb0b07962bfa347c68f0d2b13bc7b3910912f11a3e077813313062194622453193d619847bc44638e8e27fa052c8e1124202944b143b7876e118a266c557231e3d7488884cd0a611a3643f8986883b2cb4054414b90ba052c0f6841d076e13360a984a2876f0edc4b4441d899a445c2ab85a5083a152421e8f5d0d2a1a341af868e8d1b2a043468a848d2b1a54534468f877247643718791104e183c3e78a791276291a298c8e501ea10cc47144cd8aae1fe2255c9f300e227da251c8d300e2232a20ec5570b4a10f4410427f86e63cb20a5c87d10ba169488b855f231e052c13f84a3083a12aa251c4a30b4a445c2af918f09562cec3f88f2d0212453467b44ab8c4a02147b78b9b070a01c44b944a38b4a445c2af918f1eba133425184ab0fe218947b7838500e2283421989fe895712ac06944a3938201c44e3427f8b4a445c2af918f1eba22c44438f2d103e042467b80850fe245320a5c5a5222e157c8c788b10fe6128c0a592871eb209fc2d28f2d0d56042415d86a084ff208c64b80851ede2e6c12ed24b12e5052e2d291170abe463c7ae88b10a6614c46418c85099a0f447ac814b1e5a1aac13f82bb0d1e391412e81bb1edd052e2af84131046325c766808504ba052c7b744a3a22e14cc29885a507f23d6420f84a3167601c43f647f39162445c29985310b4a320c6428887083e1aac1fc82bb0d1e1fca443d1170b4a2cec64b87f290fb2174475897900e2318a42ed11110b9033e067858a90bb2174475887f1f7d217642e91dd10fa21fe038897890fb47744c3485da3ba23aa42ac0071c8920de2798f6690433d7440fc995132e10cc4c947f98b4a463c3fc48139fe613b47b348078772237a3fcc4631eb91fce3138f6e8fdb320c642868f070a3dba3f4ca0320991f8e7968de911d2071428f8cf68aa734a44f58f78861f3a8478d8f91061e3962231ca6f14e10d963718463104a154a1acc2231f9e1bdc83f844c860b0d940bb803f023105a60b483590609060e364881d23aa060a26dc65f09b51f2632f8b8a8f7b0f3c1ea8b6a8f4f105420b8eb68f473194331478f8d8a470487087f48f0f009c0368c1503991dce3688ec68ee324ac154890283a70efc0e947618ca63f248d68b988eaf1aa493847278e4e1d9a395c3c314210d2638b87f50e560d223a1c2ad10620f0c890414789b2051a21fc03d087d1ce633a89688e5306bc46746b38dc61aca31ec57f0c79172e2e5887e8a8b14e42a241cd804e07322e7c0290b9d1c9601e90068e430a2487e47018136225a37dc03115e51b7e08a8b528d7b1c243fc40ed8a7e03b235cc59512511ace1e587c88d631ba459246a78e76270a22cc5950d9a11621aac35516551a860428cf68d2f0f0c1dc8b0a85170f0c38882ad103a0d0489041fd851607f234aca63086629922d7c6130b5d1a362198a7a8ceb0ab4496465186162a3a325c7610495191e4ea834113c5188e0e28dae8bf30acc48145eb826602cc01145e78d8a20c22efd03d0fc1136e26d89e08557184415545d5810e0f1a227c6c9089d173693084ee8b93161437945bd9e4e08cc6e644ab840e12aa008c011044112ae2558e8885ff0bc417f91ae8b6f021467645ab801a4a9212ec25d1345154e1e8870085f302642c5409780b614d42c582f9012d15462cb82d505a227243538aea83670e340d98035209114f60d88e348a3333dc6f481c91edd14363258b708a0b1a7c36745038076403c81a86f889f733641158cc8893735541128d4c891b39b4246849b1d99123673982271b751136226848d09f6089c11a8da289f736d41178d94891b113424682371ddd13c6048908f20fe1bd226ec4890b890876048821c899b1dc44f344aba116086c37a44898dca1af43794409881249ec1e78a3c88ef096470c44438002322c1368bdc885b16ec3669242881349ec53543fd8ac60eaa19dc6b10676032c89543c78e1e) (ReplayFast.packedGroup 6 0x3de2004c069001e3d9c0048247190632145ca81b5090a00f42f1829722aa115488f4069801e3d9c67b8009048e320c64285d9212a1c04818813b1aee040c2cc81b5013e0c0c01e856908ea120a007ccf71bd2009c0048247054619242cc8c83190a13541aa84f309de06ac22f845303f201a47b7800f0cb218d48748d471eba121c2a4866d049a0a0c72281bf0d3235445c9400f99ee009c22f8453190a320c0fc80691ede091c00785e11a8e3dec3798f5d0b0a4984046809f007235dc63f875b0a49003e2298247190632143808657013e40c424a800f007200f409480b90efa112c79082bb03d901a61238c83190a176487490951ef240c424a813b210635dc7228a3f02060124138860700d900262cf8cf719063214004806902d61214215803d2252178c14b845508ae3f7c81884dc80d33b346f485d902d601a422f85d91ece07041338619055243a404e80a31eba10ac22284891f91028e2728522801333dc7668de9038216640048f6f09e6117c05181cd0446123483b863b007235dc63f879d1ef5028e0e080270eb21cc44db867f0aa500266f48ecd0bb20024034c22301c900263928f5d0bae1664279845f09aa070401386491e2220ec29187510eb21634572903d0ed61cc43ec89b70f6a34a425489eb09263de4004825b1d12391414690d8808f002c02380a318de3dd42cc8de900d204447b383410b3237a40888f6700624964744822d0ba218b47178f5d005e12840da845f040a10d2088c1a90062320c6428dd91ede071c0d88f2d1c8a04448db8055022e020c189847302bf0cac2a340699eea16640af8f6702d6099c0af8f6700624964744822d08be0d0c0348f5c82bf00c492c8e89045a37647b784f308f23d740af82c481473dd47668047001605cc0db80a28687128429141b788fe06da0b9c3b702d706d47b34047808e00ec0b9824302d606a40bb416b99ee3dd43e08f6f048600ec92c809f1d1202343168d2902d64094722826513e21cec7ae416b91de07540b58e4482e7011c01d8cf700163b340b981a9039e412c7b7423f844640620edd19b09e105ce7668f7502e606de3448f6e82e73dd40b98ecd007633dc2cc87251eba00a4279845f03b634a44db872f0ed606dc11f41db8b3233dc279847d08e2117c3928f5d005200ec4f58f79068639140ed8b4a8687012412d87650e6201aa11fc23f1d11011e67b8f75001637a40238ecd0686028c01382330382123c3ac873108be26dc694859913d619e47bc43438016011c00583b702e73b347ba80a38d163d9a023cde919ee3dd46418c850146088c1168e890122011c0d78464808f3dd46f480a3045a3a24048822313a23de467b859902e6011c7b383430ce63dba1a1d259007a3d7422f809113a23de423884ef08c61da484382bf0582134c0fb83432491118e13d82771a52391485088470ebd011e22f822d1d12024411189d11ef2009c6418c8509aa118c694804700d61cbc81e90a108cb391413b812288c702444e8907104f619148cc888c82e7166441b809113a23de433b8f74814737a467b80270b3205cc7b38355091e028c3ac87250e623dbc231845f0ce63de44f589b71a51118e7b383b78b3213ca1aacde919ee320c64281a90a3206bc0e28e451e5a13bc27985ff192e1514229854706561192051cf5d1ece166467b84f308be028c7b78b5b008e34a44f582c58ce63de2051cb5b008e012405141739bd233dc0b98f5d058a06a428c81af0bba411c72242c589aa33dc013848f0eb21cc416285dd06831a1c7b742c5807a33dc8b8844508be15840358045008e01246948e4521060a04852868482e737a42e88cf7004e119c25085cf0a461e940d48519035e07143ac8e451e5a19dc0b985ff1ef20a0c620831d212636aa122c2230e7508f62f2824511350826111881882bf27ac28f8d291c8a06c42d6875102bd07e611e916114be422c9048fe0836b1394273896a82b7178c8b840e58cae18ec24640a39a52420c722406983f211e47b786871ecd002e034800b0146320c642916101ca056c2d2919b1d9a44440428cf7041207040da81cf1bd239147b785e50c410826409919b1d9a08447448223025e0dec37490bf098a0b14104875082b70394108824d06f6091c744822322223dd43ea876f20021694111808519ee090c6f4848f0c4a1462072cc83190a4584888812f06f6088c0728ecd02b63a248cd85a5010a204c67b86e9217e08243a884c51bd20704162cde902be2e047ae4209990632142c5876b041234a426484bd05533de43418f6684ff0fec1548b7682b709048cd40e5a2220b0c2d280c5010a18941218518814b024409140a380d2002c05180a505763092052c15b01ca16941a040a380d202940518b3b0845028e0528ecd001601a40729111058a238439c84ab01462582052c00b00d2039413f82c5014a0b14005806904fe03941a0c557231e0edc7ae42c58016056c034427f9906321415e9160814b15ac05f80a51a51056e072815a84ab118c4c9415b8b4a1332072d111025e445c2d385330abe159409e918f218e3f1c8a785f1011a00e48af809f19ee3d746418c8509da358c25e8f79072603947444069858a002c851800b058a095434a8069025e0fb405b82111f9a09aa034c15b04aa088c24b84c311063b3413f8101015601a4796834106ae))) (q (q (ReplayFast.packedGroup 6 0x318c189851b250e1b145d0855502aa094618184c711950446088832f16ce435c458871d0aca325c21e88d511da239407a825111c50cbe088833f11d6235447688e50e1e1b1430884e516bd04460ba80c3067e0cbc2cc8b6721ae22c438e85490aca325c088843d099213c447e87ef06c513c6278834308fd13c62618709183913264ae851d12a90cbe0ba80c30a362e841898c631e421554197859a82eb02748ee836b06de030c19f84f1099205d45278b630a3a2d520bac70f127e24bc3628555079205d450943c9879224dc291c4e5098d13268ee84c90a35147e52e8b8516f2147638480708a37261c28cc3130a2b21fc47544c986de0dac8ee84f1067e132406880df0a2a1c3c4a7855511ba0cbc47a4515859214641e6c31307991326168813d09921aa428a870f129e155446e88f50c221ab228ac33f0592145428cc31308a623b436483cb1a0d14562aa870f239a4672278c4af09e224c2257c3ad095d13c638784f101a2037c4ae83cd153a16a45b444f185a20cfc09e84c90d5213c436486c516d913c64ae8b7d12a9132688e90491a5d131e2c78a0888bb037c21d845c895f2e9c3a48a6a842b0b243648214817b163c05e447f81ea25ec4b984c3168d117650a8fde85a3420445782d088b32e4c4aa43cd8daa03d21d6c709174d09463848614842b37e418a417182e229741e68afe82e30f240b841378e1211fa066c251113d030e374812f099213c4066839d0476030a066c3dd082a2d248cd82d30d61030e21080d70dd213c4097839b153e0334351839d042a1324263837b04460fec38e8fdb01961b2c7d9809d060e0dac62a8321063a04dc5ec86bf0a2201142e285ef08b2117405f839909de151c06184af031a1d7c3b1878b0f260eb463a8bc91e3e0f6a257cc17181a30642578bd489e304bc3748c4885f3164c8fc82f88343283c39b8998833f06840cf85bb20b9137648e83d911b9135e46e8071128d131e09786e906d23f6c94682d31891031e26380c6899b32e454d8613169d132637491da832302d422d81908987492c3fb4493923e2474249892c89571f942fe90990c3e16cc8d044a988aa255a229d20d12b9086e296821a876f1c241db438f88a60e3a251c7150f591286388874288ab1c3c326438386a61152040c08107050a36177828c84df15e431e41d983be09ba01ac1d90069032620a80c883f7153c0fd449783be1bea04bc53b012d06ce0d481b280ff02dc03f918c89270d440ba448987aa1e3a233c3b908cd120e1b0910688ff18445f7421b8a56048c10d87b088af432422b432f8c220cba07bd03301ed11f614282c088f3027c8aa808d0a723f421dec3bd12b911de079836d02390d96093836488e711cc463438387062dc223ac567232d11ce499835b12d111c62b3918288cf0f441e78a3888cb250c2ad893287770eec4b4446392d203d435a8932871f0e3c47044578b86115a0bac6e3079605d218cc5590631115e5ed8a5488ab1b1c8964453878a201a225c8c302a62372222c8db02a6230221ac28706650ede1dc851c871f0f444a8435591a6054c476434392e6019c4694329894622e2004c3130011057e194815e852b180c14a866c805300a42e5404d975e01321a0c1291341026625e80988673024487843258e1e2a62189c70f0e12261a17ac46f11b10b7e1c78be0858b014c400416382c63472138c6a31fee04f2137c03124c509a673a8f27045a3732102c205197e38d2102c205035e1fac6e64205995606b467341cd839a081479281ad1bc1098e131827083f307e47b4426384d2344c1318d1884d309bc1348e18855332ac679822d19990a5e1468dbf05be34e2146c2dd05ea356a138cd251c76099473f4205840a073212dcc7d011a049453f809e8387070c7b0425384a6378465581d11b99094e12981c5038e33c2129cf250392339a106ce7f1bba08b47a94205837606c46e641f99bc208b474141db9a1e08b468c41cd9c7a362c0e38e3483873a041168dde837f0c941f941b78eba3f2c28d4011a4fe00443254177845239d20b9cefb1bbe0ba46b8416b93be3f420b1c1631a32093c689416384a611da01ac035213903de07b8338822f14bc2694111a222169404240078ed6001a072d0a7231502e61198f6880db09f4320804680d3088c0ed404784761e32007c22302ed002e02880828013002c023800900da003c11e8de8801f3214641806d048e0024018809f01163dbc049808d025a01a47b3800f036a06ac8a48fe4801f003c7b3408b8bb21c02034c06d048e0024018809f011a34a404992591d120a8c32485991906321426a8dd9022201a427984ef1ede171c2f08d4708be49847bd8f5d0cb2147c0178e450be63fe434c875f0ece1fec3a987a10fa23f646388c7f086e222430b406d8b3e00240368f670062022c83b848d01471394489408b801201b47b38de91d9a022c3488f6e8117088c3418f79011606a46cb408b836a117c71780a31eb901b66f48ecd006219242cc84d51bb23dbc0e1808b20ee027c744848d011202340368d291ef2094c87484f31a8e117c05c408b8b3237647b781c309aa192411182411d1201b47bc89eb09e634a422f847904a6022c05ccf5d02c620ec29187510b1a2b943b587d9041a1ed431884a880db376433f8f6e8013167c0044069848e1c0404f400f8cfa) (ReplayFast.packedGroup 6 0x34c2d48918857b0af4069815512320af405180d30a02379c4d682f118aa26ba178c6c50a961b8c09383d124ce209441387891fb21f3c44490f705fe46e215ec2f10147242c05180d31bce3f6c48480d10daa2462051c90b121a1b24069854b0b1a379c1e580a314110ae615e82b901a616346f390cd0fae42b4485911b12190af615c80d30b1a379c86687dd0ffe1f647ec87d7215a139c2a58fdb01a2142c3548fcf0c920af41ef8907103a19844c68ad2857b04bc3548fcf1fb600e4374873c842f085c86c42b98a020af41ee82f505720ebc15f42f5857a034c2c68de7219a1f743ff8501001a434415182bb120e034c33084a312310bc686788d6857b433c46b80d30b1a379c86687d7215a243493389188573359462a40d381a6245a15ac55b12190aae11a82291d063a1c3688e7482bf35b40af8e11045e36a20afc22b046e3a8a02fc05f02bd0a361ce831b20a509761178d0a84a309ec15f4105820a327c11787ae8473421c22641b58b7a3ada0d1c0f306760cca0d0cb630e9e293a0c1c877004505d65538ba5172e16bc5ce4147894a1532088c1b50471039606080c7851a0bc416d8d34810b068c458406780ce1c1c06391dd16ce16941b187f1231e021438483430c4a11fa063c31300cd03165d08eb51056021c12888e4817b1574241409785ce3aa2033c0c7012e02f403382b9056a1aac4754067817a031c07280c5219e02f4434894f130e42d438e8b670b4a019c46940c5818e02f4072809d02861f0c867809b012e044435590d711624774062854909aa05d40d0849282231b14432892b129a25e44ad816b07aa2074050882717ea1dfc4bf80b3127a429c90088d0817b031c04b80bd0572303c15a8ab70836237447688df0762239436385550a4502f604d8111219e1f0c04e8143017a21a4496845312ba25ec0b5866110561b8c2728087028e2b94059924101e902f60888143219e031c2aa80bd05ea124c19e40bd8d8a155408881430b321f0c8678661030602f40d0833d076247044158087078e09744a341a18c2212240d08a771281060e362855501a2166409490cf227612d41d8846d01562c641e684e5128d050e06b885e8223031c47688d90aaa1b1408888df1d6a20ac04383c711c9044606388d90cc20aac47281110879039604b88ed11d6236438e81830762107a063c0c702860aac04b8c0f125a25743308eb5105220ac3ff808701ca261c35588b10e3a169415182bd018a1354261869a81cb05544698b1506a1031e0638071012e050c6078925027e031c1ec81830a35031e0a182ab012e303c06381550b3202f445f40c782860aac04b813f181e031c04e8b1501ea1634362855501ca247c92984e5124903962c686c50aaa166404d83d90cc22c6427380e506590aae04b83dd025e0bdc868418391621c7426a82ab06c503966b980e4828704fc0a1859923ba1c745b385a50955050e04b8143130e21a40aa88d303062adc229882b12f6021c272923315ca25cc1ba80f48307253c0aa88d3027e24b440e882b010e0f241fc8183127d0f26253835192f6094607a854b078d050e3628097098e2adc09f851b0aaa0d440aa814304a10d464a089470b1e1f2a128d287027e09445d041438d8a4a1c0a180eb0aaa0d4450583c886a3155447b845909221f6c07a87cf0cd624c20a1c55501d618441a887f5183a1e4440685750ade1d1485686fd0e2629440a18703088e255c26a8810898f04fc26386c5129a24742aa866109ba1c0c4158087078e251a263c13f0a32055426484c70679132609f81110aaa03ac04b80c70d8a026c5a484c90b1e13941e3880b16321f5c2ba85710cb2198432f87450f8a050c45f8927088e028485384d11ae613ca264c0d11196037c1e68936898f15543fa8489102e175449244ab8652019c26b894e88bb159c03990a6869f04bc1ce425d92aa156c49b406786c60d3c3f88625012e019c12e8f468307025c19e841f0e0e060a21ec58f09ca2c621bac45d21550cf604b833c80cf025c1b187f1069e019c2db4363812e031421142b5812e0ae44ac414792f6051c4c042218fd20882127c21321020b2a039c0731b95044608888d907aa1372008c011234106861b0834f129d05c60b88a6b02e22c2c1e98b6a82eb231445f88d3079e0aaa088c3d709b9032629785430241030e257843d0341025e08887c3219e030c04b800d00820dbc15e8b6705a20324210846f07ce036c04d833f0626093c37c81750d52261c4ad88d125562532127c09d013604a42cb8653049236ac3778b21113a277c0b585eb093105d637c86f51fc614443738221234207c40eb81ef22fa06d42798e971db2093c72940bd8606232c46280bd11a50326088809d013610547dd80c90dda2c844ef40c98f86105456480c9001a036c15e809d01862a7c03f85c12341025e08890cf06ea025c08887c3219e165c061913d096a47748c380ef0156045408982d1082a104c1f3899b17a205d406687e51205025e08890cf06ea166408881290f86433c2cb80c3227a12d48c380ef0156045408982d1082a104c1f3899b17a205d45368fe3019a46848be87e50caa1bbc0da84f3056a1b0404b8c91065f1a7c2a341758de636ac2c084ab056904460ba80c3022200341b4804116ce0cbc1b1443d8ab6147a1b1c8df11720c4c2ad88dc865f)) (q (ReplayFast.packedGroup 6 0x16ec35282470322017414f40b1825244ec8c387c301620fc2083c223020d031e11180c68b87088c41c438b84464102052c2230149028e1c580a288f3088c23c409f8446027a128c22304a1170683d80a280230044051430584460c12033c067014516f611190da8437088c10d447d844611f22dbc22318f90ce6111833884b7088c12d44a38946028a2d7c64b014506ae11181aa8b5b088c80e45a98446421a06ac22301a9166e111894a8aeb088c7f0457184461e122b7c223111915ae11190e88ab3088c8d1455392fa028a2a5c22320fd15265a680a28a8b088c3b445438446272a29ec223206914ee111866e8a73088c8454531844641b2292c22320ed0a7614e80a28a473e74051451f844648c228ed23f0145146e1118c368a33088c4364511844640da21cc2230871142e1118fb489e3088c7f443f987f2028a238c653014511861118fb684930924051417f844605fa121c2430145091e12380a284830904051409d813a028a11dc23b014505e6111817882f7088c0bd42bf84460afa160c2230581087e111821e8757195405141238446048a15bc2b70145084610880a2873b019c573436f9cae1d5c8624257877e485a00fc127003d08068c3913d00ce0f9c12d40b18162103a0f8c12f1fb61ba41ce91e921b20b4c7e7416da30e037404680d9004601642528c3f096a03bc0948597066a159c238837102da45cc2a3809918be414a0b6c9c920a643647e7904f14da05b4023820083df00040f78227044a2fda0f7cc4304562fb20ebc3590122092a083c6f1020d031e05185670b2604f43e18fdb23a2160c06380f3023600c48aa4107849629b482040c787e613c4061c7c308ad00a671d8cef1e9a3d444f88f52802b07a40f881ef03ae088c1b7800d00820da439d8ffd0a021a9c2818707082a142c0148015018e0eac7db85612082030c4dc874108c2055408340c381860b245d040c38a22095c0aa80c284af276412b89dc8a23294c52b82578c1e2eea014ceab1dee3be466f8e2b1dfa00a412b85df0f3d142e1b7800d0082140c20a8015074e088c3538ba088c32e9c09f84608a07088c28144f1977e423c5e144e780ce1bb4378871d083206ac05185830afa04a409d84e708f6003489484c5213234bc67184cd00ce455401889ab06c5139e033906d1fed137633d8db689a33c9c3688f68899308bc731401b8036132411788a70ee63ada264ce6b1cbe1b4473244c780ce0afc20d44ab80ce408a003d03d000d005600a89d288bb005422e40af802a02ba252c015172103de00a80f682d700540b544a3802a1d8203cc01500f1124e00a924c892300544ef448b802a35fa076c01501d9122600a8804890700544ce4331802a0cc214ec015053911fe00a871888b300549204453802a122a226c015166d112600a91ac888f00548c5443d802a44e2215c015223d103e00a90a687fb00547ef43f9802a3f22011c01500450f6e67b867b19e10f56113923880373b6c00d8ebe879b328c6c281b91b310f2e11b83cb19d606b466243cb838a06bc71c43ad8e1e0eb21e4c3c91c0a08ac74c43c9846e08bc6d043c7878e071c29e43c79b1606ec6e640b9878e378405c8ec6878f0f1c11882371db50f1e70282351b650bc61138ca2843b019c10e423980ce08e4051418f95522abc0c78aaa84bf092c03382f1014503f612f8c29191a2f7a067c0fd019d0b7616e865086eb2e841d383638d5e24f21a8c1c519a50cf61ed87930e65027e07e809f22aa007444a433b97fa2ffc2c5432da2120cb426f8978865b44244ba4117a22e045c04243118e1a0e8c1ab912123b10bfe45285a2852f3aac6d782eb1d95039607282968497092c22680a285ef37f470086f11c050bc620b815e834f00540d3801700b205aa04dc09b0145060e74280a2827f005454f40d7a07e40b47ff4021978e3dba00fc3a70d65005600a82ff10a10056010801f02a620d443280150856157c2248d048043007c1fd8015085635f4439855f1a0a1124188401f802a10ac6be87b680371b447704015802a0bc417b859910d201c442c401585fe035c09f82f7002a008400f801b110a21ec440887923b2153c41387cf0572060a178c2ff10a20bc409fc0d7027e0bdc43480f51096153c1968bb7104e1f3c17f88510572210a196c3b9079626ec428431190de21c443a86dd10d50bfe00a801f05fd0bde00a801f05ee214417fc067013d0bde38b886885eb0bd4205840f1e4d0bd676484071d7d0bc64fe8864857b0b9c15ac40b1d8105960b28ea908163b920b2c40f080e3aaa0b0cb8d170e10cc5c44139827228dc1e28b0282730f641e18a6081a705840b28310818f407480a40a381a6028c0aa82f1121e379c46b883d121204a4859885f056a242a051c8bd014603d4178890f162a242c178890f014603d42538b15057a2b34075890d024e379c486911b104e1dfc36480a301ea037c1c483fd0272242416486b3018e0c52178c0d302b2055c45e82bd91ae224c051c0d30146243c15e815911790af617882bd0146243c069858d05ea3f6c0688a23146a28c217ac2f10146243c069858d12323f6c0688a3501550bc648c890d0146243c069854b1bce476441387cf0572242215ec0a3121e055c06942b98d8a43e2051c0a305722442051c2bd01460dac2b480f3023a03448e288ef1212) (ReplayFast.packedGroup 6 0x5ee0e388f282bb012c02e841708321c1c38e86f10712019c15d817b02ba14c41d7816682bb44f42fc8649054606840ae846d0cb21a64401808715ca17cc2d0417b847a05ec08c404b84ba012a0c3c69d0bad04360c38dd5036238e2025c04b00ba0aec20b841900ce043419c83c7093a0ebc5fc41a58bf24962086c71d0096105c20c827b057649642fc810c830f06ec0e38d910ce6364a025c71d00ce012c0e141858376071c6c840f987a60832054cd2703b608dc0d24089811209a2025c41900ce09a402e82bb09de12b402585bd0ab202dc2fc8f21011308141e581d9079a06e41178d908097019c2db841904d2017415d84171592012c790913104a6081411782370799012e033841904d2017415d824d082e17e43a680890152012c07c8e7f045a377207ccac901f2362c687830d0282193c1d781a314b103e61168d191c3205040d6864f1439012e30c8d271bc638fc0a081ad061a012c20e81848153040420c806704d20174126841707f60f4c05482ef045608dc70e81ad030d02a620b806707a610642fc874d01122b24134805d049a0fec0d2814101f236446d1830d00960dfc19e80a881f3193c1d78a65074e292202ec41900ce09dc141828100ba1c7414780f90bf21d3404992610b9a0cb40e1c1c3055208bc11b8d9e85533a4c1158dfc81f30a3c15d841901f10a3e12e871d00ba0a0413b82bb082e10640338269236e2b2479082530c9e318c1b088ca84a71864147825304560d42147c2a9038a378a12ec03b00ce0aec0074253834a05040ec810911710766651822f1961069612e8d26821b2b2479040f9860a019a02ec28f05020aec20b841900ce13140d585b70e3a1bb484d80f9034a04341298f210bf20174015852d0c0904360d591b703b201ec08642d78dda170a147c28f05ae10646b985690576105c03385f9035601740d2810d821a125a16bc1d905ad05ee2f2803f02f50b5e1478419023200ac15d8067007206ac3a686ed00ba14b47dc410d8a620ebc3a686ed01b2043416b8336821b043406c8fb905ae0d1a02ec02b02422054319853f00b90a3e38e828e81f33acc0a780f903490a3e1478277082e019c83c8374851f0a0420b8ac8843739e4792822b098a374a042c71d0522086c0338391083e445c2d285a7010a14bc276828f04d10e462ab800d0522019c15f85a52222169c276862104fa199c1c88d530bc24314149462180ce169c2d284ed0aae003488b852f05220afc904874d007204f42c384d304a20e4429891ab218912565dd8cbb191d0a4638e91170a5e10842d385a500ce13b4147870909190a3e03385eb043a0a44147849484370cfc355871d0435186e74f8f71045638321adc91b06b6262a2f5c5eb0b5118661e98f528b9318e42e4421b867e021410d45c98b92185e2f08d52810b019c88b841f010a14ac29786070c2a134c142825a8c2b15ac14388a08c270a1409246078b2616141e4c5870b8604f210dc33f00ce086c15d85a5083e189413c81f90da6057a10dc33f0722019c88b821b083d0e46033870902bd07e61e481f88437177c1c8821a85270a4c09e4603a3ba052a2fec01d00261d321e9c3d3045e08ac6f843d39b3a08dc74741519236054452183d3163d17e60188039023114e628585b51f6508e6033853904710a4e01c82930e9917ce2aa8b608be301c45a2406980d2019a2e5c599177202ac2e588c0845307bc2cf82288bd704bc2efc13d0bb700e429241d38d92074a2ebc727031915262db913085bb06b416e42b98e1a0ae2146c6e90519130e0d484c284b7096c03343198e120c6200ac01500cd0c461dc831088ef0c8462f43c386b215221e0ccd50b2608ac302803b196d0ad650f8abb00e22ae208ec3c50786236208dc2b51e55020e2c1834101e611dc08d811d0062020c19383c08bab13ec6524229800208a4113822f18a508a6621822918f5144e0d88cc08a0306c430d426984d214046cc82371cf51406115822f1ba908ce1198bed180608d45fb4233846608c411b8c52846731ec1198c4289c322ac0008c7b045a2fda1e3cd5f078e13841e581bd03a23622270c3cb1abe32a40dd8ca0886f138428084371949140611982351955138666e8cb1046233ca25dc15311a910de11b8cd88743392c6f881af19f901660468059004502ee5e78bcd0b1501d66278c510b15015625d863e80670c1c1718033002e011402a80f71c524ad4366805301c614042898ee900ea424c7764075805e175c0d8913f0ebe1e8405d843680a70b8c02a8e2900a6317462d807507423bb40d888f707460e9c03388f88743176c1d042e985d235e40d88d4489b303d44af843312c1119e27084d912d90c764a883cf12410bb617685d48273119c09c419f863a067a2eec0dd081e0f042494007800e1d42180cf0905d63e32176c3011bea0bb46e0430186020ba478745d59aba34ec1758d7a8ba301fc0b545cf89ca259a2e5c1591265171649983c511b516ee320821e899316ec2648ed1044e3a3a264c235099116ee7a98e7f04523b1209ac13507da47a224cc067002a108a14fc313190503863e180fb1fa2036c070808d1fda016c011426f81e60dac06c8d810346019c51092990447035c2988ffe84233f6c06c86e9025e159c19a85930136148c108840f20ea27245008fb30dee18e424c84bd04de)))) (q (q (q (ReplayFast.packedGroup 6 0x26442f0856b027a161c3778fdb211e01742cf81ab057e426406280850b4a045c8888281120a0d0c66383db078219ec657822b19a10316025803f0832264403381ab213204f42988ff70b6e0ff401e85871fb61f0c025803f00ba10640048067057e17842b5908f0826167c052917d090a15a42e68ba11e4201b41408494814b012c01f84190012019c847859f022213cc0528e970456380a052c4190012022603383ad074e143a02ec04b007e019c0fa80310b6e15241fe8c98807f012c2cf806700ba04ec0448113007e10848588beb03de40c46a985e10b6e45442a48439001900fe02e813b007e019a044c05d0276019c044803f8bbe012c20a805d0b3e11fc01f4089818a012c052804100ba04ec2cf806708420024858808917d607bc24690311aa6176467183250fca073c0e4829509b90316062805c814b017405280c58e3a00e403385fd0689029602e80390096167c0338525014a00fc20a847e814b167c02e803900ce14940f7874d17d6024c2468009074e45cc1d640898baa08c4062405d80ba3f6c847405d814a0174018859f00ce2fac0f786ef0c090176052859f0f8600fc03381ef17d601743778605007a3f6c07191110aae0222071c0670bc200fc0048375131214c436040a58b3e1f0c01f89908113019c14885a50b4e181c1d989ff140a283426a836e80bb019c2cf80a50112017408180c585e23292052c0a5018a040c24d40c589f6089466640a59a72040c6554089846208ac53e405d9a66089c698404b8b3e017406290b100ce02945f581ef08461bb402585c30f85017603380c5014a105c862813d007216f485f853103561bcc21585e502ce17642e490b101c6022408b805d0b9a143c48d8fab1a5a09b474b40e380ce105c862813d007216f485f816705760a1c08b805d0b9a143c7018fa502f63d02062c41b015300ac20f40a58de2108c054813d0b0e160c7ed87c3014a1bc420f85e100ce15ac37785b70c0a184c2fc811706ea0022054c0a50de2107c85885e100ce15ac377803902761444054863920620ecc14f8001045616f402e85cd17f902a630b8066814b1bc437780670afa04f42a1841f2162019c047c5950afa15e42c9832d21ce31e419d822b185d01e60e88194807f00fc378804b805601e402585f900ce00fc0f78beb0dda181203cc71d0056019c025803f03de2fac16b814e809700ac033803f17d607bc03382d7009501b663186111e41012e273813c807f092c015c08f00da00ac03c803f0096105c03380c5014a165405480890dda038c26740a981f202a40a088d9079e237a062c41715920296025825a811f01e420b808f014a04a40a684b0814b023c033804b00da00ac03c85950e3a00fc20b84190e0e16dc279812501fa138405280c481fb02242e680e38afe0f22062c5b7024a03e427080a9081218140a08031007210ec08280c5131502962fc8604811f105c2c4813d08fe162409e8067009601b4015871d007e105c20c86ed0dd61b9407c816706c609bc0a8406d8056105c83c402b8096019c2d4814300ce024402584f100f216542a285a9025e2274036871d083249843bb85732492029401580e31fb501e638e803f0096105c20c80670ade2b240ae80790bf200e4277832d030a070a03cc0fd082e1064025815d20f2019c2b78ac9098e1c7401f808f027604ac1fe8079030a09a407c80a902e2318c1ba81410326098c1ad41858de2053e165836281fb105c20c804b02ba41e4033856f15920e6401f813d029e42040b886f101fa093c48d8151088505c635b80f8829f04f420b84190096057483c80670ade2b241cc84c70e3a00fc1378bd902e20ccc0f080fd03f2053c1b186731de103f637686f10b86084c07e891a82e3088c09e415d8bd6019a0a7c0f90152186c0a08275147505362c384bd02990226450856a808f35cc207403f8b3e019c01f803b0b6e111a01fc4ab03aa07ac20b841900ce144401f8047066640340658633048a1f7c0714047808e105c03380890a720e5a044c41700ce00fc04485bd08a50226025814f01121c740b8408980ce00fc2de874d01261c740338047082e012c044414f89560754023804b082e10640338599007641e409f85b70b7a1d341fe8093027a144437b86e51ffe0ccc35b8089811222843ba408980ba17347458f87045e3d3a023c04b00ce011c03dc5b30ee9017626a832d189a0442025c71d082e012c26a805d065a02dc382814f0b0e451202ec71d00960aec02e82671205017612e804b00ba0aec20b841900ce01ec044815d030a07fc31281ad037206840a081b109ca23aa044c2510111068626a8c4d037205040d041ad9c9637c40d68f328373348c68881ad1a29068647384df11d5061633b864f030a06840d88d931bca06e41178cb3067236920d8c27d051203e4054814111c906861168237035a390413e8e18830b09a40c2827d046e3ca20c2c26904fa375a044c55901110576343810d04fa0614134407b82ba012c26a84190de206841c481110ad2142403d832d221a12020d0c2bb0a3e019a0aec2bb00ce147c025805d0576105c20c806718c618446af8cf906060ebc1b085750435012e15d84170832019c025815d0a3206c42da85e10e3a0ebc0d041b1809641f403382bb009614640ae8417083214c438e86f120f206860b3813f06c5) (ReplayFast.packedGroup 6 0x17c459f4013803a004c0a18db901e900764b08969029216642c981050f8604fc01c83b1003a257c8fc85a512c6055436d8143014203d40b584f9220a026c7dc80910a16020200ec06d12c225a40a48599020a04fc1d887c301a21b1422f84e3003a03d426c81478b22051a00ec45f12d205242cc8105027e0ec43e180390b2613e440d80db09da11cc252831902d61b847dc401392c2004c2cc8155066a04144b184e90915004e4b486c500da259c2e780130b1e15545c988e10fb2494c7ec801c80270fac009401d92a204bc7ed90ab01a200720aac59912c201b41dd80fb214647b47e8831d12d2054605086da829f129c0f6414d84321c0a0a4c96700ca1c7c0a48951029a004c0f2414d96ea11920a4c6c512ce019485f86a903da428c4a1835316fa25820a1c969128601b40a189512236209c3e7866b1265050e4b489430d9201b47ed80d1126618748f88960826b165406c8039025e008c0c08091168104ce04680b0803b03d4499888912d1004e00989510252259c8f680fb00da0c7449081490dc629fc2528963156a2582009c01d002600744a88943126601b4058855b00c9004e3c083b1002600640948967027a103c4b0816b00da034485191ed12a224843718ab512c6129406d80f512d211cc2318680824f0fa47ed82d30a4502061b980810dda09a2092c13d15060ff208bc03b0b790456374854a820b01b41dd410385a604ec1cd40fd9f9e1bdc22b83f30dce0e2c07c40ef81f241e422b40eba3d209e482940e781ce39240d78cfa81cf072428940e59bde36340de8cac81c708dc1178dcf134e39da062c15900c9030689e8285230d02b607280c080eb01d462140a984fe0ab447840758b0601d46058c3d17da0b8c28040878c8218d41254065815a02a446380c5118a234c2aa86c51fb604bc03288b900da038c45f83d9010e4702071c03907be47d2062c8d300ca22e41e880ad00da15548a580879056021c5c988ca815b019405640a980ca22e40ab80c480cb01944628143118e038c85188c31fb611fc1f688bf11820ea414540658152234403288c721ae14cc1ce40a98152231c01080e300da02a4463813f06f60f9c2d4846f0f86097c28886f900560a6c46540e380ce231c0628599015207b2062c065015b01b4194406580da23442c987c3015a11fc01c88c311a601941a680c5118a1ba41f688bf103a209c41487cf0f76435446491f9119a232c23c8663013602840b540c580da234405688c311a60d343e1847f076200e4371911b076e0c64414809b11921eec0b588cb23f2028426d88cc815b47b48518507118a234c18888c0815304a409e847f0072165c03680a901ea13e406d80ad21461ba41f688c31f7222fc0b584a5119a113c46540ad825202a407a88c1027a036c469855507f6231418891d9054620ac04380ad054a22fc8f688c306e60b441648164815b04a409e803900da026c0b588cb094a4a0c46640a991a604a409e80d10b1a28d446040a580a2008a047c58301130b141fe4085a4260ae2036c06d0e221c244b4406d8e0e0c4c38485a512e622c426a8b6701ea019c010897b0df2193c354872c80bb219c044884f010a017403684f708521c2c04780f50b1a02941b580ad10920f7405490d0815b049c371857724cd0296036808f01ea1c2c2aa805d084e211407583d70dfa20343358840811f1b14036870b0aaa0224427808500ba13dc2138b15108a03ac3d4882b094e446c424408980ba055c036408580ba01b40aa882e80bb0174427806d010a01b441991870142022442d84b508aa03d202ec83310ce01b42aa870b00b90226433806d0e161554419805d109e02244179187130602b4207808f1fb62122047d1d9104e1f3c0368555096a03d415c884080bb13dc21390cf00ba2112045c0ef130604cc20787c281130564036408582b220ba036c86700da213c431842708520214422834d0d8e0efc044882f1b720cd407a84d501162124371871b0632216c27488528117213c38684251fb6210406881fa811301b4427870d010a2114363834d09ee109c074855d13621f1c3d588490f06209c12b8831058e20fc0a9813510650216036884f084a1c343628085105e36e407a88410a9e0ae41ab81fb101a03448568fdb23b22122042c86300da213c362870d084e10a41af81531066428c8f68d8301f604a4424883f07620524371866101420c6425b885323f2216a036c863084a13dc213806d108a433c43388330e3a47744588b670b4a20bc26a816f10a6039c362860f08d501b643188670e1201b4419807110ad01b6433870916ce03d42a784f7084e01760a18201109226c4417404b89fa13e42ce403f8136008a010c04b007e104c20c859f00ce0174010852b09fa15fc2c08583222e12c42ef813d00120d3c00080391ffe08ac2de8bf117f62f4c1c3814111bd0176033859f0af615f42ef808e804300fc03380850072012c2fe8419068a021403385c30dd21b9437780390e9a022c09d9031009600fc20c80090826019c23f859f1aa603142f1804b007e10640048089009600fc20c803924b2167c0338021009600fc209847f00ba0294036811522f9031603380411ffe0e9c0628daa810b019c2fe804b007e10642cf87c31fb626440428b3b0082002480483a71746031638784ae810b00fc033804b0832)) (q (ReplayFast.packedGroup 6 0x1402a805300ae009c0d7805b05c60bac721405b9c560bf4719405780ae36fc6478dc707fe1f2202bc05707fe0df417387c91c25015e6f28de31b36362c31483870bea06343b6820a80a7014c6558cb505ce329a029c05319ca0bf466f4055a44e0072029c2e305d633d2002c053200e015c02a8cff1a0233bc6678ce10c5e0bf41c0800480af36346f58d9d1bea37046f88df30bea1094316818680ab009c1d081af1c7638b47238e1b1c9e393434e8425070219743f34027804e223c788405381ca014c02a8301112233ea02ac78719fe19cc67e40539bba36346ce8dc11be20e044454051819a1b7a023c567027a445404e805107f900a600383710015001e005856706da07d40f480290066011c02982c12492001c04d91950879014e15b828504f603ba003c3350052002c1b681f50066011c3908db903ee07a40ee81a92222040405f83f7058247e425e80130b82026c8c783b5081e011402980d70b2604ec11d858b0dd6001c1878f0b1ea633f47c48e711f020b9c2348b30800f015467d8f8b1c9237bc7468007091d01563398f551f0633fc7c98f0d1be611a4173889080a7321c64586731911011e3e180c102da04ca019c3351d86016c26080dd01b21a1403f8f768053002c0f481f506da0cd40148ec301ba00cc04d8019081d00ce7618535230e0374888859301fa1bac3024029a30e002c6dc81f703d207740fa836d0ace0cd4915802f01fa00a43a58260805f026c04e843c8053002c6dc81e906da0b0407e808114da0e2c22b80f88017159c19a8db90112015c06e80d9005e002c011809b011a052c8c380471f9e1bdc0aa86e50dce00cc02984ed00523f5a029c07d238a1124243804301f900ce2a080c90bd2082407e40298ace015c044802f1b72463c19a84ed008e3f3c06c80dd0016008c04d82c1049a02348c38669097e0a1c14181a30066004c22b80fd01fe066c014840701c63cca023c00b0112036406e8023011a461c02b85670136052c1608093034a444419a85930dda167c2e180ed090614d4000898503be13b47eb80810c2a19c400bc45717f608ac639400b8ace015c044802f01ba0cd400b80f100e635cc00c84930586052c27683170016091c019c6f702aa161437287b909a610d4300402f8112015c06e925900ae018c0448db90ace0334017814b0136011c19a80dd0926002c18b840f24fe444416186eb0de20a8c06c87070b2604ec07b82c50b161a7c02a86c1054216c409390850a0a3bc401981cd020a04341778052821b374c16d8dc4820b19cc086403387621aa4482818f06ae04141d180331546183c6e94105888219cc79340f78112037402b806324fe4444378813b066a159c0a5809b008e13b420780190926002c18b82c3018214dc2bf84d3050e0ebc4b780d70209018e88886eb0de202242c9845d013602447dc901b09c100be2cc91110e0e0224055801d1fc61bc42b380dd01a2015c6dc8603058649fc04d8493008e018c18b800b022613340e681ff080e0ffc6908f371c6e374c798802f04f217ec73c40578ace44442c98db90112034406e80570dd603b40908063013e026c22e8047019a49fc18b80f7071a044a07bd11100ae1bac3788db90112159c06e87070b2603b4090809f01361174023927f062e0e3448280f724962b0207bc905031e0bd41ab840b2175027e29282290c09015e04480d901ba44442c980f700ae0ff4011809b011a024c048809f0452461c2c586ed03ae08fc08d80970562004a04bc09705e60b84755411ba2221c1c2cc801d05ea0ac4327801b16ad015e2b3808901ee03740688db922221c1c19a801701e201cc6b9849310c20c5c005806300ae04d47e786f702aa161437287b9023613340a18ebd02ba044a0a1c5671ae60224039833522221c1c6dc80d101ba03dc00b849310c20c5c005806300ae04d47e781550dee161437280f10f72046c26686c30dc210fc8c384d50286100c20083f507e61b3421585ed134e044c53a86ff02ba19648874143a2221c1c2cc801c82371b0c26a821302fa269c2d884ed0d9e134c19986590762050c08d81750e0620a43ff815d1a061a6c0dd809682bb0acc0094097812e3ada0a1c905031e1ad41ab81650d260af479241358366044c482811b8d6a03d2089ca9b15262a5c3df8a9481ef04d40a18335011203740a480f7015644443838599003a100c08d83f308ea057422e804710c2133476e81131ed9057604d8091080e229a07bc0890156036406e91110e0e159c2c985990dda423c076801d0242100c1f980f7013608a47dc40f78e9a0a7407b4149825e414c10b8fce8287022409a80dd0ace0cd40aa8149013e124c0238861062e06cc4794135811203746dc856722221c1c19a813502aa052404f8493008e218418b814282ab3f3c06b4143836624140a18357031d027e2c9809e8293022406e859308ba027e04d8093012208a48b9809e826b0224109859f0292117404d8091114e04d40a141498426167c06e904b059a04d47658f730d123db20a1c11b002504d620380128113159c2c9813d245a44ac08c85f90111044e202811a81cf132c2c540e581ce0392082c57f0b02134c1cf828708ae31846098bfb05ba319a07cc3f301f1023e2b38593022600c4047813c8033006422d849f09d902067ed86e9075e0fa409a401d948a) (ReplayFast.packedGroup 6 0xc2416c8e5d06161f0c327851100362dea013c02b001a106c00f846f02c600840338027044e346c12c8e1c804f007c0158021001a106c237824b00ce399c7138265022e347a007c02b00ce003c1178e5e803f00ac010824b00ce16b4015800d083600840338707004e3f3c88e86f70dca04f4107802d127e007c04b83e3054e24b200fc94f12ba23b400f893e804f00a4013402d849600ec29e823f0035003e0338f2702ee1e9a006c02b0042092c01d8067001a04bc00a800e801b00ac010824b082a04f4033813b0ae200341b4801501b609aa00dc01b00520aac1ea84d0804f229c0138ee08053229c11a82271d41009e1178e6a804716cc7ed838a802f009c04880170d4600ac03386f1180a08cc7fb8029019640fc1698039041e0e546b290d1063e048c24480e7004611dc22d8e06805309c400b402780560096010824a802f008400b40239fee04f400cc0cb1dfd005e015824b01220d640334011836a072c311400b8016358417d8dc280170b941718d3c800f0fdc0814005800e00148888593002204f406e800b002e177c12540178dda027a005c00b002204f408780d91b72079c06e8007000a159c29e84610a7615c42a1817f1f9e0e2c1b686e50b621b3c3dc8033230e115c1f984c8802304ec094812f0022115c1a0812b025a36e400380050016159c88887070b320dc41689195004600ec063810705da0ac400e4011800e0014005836d0b3640ec09d80c6800f0cd400880dd0136036401180190016444400386f10712079c00b82410276009424584ed0052009c1f9402986460a3491580b507e90096008813b000e090412483350ace0374002809b01b2008c00c91110de20e24932800b021e079c37687070b2616648fc84871646162c27e83f9094617bc2ff8371060e0a34014802523da02a400940298a6e02ec6258bed18b2302c2e98728804b05740238aa1056a258455783651431004600b809b0ace164c09e8083013a04ac50a8022800f005c2b38593013a001c09e8083142a0ff2003c0070016001404e80170136444419a80d9081e006401286eb0022009c05883f2804f08440b683f680230cd42078019008a092c06c82df021e36e42b38593060e0db41938323002203342a38027014615fc6b1803700e90096005856707863f3c37b85d1037d001e0058005013a36e400b809b0ace0cd40128007008603640f3810f081e006401484871f9e1bdc24581be802f002c89e8017005a0db4079809b0ace0cd42c9802f053a023c88a80dd01b2103c00c854709fa0fe40ce824120f210b2017d13d002e00b40178fdb071d00b622b86e9005900be0098335002e0014025809d0136103c00c800b01b236e40f3913d22221c1c2cc836d005e014402a80d700220ffc14b401186da079c53680cd0dbe004427680af109901463748fcf0306407c066819f078a1f94395404b802e36e489e809b000a002c2b383350b2600ec012800701b2079c087840f0086006424384ed049200a47e786f708ae160402f922b016a04e2014c5930095005e04d80050016159c19a8593002e00ec6dc8007021e103c00980190052012e2ce804b065d00a6207800b01b236e40f380d10076009489e8005067e159c8888707066a16640218019090e13b4029836d032207c484080511d8a3ab476982e700510146028811e80a700ec89e80050b324124014802f02aa3b1475682e71da5001e2b3813d0b3e269c00385af223900be0ae8046802f44f404d800b0ace444438383350b3202740178371000e04f42078019002e002c09e810f01a236e489e8005067e159c88887070b2616640098051188e3b146d8854705c611dc7564051855a03d402880530cea253c1d783bc80a7135c36e8755124a0ebc4aa405191ca23748f288ec805f44f4002800b22221c1c2cc836d005200bc0ae8047156225840388a18808f241447e86dd11a900be07983350ace164c6238ec51b620bec1718d571d5a103c19080190a8d00b60c181f0805344f488887070b32005e00e893f11b61b7449b4007813a04ec8ca83fc800b0014123800b02960db416080c1000a167c88886f107121c1c2cc91290bfa14c416a8007027a3f6c0618d2f0682007400b83a51261005e6b78ef71eae20247a64007800a17f4005814b06da14c416a82c10182167c88886f10dda164c06e85c324b2052400083f3002d001600280070296026c19a82c300160dc46dc80f3005a00a437b802723a100a60058335000e0b0c0a58371005a14740798db9000a026c0138029027a40241678ff6805b159c0cc832b011e00ba014cdb90ace001c06686a922220cd4161814b00160dc428e80f3000a026c06082a3067e1c1c26a8599004e04f488a823b013a090c1fe806f011e2854361832705421964014802d008e189c1c2807109862412023c69b0ffa1f3c36b8905071e0ba4784402d80aa13340a68d791c9234ac7bf8e8d005a17ea014c00b06e2159c88a808f064e44443838599005201542668dee8053011c3138d0d005234ec1728ddc808f34fc6f082e51b8900a60a08d0d1a1e2cbc684402781ba03640f3840f00320182002c029000e052c04d8047081e011400580d91b72079c019906922220cd4161828101e6170421680dd015e035c183828904f6030412687070202166412184ed08be014437b842b0b8e))) (q (q (ReplayFast.packedGroup 6 0x1ecc46f4009827e002403283ef07da003447a88f70fde156c479400d87de1b14009800900a60ec403287170566449405e4009801212d407a86b5015500260098009001a1c8c1d8813e801300340098009007e00ec225403f8012004c002803f129a055c46e403f801a004c01dc3bf0e450036009800d11aa055c0a98903000a0192006c00911ea004c026800d000a149c48188f70aaa14a2006c00911ea004c1df8717009a019401d91cf1e460fb447b40098026002400291ed00ca12ec009805700260024002806506be47b400687230a420154407812f0ef204f4068803f00a23adc0b485c08013008c004405787621c8a026c35d069a23d2020d1ed001d00c602d800500ca164c020806d0062017c026894f0696054c47687c3007210bc4ae86e908f10136018804100c204fc85191ed22ca01344ae80d500ae24b2030c05b008200141aa405f80820ec41e2813f11d900c6036805b00be23b409f87c30762026c04e80d102d625ec05080610d861b244a790a323da03844ae892d01ea1b8c75a87a3104a26047ec91f90061018602f88ed00b6027404d816b014225ec3e180d1027e0ec40368bf5130212948fc80db005e03d421984e3028d017e02d800500ca054c020405b930e01047de8159025201944b290ab0116028407a84551301015e1d28207054a3982006c00d02b90016006800480ab00341c74007801a001a009c00d0025014e006850c80a300342e2404d801a11f2025c00d1771011e0068bc0808b003462b4043801a0b02020c00d12d100fe0068378807b00341f8403b801a0dda01bc00d07e5002e006800a806b00341b94033801a053a018c54d005f25cc0188953001a00d40178971000a05bc01980f5010a24d201ac03112a6003401789710abe206c0198973126a0014541835700ca0edc01a809b002213b4059816a805f00cc2cc802e806300cc0178031006e428c4a24037801a001401b4031801a00140188037806a00da018c973126a00340028065001a1ba42c98fdb000a2f647dc803902d600cc1df86c90e2225ac93a803101b603d201bc0330e22166412a402989aa1924014403591c6054c019c00d12bd00c605084a50db625b2017c02f12e2055c4719187096a028407a808b08aa25b2017c97102b22322016c09d007d00ae23381e280530ab48d24025813602dc04e816a8043153c042400f83da00360068021001e466c015802900560094847802d004900ae033802b0a0600ac03380210dea1b9c1c5831302bd00b60068068805312ac0068498804f055c4ad401d812a05141c98220802f02845fa40018bc2354c2df80171fee160c2be863708e2181401e803b027604a40008021004e16fc7fb81290b3200148ef8a6d218a34bc38384450039009e2798bb9087629b46974017827a00e431b86390002008423886350bfa439c2de889d0b9a002e0028efe800318e431b80270016167c000400b82760bfa000c001004e18d431c818b22ce3fca000c6370c72009c2c98471005204bc06780270b4e1c1c2d185650c6a1f0c31c818b0b32002c00080170cbe3d8a013c0210c7211c431a85bf0b66009c8cc8775065a00a4094813b1fee2ee4005c00b02e500a631c863b0c6e0cec45990eb2061009e2cf86370c7216cc238863b004e04440ad85bf00020c4c7b38f5b18ee1bc481891431eca3fdc6b888091df5000631b86390b6618ec23880270c6a16fc0ad802d00520004748903122863fdc6a78e6f10123a5437885a706263a5a014c0210b7e18dc31a84710c7200b42dc815b0c9208ac19d8dff005204ec23d81b70d5237ec33d82f6805b04440c58ff2805308ac19d8df7025e04ec7fb8d3d1b860e044048161081a0bda013c5930b2a13ac026877521dd008e006871e803f12448a7401b80620234052401796a22d740388a4a802b0fec2e5893c8023026c22c8124801f0084033800d2222155c72b8292801b019c0068339001a019c2ed800d00ce003c01e8524801f3f6c00a8011004200ac0078017001a019c2d4801b1a5e01040fe841a8037019c1c585b9012216ec38e8a6d0a2e26242b08375036e13cc480401580220034015800f0122005c00a83e7089a16aa008c02b002200340078017012200541f3813e802b019c11c84f1131d0046006809100ce0454008800f002a00840158067082a075c006801700ce407c1c58db914d9005638e8f210042003c0158067086e0054006800f00ce004420a8091002e407c10f4015855e021c24e80b9039236d43398db6802300ac010800f001a024420d821d0c86191400d8067086e0044033802b0466301400b80150ada04248a180ad133d00560158067002a04240da8235046e36b200ac0670c9e2692008c0210056003c006841b043a16e42d98067086e004400a8237046a36b403c861f0171006e0338233180a046440a813b114a177200ac01503820d9a00acebf038a36d2007c00f00ce15c4006802302f1003e007802100ce00542d68fce801f019c006802b083601ec10e400d801e00ac006841b003e0f941f380210496019c00d903b047e080a00dc24b0076069c2d88774801f007c09480210056092c033800f022e2592007c02b0042092c01a8067004200ac125851b001a106c00f83e108de0f941f381170262058c0138235045e003c68b8e1704e639a4015824b00ce) (ReplayFast.packedGroup 5 0x24000804301d60b4c1f491f48003000c097813d0012144401c86e90002301411986048013000c85f8023000604bc09e86e9217e01142e184f909fe002a001c03100060034009800902ae237c25a9187011603d405084a88013004c062800c800700340048003002605640328555002a00fc04280f4801b000c4ad800900260034032803f01ea008400a400d800624f40018101001e04a409e8039027e165c036801312b60ee45db88270f9e1b1491e860906be157441487bb00120214188801101ea0a8c07d804101b63f4449580a1094a023402c801b12fe080c332832712f22784198802a8013000c0098031001a005c07a84b500ca0d7c004802512b6004418880410ee10096006801701ea12d40628012802f003409480310006004c09e80d1002a153c362806d0006004c04283570d6a27e44ad400d8006004c00680310026005c07a854f010a002200bc0030075004600991f300da000c4a6895b01d20852006c02711bd002600180150025000e009800500ca054c001800500ca004c018835f00da1b1400484a1001a47cc46e8941123a1f0c1db80250072026c4a48947002e05aa006c00500ca004c018835f0d8a0024250806d001a360c8b291ed0762028448f86e3063200bc49291f917ea249a006c009000a0194009803106be1574036805511be00348ec86e3076e20a441683190f221eec3cd802f082215948fc867f0d22239c472844513c2021405080f500ee0042004c01307fe002401a88df0746236a01ac031000a01948b291ed014200d448f86610d7a00bc8fc89570db6255201ad165014200c4002806506be1b8c1d18319005e47e449c86db126d0026001801312820e8c4974003800a0194018806d01d2000c46f8a0b11b5000e18380090026102c8f9803100da0014032805d0f86034401b824d006a000c1d48930806f00f409f403581361f0c01c80d100620014032805d049a000c4aa802502d605444ab40038d8e03a41af855d23b204dc50586e317de14a4413882906321834305873f0efe1eec3ff802f0216034c1c183150aca01243f0869d0b461d7c3b284d50fa61f3439887350d76196c03584f522de1a6400184510c56029c25940098026001403280310aba0c1c8f983490d8e03a41af806d094200dc00482b108221e5c3cc877b215a1bf43e7838303a617dc02781890972065a004c307027e00f40128031060e004c002806506be1f0c01c813f007a002415b809b00da05ac14c80351e523adc32f867f17de255a01bc013060e47cc002806501d200c41af806d006e237c7918a0b154900fe06f8563232a049201dcdb9001d0036009871711aa)) (q (ReplayFast.packedGroup 3 0x360048003001600142c98001013604bc09e86e923f200347e782d320a62f6417c400d84822c8c500905280170024001806d002600c4002806500021ba485180a30d8a054c08e88d90bce198441388290d7a1f3c3ff802f0db215948fc86a90b46239c0148fce801300c400680030012002c85f400d8002000c097813d00123f3c1209053019600b404d80392146007c0598b230aa1002e38380030a2a04bc09e80d10066012c02380f509ca1e52004c0010136000c09780090a46008c60340098002000c097813d05a6002418d80130626008c8cd82471d710026001800120f20904011919a8003000c097813d0072) (ReplayFast.packedGroup 2 0x604bc09e80d10002002400280650062004c1af806d00161b14006802f21aa20348568153000e206c07a843111ca251c40e85531249001e0048003000a04bc09e800b001a164c00080071f9e0eac12081f30032414a003c09b025e04f401c86e905a6148c82991e9000e007c04c8bd90039))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28077 : (runProg 6 (evenMask 217) (s28077,get4 s28077 0) p28077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1954 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h63 h70 h72 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,(R Z5030 u102 102),Z1038,Z1038⟩,⟨(R u16 Z1631 16),Z6332,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2612 113),Z7477,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4232,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1180,(R (R Z5289 u102 102) u124 124),Z1180,Z1180⟩,⟨Z1884,(R Z6597 u94 94),Z1884,Z1884⟩,⟨(R u56 Z2849 56),(R Z7599 u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z565,(R (R Z4793 u8 8) u72 72),Z565,Z565⟩,⟨Z1327,(R Z5529 u124 124),Z1327,Z1327⟩,⟨Z2155,Z6861,Z2155,Z2155⟩,⟨(R u63 (R Z3235 u47 47) 63),(R Z7702 u94 94),(R u63 (R Z3235 u47 47) 63),(R u63 (R Z3235 u47 47) 63)⟩⟩,⟨⟨Z936,(R (R (R Z4886 u8 8) u72 72) u124 124),Z936,Z936⟩,⟨Z1471,Z5693,Z1471,Z1471⟩,⟨(R u109 Z2323 109),Z7285,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3578,Z7799,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1094 u81 81),(R Z5205 u124 124),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6410,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R Z2677 u120 120),Z7502,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z300,Z4496,Z300,Z300⟩,⟨Z1200,Z5363,Z1200,Z1200⟩,⟨Z1955,Z6779,Z1955,Z1955⟩,⟨(R u113 Z2924 113),Z7628,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4816 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1390,(R Z5588 u90 90),Z1390,Z1390⟩,⟨(R u43 Z2214 43),Z7132,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3322,Z7732,Z3322,Z3322⟩⟩,⟨⟨(R Z984 u81 81),Z4942,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1518,(R Z5735 u124 124),Z1518,Z1518⟩,⟨(R Z2456 u47 47),Z7418,(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3633,Z7834,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3999 u8 8) u72 72) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1131 70),(R Z5235 u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1780 u102 102),Z6456,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2720 113),(R Z7536 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z351 u72 72),(R (R (R Z4738 u8 8) u72 72) u90 90),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5426,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2029,Z6798,Z2029,Z2029⟩,⟨(R (R Z2996 u90 90) u124 124),Z7650,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4838 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1414,(R Z5610 u90 90),Z1414,Z1414⟩,⟨(R u107 Z2238 107),Z7200,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3437,Z7758,Z3437,Z3437⟩⟩,⟨⟨Z1001,(R Z4971 u102 102),Z1001,Z1001⟩,⟨Z1580,Z5838,Z1580,Z1580⟩,⟨(R u113 Z2516 113),Z7436,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3712⟩⟩,⟨⟨⟨Z139,(R (R Z4029 u8 8) u72 72),Z139,Z139⟩,⟨Z1158,Z5258,Z1158,Z1158⟩,⟨Z1840,Z6502,Z1840,Z1840⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7569 u94 94),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4774 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1311,(R Z5482 u102 102),Z1311,Z1311⟩,⟨Z2060,Z6831,Z2060,Z2060⟩,⟨Z3105,Z7683,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4860 u8 8) u72 72) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1433,(R (R Z5640 u90 90) u124 124),Z1433,Z1433⟩,⟨(R u107 Z2270 107),Z7242,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3501,(R Z7783 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1022,Z4996,Z1022,Z1022⟩,⟨Z1601,Z6148,Z1601,Z1601⟩,⟨(R u113 Z2553 113),(R Z7456 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1063,(R Z5039 u124 124),Z1063,Z1063⟩,⟨Z1638,Z6350,Z1638,Z1638⟩,⟨Z2628,Z7481,Z2628,Z2628⟩⟩,⟨⟨Z194,Z4296,Z194,Z194⟩,⟨Z1184,Z5329,Z1184,Z1184⟩,⟨Z1888,Z6614,Z1888,Z1888⟩,⟨(R u56 Z2853 56),(R Z7604 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4800 u8 8) u72 72) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1361,Z5536,Z1361,Z1361⟩,⟨Z2177,Z7038,Z2177,Z2177⟩,⟨(R u63 (R u56 Z3269 56) 63),Z7707,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z959,Z4922,Z959,Z959⟩,⟨Z1483,(R Z5709 u102 102),Z1483,Z1483⟩,⟨(R u109 Z2327 109),Z7401,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3591,Z7808,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,(R Z5214 u102 102),Z1099,Z1099⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6420,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2682 49),Z7512,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z326,(R Z4612 u124 124),Z326,Z326⟩,⟨Z1206,Z5373,Z1206,Z1206⟩,⟨(R Z1967 u6 6),Z6783,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2946,Z7633,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4820 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1394,(R Z5592 u90 90),Z1394,Z1394⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7144 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3335,(R Z7738 u94 94),Z3335,Z3335⟩⟩,⟨⟨Z989,Z4946,Z989,Z989⟩,⟨Z1530,(R Z5758 u124 124),Z1530,Z1530⟩,⟨(R Z2486 u80 80),Z7422,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3649,Z7840,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4007 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1140 70),(R (R Z5239 u90 90) u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u43 Z1789 43),Z6464,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2734,Z7541,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4742 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1255,(R Z5438 u90 90),Z1255,Z1255⟩,⟨Z2038,Z6806,Z2038,Z2038⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7656 u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4842 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1418,(R Z5618 u90 90),Z1418,Z1418⟩,⟨Z2242,Z7216,Z2242,Z2242⟩,⟨Z3465,Z7764,Z3465,Z3465⟩⟩,⟨⟨Z1005,(R Z4979 u90 90),Z1005,Z1005⟩,⟨Z1584,Z5972,Z1584,Z1584⟩,⟨(R u49 Z2524 49),Z7442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3721⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4040 u8 8) u72 72) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1162,Z5262,Z1162,Z1162⟩,⟨Z1853,Z6540,Z1853,Z1853⟩,⟨Z2832,Z7575,Z2832,Z2832⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4778 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1315,(R Z5496 u124 124),Z1315,Z1315⟩,⟨Z2080,Z6843,Z2080,Z2080⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7690,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z894,(R (R (R Z4865 u8 8) u72 72) u124 124),Z894,Z894⟩,⟨Z1444,Z5657,Z1444,Z1444⟩,⟨(R u107 Z2277 107),Z7251,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3512,(R Z7787 u94 94),Z3512,Z3512⟩⟩,⟨⟨Z1026,(R Z5004 u102 102),Z1026,Z1026⟩,⟨Z1609,Z6298,Z1609,Z1609⟩,⟨(R u113 Z2557 113),(R Z7460 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,Z5194,Z1070,Z1070⟩,⟨Z1647,(R Z6368 u94 94),Z1647,Z1647⟩,⟨(R u56 Z2646 56),Z7485,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4424 u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1189,(R Z5342 u90 90),Z1189,Z1189⟩,⟨(R u45 Z1898 45),Z6670,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u56 Z2859 56),Z7612,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z599,(R (R Z4804 u8 8) u72 72),Z599,Z599⟩,⟨Z1381,(R Z5548 u124 124),Z1381,Z1381⟩,⟨Z2197,Z7078,Z2197,Z2197⟩,⟨(R u63 (R u56 Z3273 56) 63),Z7715,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z968,Z4926,Z968,Z968⟩,⟨Z1506,Z5718,Z1506,Z1506⟩,⟨(R u45 Z2334 45),Z7407,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3603,Z7813,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3976 u8 8) u72 72),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1106,(R Z5219 u124 124),Z1106,Z1106⟩,⟨Z1731,Z6430,Z1731,Z1731⟩,⟨(R u49 Z2700 49),Z7517,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z343,(R Z4663 u124 124),Z343,Z343⟩,⟨(R u56 Z1216 56),(R Z5379 u124 124),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2017 u47 47),Z6789,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2960,Z7637,Z2960,Z2960⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4827 u8 8) u72 72) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1399,(R Z5599 u90 90),Z1399,Z1399⟩,⟨(R u107 Z2229 107),Z7189,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3357,Z7743,Z3357,Z3357⟩⟩,⟨⟨Z993,Z4957,Z993,Z993⟩,⟨Z1572,(R Z5791 u102 102),Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z7426,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4012 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1150,(R (R Z5244 u90 90) u124 124),Z1150,Z1150⟩,⟨Z1807,Z6476,Z1807,Z1807⟩,⟨(R Z2759 u62 62),Z7552,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z459,(R (R Z4746 u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1301 u81 81) u90 90),Z5449,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2047,Z6813,Z2047,Z2047⟩,⟨Z3067,Z7663,Z3067,Z3067⟩⟩,⟨⟨Z776,(R (R Z4849 u8 8) u72 72),Z776,Z776⟩,⟨Z1422,(R (R Z5625 u90 90) u102 102),Z1422,Z1422⟩,⟨(R u43 Z2246 43),Z7227,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3488,(R Z7771 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1009,(R (R Z4983 u90 90) u102 102),Z1009,Z1009⟩,⟨(R u63 Z1588 63),Z5992,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u49 Z2529 49),Z7447,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3735⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4092 u102 102),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1166,(R Z5269 u102 102),Z1166,Z1166⟩,⟨Z1869,Z6568,Z1869,Z1869⟩,⟨(R (R Z2838 u120 120) u127 127),Z7584,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4785 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1319,(R Z5512 u90 90),Z1319,Z1319⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6851 u94 94),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u126 Z3195 126),Z7694,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z907,(R (R Z4871 u8 8) u72 72),Z907,Z907⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5669 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2307 45),(R Z7259 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3525,(R Z7791 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z1030,(R Z5009 u124 124),Z1030,Z1030⟩,⟨(R Z1620 u127 127),Z6306,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2578 49),Z7464,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1089 u81 81),Z5198,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1669,Z6392,Z1669,Z1669⟩,⟨Z2664,(R Z7492 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4440 u90 90) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1194,(R Z5347 u90 90),Z1194,Z1194⟩,⟨(R Z1939 u102 102),Z6690,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2864 56),Z7623,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4810 u8 8) u72 72) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1385,(R (R Z5563 u102 102) u124 124),Z1385,Z1385⟩,⟨(R Z2204 u110 110),(R Z7098 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3283,Z7726,Z3283,Z3283⟩⟩,⟨⟨Z979,Z4932,Z979,Z979⟩,⟨(R Z1514 u94 94),(R Z5726 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2435,Z7413,Z2435,Z2435⟩,⟨Z3616,Z7825,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3989 u8 8) u72 72),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1122,Z5225,Z1122,Z1122⟩,⟨Z1771,Z6442,Z1771,Z1771⟩,⟨(R u113 Z2713 113),Z7527,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4734 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1229,(R Z5390 u102 102),Z1229,Z1229⟩,⟨Z2023,Z6794,Z2023,Z2023⟩,⟨(R Z2968 u62 62),Z7644,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4831 u8 8) u72 72) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1410,(R Z5603 u90 90),Z1410,Z1410⟩,⟨(R u107 Z2234 107),(R Z7193 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3417,Z7753,Z3417,Z3417⟩⟩,⟨⟨Z997,Z4967,Z997,Z997⟩,⟨(R u63 Z1576 63),Z5802,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2511 113),Z7432,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4020 u8 8) u72 72) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R Z5250 u102 102),Z1154,Z1154⟩,⟨(R u107 Z1827 107),Z6486,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2787,Z7562,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4770 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1306 u81 81),(R Z5461 u124 124),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2051,(R Z6820 u94 94),Z2051,Z2051⟩,⟨Z3075,Z7677,Z3075,Z3075⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4853 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1428,(R Z5632 u90 90),Z1428,Z1428⟩,⟨(R u43 Z2250 43),Z7238,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3495,(R Z7775 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z1018,Z4991,Z1018,Z1018⟩,⟨(R u63 Z1592 63),Z6120,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2549 113),Z7451,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3759⟩⟩,⟨⟨⟨Z181,Z4212,Z181,Z181⟩,⟨Z1176,Z5279,Z1176,Z1176⟩,⟨Z1876,(R Z6580 u94 94),Z1876,Z1876⟩,⟨(R u56 Z2844 56),Z7592,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4789 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1323,Z5521,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6857,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7698 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R (R Z4878 u8 8) u72 72) u102 102),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5682 u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2319 109),Z7267,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3564,(R Z7795 u94 94),Z3564,Z3564⟩⟩,⟨⟨Z1034,(R Z5021 u102 102),Z1034,Z1034⟩,⟨(R Z1624 u127 127),(R Z6316 u94 94),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2602 113),Z7473,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1040,(R Z5031 u102 102),Z1040,Z1040⟩,⟨(R u16 Z1633 16),Z6334,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2614 113),Z7478,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4236,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1181,(R Z5295 u124 124),Z1181,Z1181⟩,⟨Z1885,(R Z6598 u94 94),Z1885,Z1885⟩,⟨(R u56 Z2850 56),(R Z7600 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4794 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1331,Z5532,Z1331,Z1331⟩,⟨Z2169,Z6864,Z2169,Z2169⟩,⟨(R u63 (R Z3236 u47 47) 63),(R Z7703 u94 94),(R u63 (R Z3236 u47 47) 63),(R u63 (R Z3236 u47 47) 63)⟩⟩,⟨⟨Z941,(R (R Z4889 u8 8) u72 72),Z941,Z941⟩,⟨Z1472,(R Z5695 u124 124),Z1472,Z1472⟩,⟨(R u109 Z2324 109),Z7286,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3579,Z7800,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3881,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1095,(R Z5209 u90 90),Z1095,Z1095⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z6414 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2678 u124 124),(R Z7503 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z315,Z4536,Z315,Z315⟩,⟨Z1201,Z5364,Z1201,Z1201⟩,⟨Z1964,Z6780,Z1964,Z1964⟩,⟨(R u113 Z2928 113),Z7629,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4817 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1391,(R Z5589 u90 90),Z1391,Z1391⟩,⟨(R u43 Z2222 43),Z7133,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3325,(R Z7733 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z985 u81 81),Z4943,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1520,Z5738,Z1520,Z1520⟩,⟨(R (R Z2483 u80 80) u110 110),Z7419,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3635,Z7835,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4000 u8 8) u72 72) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u70 Z1133 70),(R Z5236 u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1781,(R Z6458 u94 94),Z1781,Z1781⟩,⟨(R u113 Z2725 113),(R Z7537 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z352,(R (R Z4739 u8 8) u72 72),Z352,Z352⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5432 u90 90),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2032,Z6801,Z2032,Z2032⟩,⟨Z2999,Z7651,Z2999,Z2999⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4839 u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1415,(R Z5612 u90 90),Z1415,Z1415⟩,⟨(R u107 Z2239 107),Z7201,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3439,Z7759,Z3439,Z3439⟩⟩,⟨⟨Z1002,Z4973,Z1002,Z1002⟩,⟨(R u63 Z1581 63),(R Z5840 u124 124),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2518 113),Z7438,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩⟩,⟨⟨⟨Z141,(R (R Z4031 u8 8) u72 72),Z141,Z141⟩,⟨Z1159,Z5259,Z1159,Z1159⟩,⟨Z1841,Z6528,Z1841,Z1841⟩,⟨(R u56 Z2797 56),Z7570,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4775 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1312,(R (R Z5485 u102 102) u124 124),Z1312,Z1312⟩,⟨(R u56 Z2061 56),Z6834,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7686,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4861 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1434,(R (R Z5644 u90 90) u124 124),Z1434,Z1434⟩,⟨(R u107 Z2272 107),Z7246,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3503,(R Z7784 u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1023,Z4997,Z1023,Z1023⟩,⟨Z1603,Z6160,Z1603,Z1603⟩,⟨(R u113 Z2554 113),(R Z7457 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1064,Z5042,Z1064,Z1064⟩,⟨(R u16 Z1639 16),Z6354,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u56 Z2633 56),Z7482,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4320 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1185,Z5330,Z1185,Z1185⟩,⟨Z1889,Z6618,Z1889,Z1889⟩,⟨(R u56 Z2856 56),Z7606,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z589,(R (R Z4801 u8 8) u72 72),Z589,Z589⟩,⟨Z1362,Z5537,Z1362,Z1362⟩,⟨Z2178,Z7069,Z2178,Z2178⟩,⟨(R u63 Z3270 63),Z7708,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z960,Z4923,Z960,Z960⟩,⟨Z1489,Z5710,Z1489,Z1489⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7402 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3599,Z7809,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1100,Z5215,Z1100,Z1100⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6422,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2687 49),(R Z7513 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z340,(R (R Z4640 u102 102) u124 124),Z340,Z340⟩,⟨(R u56 Z1208 56),(R Z5374 u102 102),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1969 u6 6),(R Z6784 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2949,(R Z7634 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4821 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1395,(R Z5593 u90 90),Z1395,Z1395⟩,⟨(R u107 Z2226 107),Z7147,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3337,(R Z7739 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z990,Z4947,Z990,Z990⟩,⟨(R Z1541 u62 62),(R Z5771 u124 124),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u49 Z2490 49),Z7423,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3651,Z7841,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4008 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u94 94),(R Z5240 u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u43 Z1792 43),Z6466,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2737 56),Z7542,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4743 u8 8) u72 72) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1275,(R (R Z5440 u90 90) u124 124),Z1275,Z1275⟩,⟨Z2043,Z6808,Z2043,Z2043⟩,⟨(R u107 Z3041 107),(R Z7658 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4843 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1419,(R Z5619 u90 90),Z1419,Z1419⟩,⟨(R u43 Z2243 43),Z7217,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3467,Z7768,Z3467,Z3467⟩⟩,⟨⟨Z1006,(R Z4980 u90 90),Z1006,Z1006⟩,⟨(R u63 Z1585 63),Z5978,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2525 49),Z7443,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4056,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1163,Z5263,Z1163,Z1163⟩,⟨Z1858,Z6546,Z1858,Z1858⟩,⟨(R (R Z2834 u120 120) u127 127),Z7576,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4779 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1316,(R Z5500 u124 124),Z1316,Z1316⟩,⟨(R (R Z2096 u102 102) u120 120),Z6844,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u126 Z3185 126),Z7691,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z904,(R (R (R Z4868 u8 8) u72 72) u102 102),Z904,Z904⟩,⟨Z1445,Z5658,Z1445,Z1445⟩,⟨(R u45 Z2298 45),Z7253,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3517,(R Z7788 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1027,Z5005,Z1027,Z1027⟩,⟨Z1610,Z6300,Z1610,Z1610⟩,⟨(R u113 Z2558 113),Z7461,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5195 u90 90),Z1076,Z1076⟩,⟨Z1656,Z6370,Z1656,Z1656⟩,⟨(R u56 Z2647 56),Z7486,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4428 u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1191,(R Z5343 u90 90),Z1191,Z1191⟩,⟨(R u45 Z1899 45),Z6674,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2860 56),Z7619,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z605,(R (R (R Z4805 u8 8) u72 72) u102 102),Z605,Z605⟩,⟨Z1382,Z5553,Z1382,Z1382⟩,⟨Z2201,(R Z7086 u94 94),Z2201,Z2201⟩,⟨(R u63 Z3274 63),Z7721,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z970,Z4928,Z970,Z970⟩,⟨Z1507,Z5719,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7408,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3610,Z7815,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3983 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R Z5222 u90 90),Z1108,Z1108⟩,⟨Z1742,Z6434,Z1742,Z1742⟩,⟨Z2705,Z7520,Z2705,Z2705⟩⟩,⟨⟨Z344,Z4676,Z344,Z344⟩,⟨(R u56 Z1219 56),(R Z5382 u102 102),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2020 u47 47),Z6790,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2961,Z7641,Z2961,Z2961⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4828 u8 8) u72 72) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1407,(R (R Z5600 u90 90) u102 102),Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z7190,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3386,Z7744,Z3386,Z3386⟩⟩,⟨⟨Z994,(R Z4958 u102 102),Z994,Z994⟩,⟨Z1573,(R (R Z5793 u102 102) u124 124),Z1573,Z1573⟩,⟨(R u113 Z2507 113),Z7429,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4015 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1151,Z5247,Z1151,Z1151⟩,⟨(R u107 Z1815 107),Z6478,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 Z2769 126),Z7556,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z475,(R (R (R Z4748 u8 8) u72 72) u124 124),Z475,Z475⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5451 u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2048,Z6814,Z2048,Z2048⟩,⟨Z3070,Z7665,Z3070,Z3070⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4850 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1423,(R (R Z5626 u90 90) u102 102),Z1423,Z1423⟩,⟨(R u43 Z2247 43),Z7228,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3489,(R Z7772 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1014,(R Z4985 u90 90),Z1014,Z1014⟩,⟨Z1589,Z6110,Z1589,Z1589⟩,⟨(R u49 Z2530 49),Z7448,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3739⟩⟩,⟨⟨⟨Z175,Z4104,Z175,Z175⟩,⟨Z1167,Z5270,Z1167,Z1167⟩,⟨Z1870,(R Z6570 u94 94),Z1870,Z1870⟩,⟨(R u56 Z2841 56),Z7587,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4786 u8 8) u72 72) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1320,(R Z5514 u90 90),Z1320,Z1320⟩,⟨(R (R (R Z2101 u72 72) u102 102) u120 120),(R Z6852 u94 94),(R (R (R Z2101 u72 72) u102 102) u120 120),(R (R (R Z2101 u72 72) u102 102) u120 120)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7695,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z908,(R (R (R Z4873 u8 8) u72 72) u124 124),Z908,Z908⟩,⟨(R (R Z1462 u90 90) u124 124),Z5674,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2309 45),(R Z7260 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3546,(R Z7792 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z1031,(R Z5013 u102 102),Z1031,Z1031⟩,⟨(R Z1621 u127 127),Z6308,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2579 49),Z7465,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1090 u81 81),Z5199,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1672 u80 80) u94 94),Z6402,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2670,Z7493,Z2670,Z2670⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4448 u90 90),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1195,(R (R Z5349 u90 90) u124 124),Z1195,Z1195⟩,⟨Z1944,Z6751,Z1944,Z1944⟩,⟨(R u56 Z2865 56),Z7625,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4813 u8 8) u72 72) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1387,Z5572,Z1387,Z1387⟩,⟨(R Z2206 u110 110),Z7103,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u56 Z3284 56),Z7728,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z980,(R Z4934 u124 124),Z980,Z980⟩,⟨(R Z1515 u94 94),(R Z5727 u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u16 Z2451 16),(R Z7414 u94 94),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3619,Z7826,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3991 u8 8) u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1124 70),Z5228,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1772,Z6446,Z1772,Z1772⟩,⟨(R u113 Z2714 113),(R Z7531 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4735 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1232,(R Z5400 u124 124),Z1232,Z1232⟩,⟨Z2025,Z6795,Z2025,Z2025⟩,⟨(R Z2971 u62 62),Z7646,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4832 u8 8) u72 72) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1411,(R (R Z5605 u90 90) u124 124),Z1411,Z1411⟩,⟨(R u107 Z2235 107),Z7194,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3418,Z7754,Z3418,Z3418⟩⟩,⟨⟨Z998,Z4968,Z998,Z998⟩,⟨Z1577,(R Z5808 u124 124),Z1577,Z1577⟩,⟨(R u113 Z2512 113),Z7433,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4023 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,Z5252,Z1155,Z1155⟩,⟨(R u107 Z1828 107),Z6494,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u63 (R u56 Z2789 56) 63),Z7565,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4771 u8 8) u72 72) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1308,(R Z5473 u102 102),Z1308,Z1308⟩,⟨(R u56 Z2052 56),Z6824,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3076,Z7678,Z3076,Z3076⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z4854 u8 8) u72 72),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1429,(R Z5633 u90 90),Z1429,Z1429⟩,⟨(R u43 Z2251 43),(R Z7239 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3496,(R Z7776 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z1019,Z4992,Z1019,Z1019⟩,⟨Z1593,Z6124,Z1593,Z1593⟩,⟨(R u113 Z2550 113),Z7452,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3760⟩⟩,⟨⟨⟨Z182,Z4216,Z182,Z182⟩,⟨Z1177,(R Z5282 u124 124),Z1177,Z1177⟩,⟨Z1879,(R Z6586 u94 94),Z1879,Z1879⟩,⟨(R u56 Z2845 56),Z7593,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4790 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1324,Z5523,Z1324,Z1324⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6858,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u63 Z3220 63),(R Z7699 u94 94),(R u63 Z3220 63),(R u63 Z3220 63)⟩⟩,⟨⟨(R Z932 u81 81),(R (R (R (R Z4880 u8 8) u72 72) u102 102) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1466,(R (R Z5684 u102 102) u124 124),Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z7270,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3572,(R Z7796 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z1035,Z5023,Z1035,Z1035⟩,⟨Z1625,Z6318,Z1625,Z1625⟩,⟨(R u113 Z2603 113),Z7474,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1041,(R (R Z5033 u102 102) u124 124),Z1041,Z1041⟩,⟨Z1636,Z6336,Z1636,Z1636⟩,⟨(R u113 Z2616 113),Z7479,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4244 u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1182,(R Z5300 u124 124),Z1182,Z1182⟩,⟨Z1886,(R Z6600 u94 94),Z1886,Z1886⟩,⟨(R u56 Z2851 56),(R Z7601 u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4796 u8 8) u72 72) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1333,Z5533,Z1333,Z1333⟩,⟨Z2175,Z6875,Z2175,Z2175⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7704 u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z957,(R (R (R Z4891 u8 8) u72 72) u124 124),Z957,Z957⟩,⟨Z1473,(R Z5699 u124 124),Z1473,Z1473⟩,⟨(R u109 Z2325 109),Z7398,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3581,Z7803,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,Z5211,Z1096,Z1096⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6416 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7507,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z320,(R Z4592 u102 102),Z320,Z320⟩,⟨Z1203,Z5368,Z1203,Z1203⟩,⟨(R Z1965 u6 6),Z6781,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2934 113),Z7631,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R (R (R Z4818 u8 8) u72 72) u102 102),Z618,Z618⟩,⟨Z1392,(R (R Z5590 u90 90) u102 102),Z1392,Z1392⟩,⟨(R u43 Z2223 43),(R Z7137 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3326,(R Z7736 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z986 u81 81),(R Z4944 u102 102),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1521,(R Z5740 u124 124),Z1521,Z1521⟩,⟨(R (R Z2484 u80 80) u110 110),Z7420,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3639,Z7836,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4003 u8 8) u72 72),Z88,Z88⟩,⟨Z1134,(R Z5237 u90 90),Z1134,Z1134⟩,⟨(R Z1782 u102 102),(R Z6460 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2726 113),(R Z7538 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4740 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5434 u90 90),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2034,Z6802,Z2034,Z2034⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7652 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z764,(R (R Z4840 u8 8) u72 72),Z764,Z764⟩,⟨Z1416,(R (R Z5614 u90 90) u124 124),Z1416,Z1416⟩,⟨(R u107 Z2240 107),Z7207,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩,⟨⟨Z1003,Z4974,Z1003,Z1003⟩,⟨(R u63 Z1582 63),(R Z5844 u124 124),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7439,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3716⟩⟩,⟨⟨⟨Z156,(R (R Z4032 u8 8) u72 72),Z156,Z156⟩,⟨Z1160,(R Z5260 u102 102),Z1160,Z1160⟩,⟨Z1847,(R Z6534 u94 94),Z1847,Z1847⟩,⟨(R u63 Z2807 63),Z7573,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z512,(R (R (R Z4776 u8 8) u72 72) u102 102),Z512,Z512⟩,⟨Z1313,Z5489,Z1313,Z1313⟩,⟨(R u56 Z2063 56),Z6837,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7688 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4862 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1435,Z5653,Z1435,Z1435⟩,⟨(R u107 Z2273 107),Z7247,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3505,(R Z7785 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z1024,(R Z4999 u124 124),Z1024,Z1024⟩,⟨Z1604,Z6182,Z1604,Z1604⟩,⟨(R u113 Z2555 113),(R Z7458 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1065,(R Z5044 u124 124),Z1065,Z1065⟩,⟨(R u16 Z1641 16),Z6356,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u56 Z2639 56),Z7483,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4336,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1186,Z5334,Z1186,Z1186⟩,⟨Z1890,Z6620,Z1890,Z1890⟩,⟨(R u56 Z2857 56),Z7607,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z593,(R (R Z4802 u8 8) u72 72),Z593,Z593⟩,⟨Z1365,(R Z5539 u124 124),Z1365,Z1365⟩,⟨Z2179,Z7071,Z2179,Z2179⟩,⟨(R u63 Z3271 63),Z7709,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z962,(R Z4924 u90 90),Z962,Z962⟩,⟨Z1492,Z5711,Z1492,Z1492⟩,⟨(R u45 Z2330 45),Z7403,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3601,Z7810,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,Z5216,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6426,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2688 49),Z7514,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,Z4656,Z341,Z341⟩,⟨(R u56 Z1210 56),Z5375,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1996,Z6785,Z1996,Z1996⟩,⟨Z2950,Z7635,Z2950,Z2950⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1397,(R (R Z5595 u90 90) u124 124),Z1397,Z1397⟩,⟨(R u107 Z2227 107),Z7162,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3339,(R Z7740 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z991,(R Z4953 u90 90),Z991,Z991⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5780 u124 124),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2495 49),Z7424,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3653,Z7842,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4009 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z5241 u90 90),Z1148,Z1148⟩,⟨(R u43 Z1793 43),Z6468,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u56 Z2746 56),Z7543,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4744 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1293,Z5443,Z1293,Z1293⟩,⟨Z2044,(R Z6809 u94 94),Z2044,Z2044⟩,⟨(R u107 Z3045 107),(R Z7659 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4844 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1420,(R Z5620 u90 90),Z1420,Z1420⟩,⟨(R u43 Z2244 43),(R Z7218 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3472,(R Z7769 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z1007,(R Z4981 u90 90),Z1007,Z1007⟩,⟨Z1586,Z5982,Z1586,Z1586⟩,⟨(R u49 Z2526 49),(R Z7444 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3724⟩⟩,⟨⟨⟨Z165,(R Z4072 u90 90),Z165,Z165⟩,⟨Z1164,(R Z5265 u124 124),Z1164,Z1164⟩,⟨Z1862,Z6552,Z1862,Z1862⟩,⟨(R (R Z2835 u120 120) u127 127),Z7577,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4781 u8 8) u72 72) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1317,(R Z5509 u90 90),Z1317,Z1317⟩,⟨(R (R (R Z2098 u72 72) u102 102) u120 120),Z6847,(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (R Z2098 u72 72) u102 102) u120 120)⟩,⟨(R u126 Z3186 126),Z7692,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z905,(R (R Z4869 u8 8) u72 72),Z905,Z905⟩,⟨Z1447,(R Z5660 u124 124),Z1447,Z1447⟩,⟨(R u45 Z2299 45),Z7255,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3519,(R Z7789 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1028,Z5006,Z1028,Z1028⟩,⟨Z1612,Z6302,Z1612,Z1612⟩,⟨Z2574,Z7462,Z2574,Z2574⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z5196,Z1077,Z1077⟩,⟨Z1658,Z6372,Z1658,Z1658⟩,⟨Z2648,Z7488,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z232 65),(R Z4432 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,(R (R Z5344 u90 90) u102 102),Z1192,Z1192⟩,⟨(R u109 Z1930 109),Z6678,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2861 56),Z7621,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z607,(R (R Z4806 u8 8) u72 72),Z607,Z607⟩,⟨Z1383,Z5554,Z1383,Z1383⟩,⟨(R Z2202 u110 110),Z7091,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u56 Z3281 56),Z7722,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z971,(R Z4929 u102 102),Z971,Z971⟩,⟨Z1510,Z5720,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7411,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3613,Z7816,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3984 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,Z5223,Z1110,Z1110⟩,⟨Z1754,Z6438,Z1754,Z1754⟩,⟨(R u113 Z2708 113),(R Z7522 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z345,(R Z4684 u124 124),Z345,Z345⟩,⟨(R Z1222 u8 8),Z5384,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2021 u47 47),Z6791,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2962,Z7642,Z2962,Z2962⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4829 u8 8) u72 72) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1408,(R Z5601 u90 90),Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z7191,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3388,Z7746,Z3388,Z3388⟩⟩,⟨⟨Z995,(R Z4963 u124 124),Z995,Z995⟩,⟨Z1574,Z5797,Z1574,Z1574⟩,⟨(R u113 Z2508 113),Z7430,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4016 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1152,Z5248,Z1152,Z1152⟩,⟨(R u107 Z1818 107),Z6480,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u126 Z2778 126),Z7557,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4768 u8 8) u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5455,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2049,Z6817,Z2049,Z2049⟩,⟨Z3073,Z7673,Z3073,Z3073⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4851 u8 8) u72 72) u102 102),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1425,(R (R Z5627 u90 90) u102 102),Z1425,Z1425⟩,⟨(R u43 Z2248 43),(R Z7229 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3491,(R Z7773 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z1016,(R Z4986 u90 90),Z1016,Z1016⟩,⟨(R u63 Z1590 63),Z6116,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u49 Z2531 49),Z7449,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3756⟩⟩,⟨⟨⟨Z176,(R Z4112 u124 124),Z176,Z176⟩,⟨Z1168,Z5271,Z1168,Z1168⟩,⟨Z1873,(R Z6572 u94 94),Z1873,Z1873⟩,⟨(R u56 Z2842 56),(R Z7588 u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4787 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1321,(R Z5516 u90 90),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6854 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7696,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z922,(R (R (R Z4876 u8 8) u72 72) u102 102),Z922,Z922⟩,⟨(R (R Z1463 u90 90) u124 124),Z5675,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2311 45),(R Z7263 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3553,(R Z7793 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z1032,Z5016,Z1032,Z1032⟩,⟨(R Z1622 u127 127),Z6312,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u49 Z2588 49),Z7466,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1091 u81 81),(R Z5200 u102 102),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1673 u94 94),Z6404,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7497,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4452 u90 90),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1196,Z5352,Z1196,Z1196⟩,⟨Z1949,(R Z6755 u94 94),Z1949,Z1949⟩,⟨(R u49 Z2902 49),Z7626,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4814 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1388,(R Z5578 u124 124),Z1388,Z1388⟩,⟨(R u43 Z2212 43),(R Z7109 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3306 126),Z7730,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z982,Z4938,Z982,Z982⟩,⟨(R Z1516 u94 94),(R (R Z5729 u102 102) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u16 Z2454 16),Z7415,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3620,Z7832,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3992 u8 8) u72 72),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1125,Z5230,Z1125,Z1125⟩,⟨(R Z1778 u102 102),Z6450,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2718 113),(R Z7534 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4736 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1238,Z5403,Z1238,Z1238⟩,⟨Z2026,Z6796,Z2026,Z2026⟩,⟨(R u126 Z2978 126),Z7647,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R Z4833 u8 8) u72 72) u90 90),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1412,(R Z5608 u90 90),Z1412,Z1412⟩,⟨(R u107 Z2236 107),Z7196,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3432,Z7755,Z3432,Z3432⟩⟩,⟨⟨Z999,Z4969,Z999,Z999⟩,⟨Z1578,(R Z5818 u102 102),Z1578,Z1578⟩,⟨(R u113 Z2513 113),Z7434,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4024 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1156,Z5253,Z1156,Z1156⟩,⟨(R u107 Z1830 107),Z6496,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7567,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4772 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1309,Z5476,Z1309,Z1309⟩,⟨(R u56 Z2055 56),Z6825,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3077,Z7680,Z3077,Z3077⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1431,(R (R Z5635 u90 90) u124 124),Z1431,Z1431⟩,⟨(R u43 Z2252 43),Z7240,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3498,(R Z7781 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z1020,Z4993,Z1020,Z1020⟩,⟨Z1599,Z6138,Z1599,Z1599⟩,⟨(R u113 Z2551 113),(R Z7453 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3761⟩⟩,⟨⟨⟨Z187,Z4220,Z187,Z187⟩,⟨Z1178,(R Z5286 u102 102),Z1178,Z1178⟩,⟨Z1880,(R Z6588 u94 94),Z1880,Z1880⟩,⟨(R u56 Z2846 56),Z7596,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4791 u8 8) u72 72) u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1325,Z5526,Z1325,Z1325⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6859,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u63 (R Z3232 u47 47) 63),(R Z7700 u94 94),(R u63 (R Z3232 u47 47) 63),(R u63 (R Z3232 u47 47) 63)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z4883 u8 8) u72 72),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1467,Z5687,Z1467,Z1467⟩,⟨(R u109 Z2321 109),Z7273,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3574,Z7797,Z3574,Z3574⟩⟩,⟨⟨Z1036,Z5024,Z1036,Z1036⟩,⟨Z1626,Z6326,Z1626,Z1626⟩,⟨(R u113 Z2604 113),Z7475,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1044,Z5036,Z1044,Z1044⟩,⟨(R u16 Z1637 16),Z6344,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2617 113),Z7480,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z193 u72 72),Z4268,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1183,Z5328,Z1183,Z1183⟩,⟨Z1887,Z6610,Z1887,Z1887⟩,⟨(R u56 Z2852 56),(R Z7603 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z579,(R (R Z4799 u8 8) u72 72),Z579,Z579⟩,⟨Z1360,(R Z5534 u102 102),Z1360,Z1360⟩,⟨Z2176,Z6877,Z2176,Z2176⟩,⟨Z3264,Z7706,Z3264,Z3264⟩⟩,⟨⟨Z958,(R (R (R Z4895 u8 8) u72 72) u124 124),Z958,Z958⟩,⟨Z1477,Z5708,Z1477,Z1477⟩,⟨(R u109 Z2326 109),Z7399,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3585,Z7804,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1097,Z5213,Z1097,Z1097⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6418,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7508,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4604,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u56 Z1205 56),(R Z5370 u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1966 u6 6),Z6782,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2937 113),Z7632,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4819 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1393,(R Z5591 u90 90),Z1393,Z1393⟩,⟨(R u43 Z2224 43),(R Z7141 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3328,(R Z7737 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z988 u81 81),Z4945,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1524,(R Z5744 u124 124),Z1524,Z1524⟩,⟨(R (R Z2485 u80 80) u110 110),Z7421,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3641,Z7838,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4004 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1137 70),(R Z5238 u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1784,Z6462,Z1784,Z1784⟩,⟨Z2731,Z7539,Z2731,Z2731⟩⟩,⟨⟨Z429,(R (R Z4741 u8 8) u72 72),Z429,Z429⟩,⟨Z1254,(R (R Z5435 u90 90) u102 102),Z1254,Z1254⟩,⟨Z2035,Z6803,Z2035,Z2035⟩,⟨(R u43 Z3009 43),(R Z7655 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z767,(R (R (R Z4841 u8 8) u72 72) u102 102),Z767,Z767⟩,⟨Z1417,(R (R Z5617 u90 90) u102 102),Z1417,Z1417⟩,⟨(R u107 Z2241 107),Z7215,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3464,Z7762,Z3464,Z3464⟩⟩,⟨⟨Z1004,(R Z4976 u124 124),Z1004,Z1004⟩,⟨Z1583,(R Z5854 u124 124),Z1583,Z1583⟩,⟨Z2522,Z7441,Z2522,Z2522⟩,Z3719⟩⟩,⟨⟨⟨Z161,(R (R (R Z4039 u8 8) u72 72) u124 124),Z161,Z161⟩,⟨Z1161,Z5261,Z1161,Z1161⟩,⟨Z1850,Z6538,Z1850,Z1850⟩,⟨Z2829,Z7574,Z2829,Z2829⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4777 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1314,Z5494,Z1314,Z1314⟩,⟨(R u56 Z2066 56),(R Z6839 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7689,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z883,(R (R Z4863 u8 8) u72 72),Z883,Z883⟩,⟨Z1439,Z5656,Z1439,Z1439⟩,⟨(R u107 Z2275 107),(R Z7248 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3506,(R Z7786 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z1025,Z5003,Z1025,Z1025⟩,⟨Z1606,Z6296,Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R Z7459 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,(R Z5048 u124 124),Z1067,Z1067⟩,⟨(R u16 Z1642 16),Z6364,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2645 56),Z7484,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4344,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1188,(R Z5340 u90 90),Z1188,Z1188⟩,⟨(R u45 Z1892 45),Z6649,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2858 56),Z7608,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z594,(R (R Z4803 u8 8) u72 72),Z594,Z594⟩,⟨Z1371,Z5546,Z1371,Z1371⟩,⟨Z2196,(R Z7073 u94 94),Z2196,Z2196⟩,⟨(R u63 (R u56 Z3272 56) 63),Z7710,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z967,Z4925,Z967,Z967⟩,⟨Z1503,Z5712,Z1503,Z1503⟩,⟨(R u45 Z2331 45),Z7406,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3602,Z7811,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3975 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,Z5217,Z1104,Z1104⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6428,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2694 49),Z7516,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z342,(R Z4661 u124 124),Z342,Z342⟩,⟨(R u56 Z1214 56),Z5376,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2006,Z6788,Z2006,Z2006⟩,⟨Z2956,Z7636,Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4826 u8 8) u72 72) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1398,(R Z5598 u90 90),Z1398,Z1398⟩,⟨(R u107 Z2228 107),Z7165,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3351,Z7742,Z3351,Z3351⟩⟩,⟨⟨Z992,Z4955,Z992,Z992⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z5789 u102 102),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u49 Z2505 49),(R Z7425 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3654,Z7847,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4011 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1149,(R Z5242 u90 90),Z1149,Z1149⟩,⟨(R u43 Z1802 43),Z6474,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u56 Z2750 56),Z7544,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4745 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1296,Z5445,Z1296,Z1296⟩,⟨Z2046,Z6810,Z2046,Z2046⟩,⟨(R (R Z3047 u124 124) u127 127),Z7662,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4846 u8 8) u72 72) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1421,(R (R Z5622 u90 90) u124 124),Z1421,Z1421⟩,⟨(R u43 Z2245 43),Z7221,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3473,(R Z7770 u94 94),Z3473,Z3473⟩⟩,⟨⟨Z1008,(R Z4982 u90 90),Z1008,Z1008⟩,⟨(R u63 Z1587 63),Z5984,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u49 Z2528 49),Z7445,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4084,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1165,Z5268,Z1165,Z1165⟩,⟨Z1863,Z6566,Z1863,Z1863⟩,⟨(R (R Z2837 u120 120) u127 127),Z7582,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4784 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1318,(R Z5510 u90 90),Z1318,Z1318⟩,⟨(R (R (R Z2099 u72 72) u102 102) u120 120),(R Z6848 u94 94),(R (R (R Z2099 u72 72) u102 102) u120 120),(R (R (R Z2099 u72 72) u102 102) u120 120)⟩,⟨(R u126 Z3189 126),Z7693,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z906,(R (R Z4870 u8 8) u72 72),Z906,Z906⟩,⟨Z1456,Z5667,Z1456,Z1456⟩,⟨(R u45 Z2300 45),(R Z7257 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3521,(R Z7790 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1029,Z5007,Z1029,Z1029⟩,⟨Z1615,Z6304,Z1615,Z1615⟩,⟨Z2575,Z7463,Z2575,Z2575⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,Z5197,Z1082,Z1082⟩,⟨Z1660,Z6380,Z1660,Z1660⟩,⟨Z2652,Z7489,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z233 65),(R Z4436 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,(R Z5346 u90 90),Z1193,Z1193⟩,⟨(R u109 Z1931 109),Z6681,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2862 56),Z7622,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z611,(R (R Z4808 u8 8) u72 72),Z611,Z611⟩,⟨Z1384,(R Z5556 u124 124),Z1384,Z1384⟩,⟨(R Z2203 u110 110),Z7095,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u56 Z3282 56),Z7725,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z972,Z4931,Z972,Z972⟩,⟨(R Z1513 u94 94),(R Z5722 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7412,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3614,Z7822,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3988 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,Z5224,Z1113,Z1113⟩,⟨Z1755,Z6440,Z1755,Z1755⟩,⟨(R u113 Z2712 113),Z7526,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z346,(R Z4700 u124 124),Z346,Z346⟩,⟨Z1228,Z5385,Z1228,Z1228⟩,⟨(R Z2022 u47 47),Z6792,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2966,(R Z7643 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R (R Z4830 u8 8) u72 72) u90 90) u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1409,(R Z5602 u90 90),Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z7192,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3403,Z7749,Z3403,Z3403⟩⟩,⟨⟨Z996,(R Z4966 u90 90),Z996,Z996⟩,⟨Z1575,(R Z5799 u124 124),Z1575,Z1575⟩,⟨(R u113 Z2509 113),Z7431,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4019 u8 8) u72 72) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1153,Z5249,Z1153,Z1153⟩,⟨(R u107 Z1819 107),Z6484,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7558,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4769 u8 8) u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5459,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2050,Z6819,Z2050,Z2050⟩,⟨Z3074,Z7676,Z3074,Z3074⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4852 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1426,(R (R (R Z5629 u90 90) u102 102) u124 124),Z1426,Z1426⟩,⟨(R u43 Z2249 43),Z7230,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3493,(R Z7774 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z1017,(R (R Z4988 u90 90) u124 124),Z1017,Z1017⟩,⟨(R u63 Z1591 63),Z6118,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2532 49),Z7450,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3758⟩⟩,⟨⟨⟨Z177,(R Z4204 u90 90),Z177,Z177⟩,⟨Z1175,Z5278,Z1175,Z1175⟩,⟨Z1875,(R Z6578 u94 94),Z1875,Z1875⟩,⟨(R u56 Z2843 56),Z7589,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4788 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1322,(R (R Z5518 u90 90) u124 124),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6855 u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7697 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R (R Z4877 u8 8) u72 72) u102 102),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1464 u124 124),(R Z5677 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7264 u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3557,(R Z7794 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z1033,(R Z5018 u124 124),Z1033,Z1033⟩,⟨(R Z1623 u127 127),(R Z6314 u94 94),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u49 Z2591 49),Z7468,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1093 u81 81),Z5201,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1674 u80 80) u94 94),Z6406,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7501,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R (R Z4460 u90 90) u124 124),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1197,Z5358,Z1197,Z1197⟩,⟨Z1954,Z6760,Z1954,Z1954⟩,⟨(R u113 Z2921 113),Z7627,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z615,(R (R Z4815 u8 8) u72 72),Z615,Z615⟩,⟨Z1389,(R Z5587 u90 90),Z1389,Z1389⟩,⟨(R u43 Z2213 43),Z7114,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7731,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z983 u81 81),(R Z4939 u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1517 u94 94),Z5732,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u16 Z2455 16),Z7417,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3632,Z7833,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3995 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u70 Z1127 70),(R Z5232 u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1779 u102 102),Z6454,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2719 113),(R Z7535 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4737 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5409 u124 124),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2028,(R Z6797 u94 94),Z2028,Z2028⟩,⟨(R u126 Z2989 126),Z7648,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z724,(R (R (R (R Z4835 u8 8) u72 72) u90 90) u124 124),Z724,Z724⟩,⟨Z1413,(R (R Z5609 u90 90) u102 102),Z1413,Z1413⟩,⟨(R u107 Z2237 107),Z7197,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3434,Z7757,Z3434,Z3434⟩⟩,⟨⟨Z1000,Z4970,Z1000,Z1000⟩,⟨(R u63 Z1579 63),(R (R Z5829 u102 102) u124 124),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2515 113),(R Z7435 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4028 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1157,(R Z5255 u124 124),Z1157,Z1157⟩,⟨Z1837,(R Z6500 u94 94),Z1837,Z1837⟩,⟨(R u63 (R u56 Z2795 56) 63),Z7568,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4773 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1310,(R Z5478 u124 124),Z1310,Z1310⟩,⟨(R u56 Z2057 56),(R Z6830 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3078,Z7682,Z3078,Z3078⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4859 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1432,(R Z5638 u90 90),Z1432,Z1432⟩,⟨(R u107 Z2269 107),Z7241,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3500,(R Z7782 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1021,(R Z4994 u102 102),Z1021,Z1021⟩,⟨Z1600,Z6140,Z1600,Z1600⟩,⟨(R u113 Z2552 113),(R Z7455 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3762⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4224 u102 102),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1179,(R Z5287 u102 102),Z1179,Z1179⟩,⟨Z1882,(R Z6596 u94 94),Z1882,Z1882⟩,⟨(R u56 Z2847 56),(R Z7597 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z559,(R (R Z4792 u8 8) u72 72),Z559,Z559⟩,⟨Z1326,Z5527,Z1326,Z1326⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6860,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u63 (R Z3234 u47 47) 63),(R Z7701 u94 94),(R u63 (R Z3234 u47 47) 63),(R u63 (R Z3234 u47 47) 63)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z4884 u8 8) u72 72),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1468,(R Z5690 u124 124),Z1468,Z1468⟩,⟨(R u109 Z2322 109),Z7282,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3575,Z7798,Z3575,Z3575⟩⟩,⟨⟨Z1037,(R Z5026 u124 124),Z1037,Z1037⟩,⟨(R u16 Z1628 16),Z6328,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2605 113),Z7476,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28077 ok28077)
