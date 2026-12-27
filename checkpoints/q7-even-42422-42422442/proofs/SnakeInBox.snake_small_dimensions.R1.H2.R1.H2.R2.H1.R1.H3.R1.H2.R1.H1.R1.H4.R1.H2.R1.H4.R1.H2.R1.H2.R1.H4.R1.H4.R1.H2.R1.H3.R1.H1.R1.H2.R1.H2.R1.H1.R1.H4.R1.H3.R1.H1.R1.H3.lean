import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s20827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819738700702728216) (lf 57349) (lf 57349)) (node (lf 57728186064937) (lf 90169349013516) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028331806735) (lf 6789203550022498926628) (lf 61028331806735) (lf 61028331806735)) (lf 2105569)) (node (node (lf 84122371432581) (lf 8265042157312772997160) (lf 84122371432581) (lf 84122371432581)) (node (lf 34637904994347) (lf 1044938477039058956) (lf 34637904994347) (lf 34637904994347)) (node (lf 118761350283414) (lf 9002839863767970807850) (lf 118761350283414) (lf 118761350283414)) (lf 3490127)) (node (node (lf 10035389090457605750796) (lf 8855446067257749012544) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407855638) (lf 846766899831537684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906676933) (lf 1098982775300456510) (lf 15906676933) (lf 15906676933)) (lf 900827138461597726)) (node (node (lf 14832279693) (lf 8781289765007005958152) (lf 14832279693) (lf 14832279693)) (node (lf 175926223028272) (lf 12617908272) (lf 175926223028272) (lf 175926223028272)) (lf 62129856946257) (lf 8264825971336519286800))) (node (node (node (lf 7158066364012550996100) (lf 756691604454309918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6789194545579406164104) (lf 6789140486433576091660) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712209) (lf 1098981674178215972) (lf 1712209) (lf 1712209)) (lf 3293453)) (node (node (lf 11476770955) (lf 7600923344060025405484) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365777) (lf 8707529813608332689422) (lf 26941189365777) (lf 26941189365777)) (node (lf 1007643) (lf 8707691961886615994416) (lf 1007643) (lf 1007643)) (lf 3211625)) (node (node (lf 936845489248239752) (lf 14161313828) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3825655849) (lf 1153018271562596372) (lf 3825655849) (lf 3825655849)) (node (lf 62129453998121) (lf 140753327587436) (lf 62129453998121) (lf 62129453998121)) (lf 94568939421740)) (node (node (lf 12751986830) (lf 8560027915313891016712) (lf 12751986830) (lf 12751986830)) (node (lf 1026930679425286276) (lf 114361557975096) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507192107185) (lf 7084324422609508073488))) (node (node (node (lf 13221601413) (lf 8855256897381701435422) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 6494019602851450667020) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843385361) (lf 1153018272770555942) (lf 62127843385361) (lf 62127843385361)) (lf 3211559)) (node (node (lf 1171471) (lf 927847081589604398) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 6494001589552452780046) (lf 62126769446929) (lf 62126769446929)) (node (lf 140752589652184) (lf 8781587024572645507120) (lf 140752589652184) (lf 140752589652184)) (lf 3441021)) (node (node (lf 10268893331) (lf 950356289538883622) (lf 10268893331) (lf 10268893331)) (node (lf 864792845495894168) (lf 8781713109969049321492) (lf 864792845495894168) (lf 864792845495894168)) (lf 1925227) (lf 1008906383028650038)) (node (node (lf 1026915284316102818) (lf 8707655911099364409352) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527523827993837576) (lf 17181474884) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 8892402629997261095088) (lf 8855301925681393827856))) (node (node (node (lf 7305658333200028598407) (lf 7084324435803647606824) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 8707655913298387664908) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 1153052357631524902) (lf 1728707) (lf 1728707)) (lf 3375425)) (node (node (lf 927820697673220230) (lf 7600959378354602573878) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1089971177395601554) (lf 1153049057485979662) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990851) (lf 1153051258925187122) (lf 1990851) (lf 1990851)) (lf 1008913528579162128)) (node (node (lf 10330573028832560988168) (lf 1071984268823871592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356211743) (lf 134151425392676) (lf 35738356211743) (lf 35738356211743)) (lf 131957302051044) (lf 1008916280780783688)) (node (node (lf 26940786663461) (lf 1153052355618258952) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 1153012775078117412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638143161) (lf 8855193843688383250456)))) (node (node (node (node (lf 1138821) (lf 864774696976515096) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 101164465455116) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 9002812838871671652388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17248821441)) (node (node (lf 92919001391241) (lf 8855446054063609479208) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060967) (lf 8707718963693170966540) (lf 61026184060967) (lf 61026184060967)) (node (lf 5973385241) (lf 1062952877561839658) (lf 5973385241) (lf 5973385241)) (lf 3490133)) (node (node (lf 114908697059469) (lf 1008916274136907848) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957911) (lf 8707610881700160389140) (lf 101717107957911) (lf 101717107957911)) (node (lf 15369543845) (lf 1071964476071067716) (lf 15369543845) (lf 15369543845)) (lf 1008895937332641822)) (node (node (lf 14765162636) (lf 96766150443016) (lf 14765162636) (lf 14765162636)) (node (lf 869299194305118384) (lf 127555160834096) (lf 869299194305118384) (lf 869299194305118384)) (lf 62129856716849) (lf 711647909048991760))) (node (node (node (lf 2483101701) (lf 7084324430306089467934) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123400) (lf 8560027917512914272268) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465169) (lf 8781532974780047196196) (lf 5436465169) (lf 5436465169)) (lf 3408153)) (node (node (lf 13624500363) (lf 7600959372857044434988) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622097) (lf 96766553096206) (lf 35737416622097) (lf 35737416622097)) (node (lf 14765670602) (lf 1044938479454978096) (lf 14765670602) (lf 14765670602)) (lf 3342703)) (node (node (lf 12013723795) (lf 1728700) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 9002812830075578630164) (lf 31339772715033) (lf 31339772715033)) (node (lf 13282160193960348811304) (lf 1153049061109858372) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 1080971124496269356)) (node (node (lf 352291) (lf 6494001586253917896712) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 12752224318) (lf 5302198343) (lf 5302198343)) (lf 141303419363505) (lf 864770297587679248))) (node (node (node (lf 1006706695) (lf 8855301933377975222302) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 7010528436916257636364) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573265) (lf 882808892198256678) (lf 123709085573265) (lf 123709085573265)) (lf 3162411)) (node (node (lf 43432789794827) (lf 927851479636181038) (lf 43432789794827) (lf 43432789794827)) (node (lf 132503030833297) (lf 846773496498749454) (lf 132503030833297) (lf 132503030833297)) (node (lf 1892581) (lf 9003074054247129382960) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 10671546515) (lf 1062965522348212272) (lf 10671546515) (lf 10671546515)) (node (lf 12819259563) (lf 91270471270436) (lf 12819259563) (lf 12819259563)) (lf 16040960235) (lf 900825489529700416)) (node (node (lf 30239724216359) (lf 8560117987306438590472) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 130857453863016) (lf 128107132035271) (lf 128107132035271)) (lf 134156727763122) (lf 927820693713305616))) (node (node (node (lf 40134926016521) (lf 8264916056523206393896) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511117) (lf 6789203536828359393292) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063486623812) (lf 7231916403891613597738) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3506497)) (node (node (lf 1187857) (lf 8265069186607118663734) (lf 1187857) (lf 1187857)) (node (lf 3422855189) (lf 96766955749396) (lf 3422855189) (lf 3422855189)) (node (lf 7315726437) (lf 936852088934760504) (lf 7315726437) (lf 7315726437)) (lf 878301993096364056)) (node (node (lf 101715094462601) (lf 6051162634893771505672) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581247) (lf 114360350015526) (lf 1581247) (lf 1581247)) (lf 130307833233580) (lf 1008919579315667022)) (node (node (lf 26940786663433) (lf 846754804666581004) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 846770199440212004) (lf 15772278987) (lf 15772278987)) (lf 134155989614776) (lf 7379472332187444281368)))) (node (node (node (node (lf 1138823) (lf 8265042148516679974936) (lf 1138823) (lf 1138823)) (node (lf 101716705222821) (lf 127552744914956) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912858267791) (lf 8707691955289546227748) (lf 114912858267791) (lf 114912858267791)) (lf 3293443)) (node (node (lf 6198790635083801870468) (lf 1080958476085477420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049810471) (lf 1153035863212032012) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101272265) (lf 8707800044979138199594) (lf 15101272265) (lf 15101272265)) (lf 3440993)) (node (node (lf 97316510998665) (lf 1080987063388209236) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841255) (lf 8707628896098669903892) (lf 105015642841255) (lf 105015642841255)) (node (lf 7449927719) (lf 1071971073140834384) (lf 7449927719) (lf 7449927719)) (lf 774711505823563816)) (node (node (lf 1302559) (lf 127552476479496) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 17181311024) (lf 1630403) (lf 1630403)) (lf 13577312605488510992464) (lf 711647911599128592))) (node (node (node (lf 4630683653) (lf 864777994169073694) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 1153011673955860492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6510223433) (lf 1153049058962374692) (lf 6510223433) (lf 6510223433)) (lf 3473695)) (node (node (lf 3020038157) (lf 1008900880974118956) (lf 3020038157) (lf 3020038157)) (node (lf 26941055115281) (lf 130851414065166) (lf 26941055115281) (lf 26941055115281)) (node (lf 778271) (lf 140750106263600) (lf 778271) (lf 778271)) (lf 3506545)) (node (node (lf 5704458261) (lf 950356289404665892) (lf 5704458261) (lf 5704458261)) (node (lf 35737953443865) (lf 9002839851673342902292) (lf 35737953443865) (lf 35737953443865)) (node (lf 16175145189) (lf 9003056057440805912656) (lf 16175145189) (lf 16175145189)) (lf 13086916654)) (node (node (lf 1400995) (lf 6494019600652427411464) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 15839232108) (lf 13893165191) (lf 13893165191)) (lf 132507057856689) (lf 7379517363785671557136))) (node (node (node (lf 10134560903) (lf 8855337962174994251806) (lf 10134560903) (lf 10134560903)) (node (lf 11068532859376786292772) (lf 8707628891700623392780) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132505178546321) (lf 1098981674312433702) (lf 132505178546321) (lf 132505178546321)) (lf 3457325)) (node (node (lf 113809185431691) (lf 1008919572671741998) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080969475564863632) (lf 882808890587643918) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1876131) (lf 9002839868166017318962) (lf 1876131) (lf 1876131)) (lf 107212047761424)) (node (node (lf 12282159239) (lf 116011094704184) (lf 12282159239) (lf 12282159239)) (node (lf 12617924778) (lf 101166076067876) (lf 12617924778) (lf 12617924778)) (lf 16040943787) (lf 105564055699520)) (node (node (lf 127005875314855) (lf 936852085713534984) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 134156257230956) (lf 128107132035269) (lf 128107132035269)) (lf 16443654372) (lf 1080943082922999824))) (node (node (node (lf 79791760605869320014209030) (lf 1008898681950552104) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739076749) (lf 7010591487311040937996) (lf 130303739076749) (lf 130303739076749)) (node (lf 974937) (lf 1153018273038991402) (lf 974937) (lf 974937)) (lf 3195205)) (node (node (lf 26939175854089) (lf 7600959383852160712768) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852204069) (lf 127553281785876) (lf 7852204069) (lf 7852204069)) (node (lf 7315693637) (lf 140750106329144) (lf 7315693637) (lf 7315693637)) (lf 927848735823216664)) (node (node (lf 828746454143238280) (lf 6789032397843495747592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564855) (lf 12617859114) (lf 1564855) (lf 1564855)) (lf 110620845065368920025317422) (lf 1080987068958376032)) (node (node (lf 57727112241161) (lf 6051198665889813790732) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436383245) (lf 1153014974101405732) (lf 5436383245) (lf 5436383245)) (lf 25502367852) (lf 819738698689396760)))) (node (node (node (node (lf 1204363) (lf 1080947480969510936) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 6125057699778824273932) (lf 128105521160357) (lf 128105521160357)) (node (lf 936862535504150670) (lf 936852087592583204) (lf 936862535504150670) (lf 936862535504150670)) (lf 3211529)) (node (node (lf 7379454317793767399556) (lf 819749695819005996) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 91277957943850287122137102) (lf 9003074034455920082956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564270233) (lf 8707664940288851722288) (lf 14564270233) (lf 14564270233)) (lf 3539297)) (node (node (lf 792713258540826760) (lf 140751649439752) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 855785096552431766) (lf 6789194534027151147028) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16040911047) (lf 1071984267280367720) (lf 16040911047) (lf 16040911047)) (lf 927848736896958504)) (node (node (lf 10551960982613777367054) (lf 6493992579054663139336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 127555295051826) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13577312604388730732592) (lf 7379454313390888255504))) (node (node (node (lf 11074084997) (lf 1080950779504082974) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 846767998806310924) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510223377) (lf 6494019617145101828134) (lf 6510223377) (lf 6510223377)) (lf 3195173)) (node (node (lf 9731940485) (lf 100061195714606) (lf 9731940485) (lf 9731940485)) (node (lf 62125695672337) (lf 7010501416418004992014) (lf 62125695672337) (lf 62125695672337)) (node (lf 193520556818520) (lf 8707746005082144538672) (lf 193520556818520) (lf 193520556818520)) (lf 3187075)) (node (node (lf 1237015) (lf 1044951123033391140) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 9002893894868871446548) (lf 12416639129) (lf 12416639129)) (node (lf 16175145129) (lf 9003083094431732973676) (lf 16175145129) (lf 16175145129)) (lf 131954482479150)) (node (node (lf 88255274378863047984037892) (lf 846773496096096264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 129755123646526) (lf 44535120437257) (lf 44535120437257)) (lf 141303419314353) (lf 7379562399781945344016))) (node (node (node (lf 11208351879) (lf 1080950779504394270) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577771) (lf 6789194529629104635916) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080978823360086160) (lf 1153035864956862502) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3424565)) (node (node (lf 113810124955787) (lf 7379562420672666271798) (lf 113810124955787) (lf 113810124955787)) (node (lf 3691405331) (lf 140750105985038) (lf 3691405331) (lf 3691405331)) (node (lf 1892515) (lf 8707746006181656166450) (lf 1892515) (lf 1892515)) (lf 900827137522073616)) (node (node (lf 31337759285257) (lf 129756533588076) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548461) (lf 114360215797796) (lf 1548461) (lf 1548461)) (lf 7584194605) (lf 1080969474624847936)) (node (node (lf 1035920284480454790) (lf 8560226073697495678984) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769540) (lf 846768000416923684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16443580601) (lf 8855148807692109463576))) (node (node (node (lf 110510650499207) (lf 8855256902879259574312) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488486540) (lf 9002839847275296391180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777815) (lf 846777896424374314) (lf 1777815) (lf 1777815)) (lf 3457353)) (node (node (lf 44531361882121) (lf 927847081992372288) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387172460662915092) (lf 6272631656766815633428) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 16443580645) (lf 9003074058645175894072) (lf 16443580645) (lf 16443580645)) (lf 89620801241118)) (node (node (lf 972878684850667656) (lf 8707493781512778776584) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356228145) (lf 134151828045866) (lf 35738356228145) (lf 35738356228145)) (lf 16040911055) (lf 7084234350616960499728)) (node (node (lf 31338833158153) (lf 6789068428839538032652) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495239061718728716) (lf 8560081973902582349860) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 2097342) (lf 1008889885857529880))))) (node (node (node (node (node (lf 90119) (lf 8264961083723387158552) (lf 90119) (lf 90119)) (node (lf 57727649128457) (lf 93467883945996) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465414) (lf 846774597486788644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2105537)) (node (node (lf 92918464454789) (lf 8855337967672552390696) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060971) (lf 1062952875548573708) (lf 61026184060971) (lf 61026184060971)) (node (lf 1777753) (lf 882808892466692138) (lf 1777753) (lf 1777753)) (lf 3539279)) (node (node (lf 10035389090457605750792) (lf 927851480038883400) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730989123407757334) (lf 8707601874500905631764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906676901) (lf 140750240579646) (lf 15906676901) (lf 15906676901)) (lf 927848736225869854)) (node (node (lf 14832607381) (lf 8707529810309797806088) (lf 14832607381) (lf 14832607381)) (node (lf 1441187619047669808) (lf 104465416306736) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 62129856946225) (lf 8855121781696298680336))) (node (node (node (lf 1089541) (lf 8264898036627138740254) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 846766899294666764) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465225) (lf 140750106165284) (lf 5436465225) (lf 5436465225)) (lf 3408145)) (node (node (lf 13624254603) (lf 864785692092792876) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 90169483231246) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810643) (lf 9002839867066505691184) (lf 1810643) (lf 1810643)) (lf 3309929)) (node (node (lf 3422724115) (lf 14161362986) (lf 3422724115) (lf 3422724115)) (node (lf 3825655833) (lf 6789203541226405904404) (lf 3825655833) (lf 3825655833)) (node (lf 13282160193960349040680) (lf 140753461805166) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 107213927120940)) (node (node (lf 104464276177038) (lf 8707601867903835865096) (lf 104464276177038) (lf 104464276177038)) (node (lf 1026930679425286276) (lf 129754720993336) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507192074449) (lf 8264916043329066860560))) (node (node (node (lf 11074183301) (lf 7379562407478526738462) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 6567806579146423091212) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 8707664934791293583398) (lf 62128917192721) (lf 62128917192721)) (lf 3227943)) (node (node (lf 25840603766799) (lf 105558753935406) (lf 25840603766799) (lf 25840603766799)) (node (lf 91882494582086001678942224) (lf 846767998940528654) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 140752589619408) (lf 1153035865627951152) (lf 140752589619408) (lf 140752589619408)) (lf 3473789)) (node (node (lf 10671562903) (lf 116011094638640) (lf 10671562903) (lf 10671562903)) (node (lf 12819341491) (lf 9003074038853966594068) (lf 12819341491) (lf 12819341491)) (lf 7449976939) (lf 1008913531129298998)) (node (node (lf 8412490009117514285188) (lf 1153018270757289992) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 127557308317776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9445818464106941382832) (lf 900799095949033488))) (node (node (node (lf 1122313) (lf 7379472340983537303592) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 8781442889593360089100) (lf 103915728511141) (lf 103915728511141)) (node (lf 1990867) (lf 6567833617236861780010) (lf 1990867) (lf 1990867)) (lf 3408193)) (node (node (lf 927828394321764490) (lf 8265042165009354391606) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825623077) (lf 1153051256509267982) (lf 3825623077) (lf 3825623077)) (node (lf 1990819) (lf 1153055656971763762) (lf 1990819) (lf 1990819)) (lf 1080971122617221136)) (node (node (lf 10330573028832560971784) (lf 140753059340392) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356146207) (lf 17181212708) (lf 35738356146207) (lf 35738356146207)) (lf 1080994218402152620) (lf 1080973874818842696)) (node (node (lf 31338833174565) (lf 78074720927756) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 6494019616045590200356) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140753864818904) (lf 774702701878804504)))) (node (node (node (node (lf 1204357) (lf 8265006119719660945432) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 12617613324) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644899552838074382) (lf 1153019372147982372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3195139)) (node (node (lf 110511187435657) (lf 819749693805674540) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637904994319) (lf 8707745985290935238668) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510288969) (lf 140750106214442) (lf 6510288969) (lf 6510288969)) (lf 3318163)) (node (node (lf 97316511015049) (lf 1080973869248577608) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015777091751) (lf 6494019607249497178132) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892455) (lf 140750643232836) (lf 1892455) (lf 1892455)) (lf 1008913529518686238)) (node (node (lf 14765490324) (lf 101164197019656) (lf 14765490324) (lf 14765490324)) (node (lf 1597507) (lf 129754184122416) (lf 1597507) (lf 1597507)) (lf 62129722695761) (lf 6715326490739862650896))) (node (node (node (lf 4630585349) (lf 774706002963824670) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034107016) (lf 8707601870102859120652) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 53331750412361) (lf 8560226089090658467876) (lf 53331750412361) (lf 53331750412361)) (lf 3424537)) (node (node (lf 909820592747806859) (lf 900814489111822380) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 62126769446959) (lf 12617629710) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843421) (lf 1062952877964492848) (lf 1843421) (lf 1843421)) (lf 3408241)) (node (node (lf 945853788350218387) (lf 15570985064) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543145) (lf 1153019371074240532) (lf 4362543145) (lf 4362543145)) (node (lf 13282160193960214593576) (lf 9003074065242245660740) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 107214597963822)) (node (node (lf 417827) (lf 846767998537875464) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 13154877508) (lf 13893181639) (lf 13893181639)) (lf 132507191877809) (lf 900799095143514128))) (node (node (node (lf 2617319431) (lf 7600959365160463040542) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 7231889365801174908940) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595473) (lf 936852087726800934) (lf 132505178595473) (lf 132505178595473)) (lf 3195179)) (node (node (lf 43432789794823) (lf 109956800512046) (lf 43432789794823) (lf 43432789794823)) (node (lf 132503030800529) (lf 1153018271159943182) (lf 132503030800529) (lf 132503030800529)) (node (lf 1925349) (lf 1153051258790969392) (lf 1925349) (lf 1925349)) (lf 13086605347)) (node (node (lf 12282159251) (lf 1071972721602969648) (lf 12282159251) (lf 12282159251)) (node (lf 104466222563498) (lf 93469494558756) (lf 104466222563498) (lf 104466222563498)) (lf 15906726091) (lf 900827140743299136)) (node (node (lf 88859811084653856798556166) (lf 8707691939896383438856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 134155988795496) (lf 114912455614601) (lf 114912455614601)) (lf 2007157) (lf 8265069165716397735952))) (node (node (node (lf 40134926082057) (lf 8855211866882985787432) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812916909) (lf 8707664920497642422284) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544182333624451366932) (lf 8560081977201117233194) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3522881)) (node (node (lf 9346855575561) (lf 1008906378532257846) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852154917) (lf 97866467393556) (lf 7852154917) (lf 7852154917)) (node (lf 7852597349) (lf 1062952878501363768) (lf 7852597349) (lf 7852597349)) (lf 864780748853870616)) (node (node (lf 101715094446217) (lf 6124949611188743929864) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372703) (lf 129753513033766) (lf 106115691372703) (lf 106115691372703)) (lf 131957302001836) (lf 123158389325908)) (node (node (lf 57727649128487) (lf 8781289767206029213708) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197963) (lf 7674611236765148987428) (lf 13893197963) (lf 13893197963)) (lf 140753059381432) (lf 774702704428941336)))) (node (node (node (node (lf 1204359) (lf 8855337958876459368472) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 129751768203276) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405666967695) (lf 9002839860469435924516) (lf 131405666967695) (lf 131405666967695)) (lf 3514795)) (node (node (lf 7379454313395251101828) (lf 7084369473998944649260) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049810447) (lf 8707908114877520871436) (lf 61026049810447) (lf 61026049810447)) (node (lf 1843417) (lf 9003074050948594499626) (lf 1843417) (lf 1843417)) (lf 3473761)) (node (node (lf 114908697043081) (lf 950349690455752712) (lf 114908697043081) (lf 114908697043081)) (node (lf 855785096552530086) (lf 9002776801278559600660) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16040927463) (lf 1098992670905106512) (lf 16040927463) (lf 16040927463)) (lf 878296496611885096)) (node (node (lf 10551960965571011592206) (lf 129751499767816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 101167015591986) (lf 1663171) (lf 1663171)) (lf 13577312605488510992432) (lf 8264852992934283558928))) (node (node (node (lf 4630814725) (lf 900806791724908574) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 6272640659568023879692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965257) (lf 9003074047650059616292) (lf 7583965257) (lf 7583965257)) (lf 3490079)) (node (node (lf 9887652990688889487364) (lf 1080958476085788716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672361) (lf 17181032462) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843297) (lf 8707718983484380266544) (lf 1843297) (lf 1843297)) (lf 3539313)) (node (node (lf 10268876947) (lf 950357388916310052) (lf 10268876947) (lf 10268876947)) (node (lf 12953526455) (lf 1153022669609173012) (lf 12953526455) (lf 12953526455)) (node (lf 15638241481) (lf 1153049061915164752) (lf 15638241481) (lf 15638241481)) (lf 123156241842222)) (node (node (lf 1466531) (lf 6789167505832317108232) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 15973449838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 141303419347153) (lf 819734302656217104))) (node (node (node (lf 11208302727) (lf 927828390294700062) (lf 11208302727) (lf 11208302727)) (node (lf 11068532859376786243596) (lf 9002776796880513089548) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353681) (lf 140750106181670) (lf 132506252353681) (lf 132506252353681)) (lf 3359023)) (node (node (lf 87420906365063) (lf 123151745450030) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564830864) (lf 1044938477173276686) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1925351) (lf 1153022671622438962) (lf 1925351) (lf 1925351)) (lf 878301992559493136)) (node (node (lf 6715326495144419672198) (lf 1098994319904112696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12752142506) (lf 12617809956) (lf 12752142506) (lf 12752142506)) (lf 15772246187) (lf 107215269298240)) (node (node (lf 127005875298439) (lf 1044938476770623496) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455598217) (lf 17181802604) (lf 114912455598217) (lf 114912455598217)) (lf 17248985321) (lf 8855446040869469945872))) (node (node (node (lf 79791760605869320014209028) (lf 1080956277062221864) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6936768500368374268044) (lf 7231952416195958210572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 729111) (lf 6789203553321033809962) (lf 729111) (lf 729111)) (lf 3342661)) (node (node (lf 44531361898505) (lf 900825484228100160) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852204053) (lf 129752305074196) (lf 7852204053) (lf 7852204053)) (node (lf 7315693605) (lf 8707746009480191049784) (lf 7315693605) (lf 7315693605)) (lf 1008895936929988632)) (node (node (lf 972861642219094152) (lf 846753704886501384) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564831) (lf 107763548586026) (lf 1564831) (lf 1564831)) (lf 16175194347) (lf 5829855753602429288464)) (node (node (lf 31339370061861) (lf 6272559594774731063308) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315529741) (lf 6567833613938326896676) (lf 7315529741) (lf 7315529741)) (lf 25502318700) (lf 864774695634190360)))) (node (node (node (node (lf 1335435) (lf 8855446045267516456984) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 6272631652368769122316) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071971074416656526) (lf 1044938478649671716) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3293449)) (node (node (lf 1006739467) (lf 8264961094718503436332) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 1153051256375050252) (lf 1450033) (lf 1450033)) (node (lf 1777817) (lf 9002812845468741419056) (lf 1777817) (lf 1777817)) (lf 3162467)) (node (node (lf 936828446616682632) (lf 140751649472524) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855784546461073558) (lf 7231916391796985692180) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16040911015) (lf 140753059151976) (lf 16040911015) (lf 16040911015)) (lf 1008898686447255592)) (node (node (lf 105014031999119) (lf 6789140484234552836104) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907571875973) (lf 134152364916786) (lf 125907571875973) (lf 125907571875973)) (lf 132507192107241) (lf 8264898028930557345808))) (node (node (node (lf 13221568645) (lf 7379517371482252951582) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 8560036924712169029644) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 846773498109362214) (lf 7583965201) (lf 7583965201)) (lf 3309861)) (node (node (lf 11611021453) (lf 1008906378532012078) (lf 11611021453) (lf 11611021453)) (node (lf 35737416572945) (lf 7231862345302922264590) (lf 35737416572945) (lf 35737416572945)) (node (lf 193520556818512) (lf 1153029268558086192) (lf 193520556818512) (lf 193520556818512)) (lf 3219847)) (node (node (lf 2080579607) (lf 1062965521542905892) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 1153029266679037972) (lf 12953526441) (lf 12953526441)) (node (lf 132506789159081) (lf 1153052362329145452) (lf 132506789159081) (lf 132506789159081)) (lf 864791194952532022)) (node (node (lf 95119098552453) (lf 7231916385199915925512) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 114362363281476) (lf 57729259970569) (lf 57729259970569)) (lf 132506789224625) (lf 7600923328666862616592))) (node (node (node (lf 13355835527) (lf 8855446048566051340318) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059301) (lf 846773496364531724) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080987069898670224) (lf 1153049059096592422) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3506485)) (node (node (lf 113810124955783) (lf 864791189650931766) (lf 113810124955783) (lf 113810124955783)) (node (lf 7717969971) (lf 8781532962685419290638) (lf 7717969971) (lf 7717969971)) (node (lf 1990891) (lf 8707908135768241799218) (lf 1990891) (lf 1990891)) (lf 89619862028304)) (node (node (lf 10330428896601853558792) (lf 134154580099188) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559213) (lf 127554355527716) (lf 12953559213) (lf 12953559213)) (lf 7584194605) (lf 1080971125838446656)) (node (node (lf 8486322021408760414342) (lf 1153049057083326472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7969930299079227113608) (lf 7674593222366639472676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17248887001) (lf 6346436649659320827928))) (node (node (node (lf 92919001325703) (lf 864783493069537320) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709974640019669132) (lf 855787292689154060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728711) (lf 7231952432688632627242) (lf 1728711) (lf 1728711)) (lf 3391821)) (node (node (lf 44533509398541) (lf 8855365002464456196160) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 6493992585651732906004) (lf 1499191) (lf 1499191)) (node (lf 15638241477) (lf 1153055657374416952) (lf 15638241477) (lf 15638241477)) (lf 107212987285534)) (node (node (lf 972878684850651272) (lf 78074452492296) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047669808) (lf 17181261866) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1080995317913796814) (lf 7379382255796850196496)) (node (node (lf 57728185999397) (lf 8707529812508821061644) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495254455284219916) (lf 8707655926492527198244) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 17181819070) (lf 1080947480969199640))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855256894083166552088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 96766418878476) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 7231925407792333471780) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17248952545)) (node (node (lf 110511187370117) (lf 8265069178910537269288) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637904994343) (lf 1071960074803331084) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510288981) (lf 936852087995236394) (lf 6510288981) (lf 6510288981)) (lf 3391829)) (node (node (lf 79724190736521) (lf 8265069196502723313736) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015777091763) (lf 9002749779680795328532) (lf 105015777091763) (lf 105015777091763)) (node (lf 16443547845) (lf 936856487249707076) (lf 16443547845) (lf 16443547845)) (lf 89620801552414)) (node (node (lf 14832607373) (lf 90169080578056) (lf 14832607373) (lf 14832607373)) (node (lf 175926222979120) (lf 107763951239216) (lf 175926222979120) (lf 175926222979120)) (lf 62129856913489) (lf 6198817656675055681552))) (node (node (node (lf 872488965) (lf 774706000413687838) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 7231862344203410636812) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6510223439) (lf 7674728330355460833316) (lf 6510223439) (lf 6510223439)) (lf 3457297)) (node (node (lf 11476787339) (lf 8265006130714777223212) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622121) (lf 91268994875406) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810635) (lf 882808892869345328) (lf 1810635) (lf 1810635)) (lf 3342697)) (node (node (lf 10134659219) (lf 14161412144) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 846774596413046804) (lf 35737953558569) (lf 35737953558569)) (node (lf 108807456308923179341512744) (lf 140753864458356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1008900885470511148)) (node (node (lf 303139) (lf 8781388844198808289288) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 134152767569976) (lf 125357547602052) (lf 125357547602052)) (lf 132507192074417) (lf 8855211853688846254096))) (node (node (node (lf 13221666949) (lf 7600923336363444011038) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 6789167508031340363788) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178595529) (lf 846777896155938854) (lf 132505178595529) (lf 132505178595529)) (lf 3309863)) (node (node (lf 43432789811215) (lf 1008911876090232878) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390276241) (lf 8707610878401625505806) (lf 97318390276241) (lf 97318390276241)) (node (lf 843877) (lf 8707908134668730171440) (lf 843877) (lf 843877)) (lf 3506557)) (node (node (lf 10268893319) (lf 950367285326413872) (lf 10268893319) (lf 10268893319)) (node (lf 12819341483) (lf 1153051256911921172) (lf 12819341483) (lf 12819341483)) (lf 7315742763) (lf 1080963977066709046)) (node (node (lf 1026913085091496068) (lf 8707664918298619166728) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485861384) (lf 129756331606096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1990771) (lf 8265042144118633463824))) (node (node (node (lf 22541666230281) (lf 7600833269868454576168) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390243469) (lf 9002803818478277361676) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 6789194546121779052586) (lf 1728659) (lf 1728659)) (lf 3440961)) (node (node (lf 927828394321764486) (lf 8855337975369133785142) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825623061) (lf 90169885884436) (lf 3825623061) (lf 3825623061)) (node (lf 8929278100447367282850) (lf 855787295641944120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 878288798956634136)) (node (node (lf 84122774184073) (lf 1071986467847127148) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307647519) (lf 97867675353126) (lf 34638307647519) (lf 34638307647519)) (lf 1080994218402152620) (lf 113262784577614)) (node (node (lf 22542605918217) (lf 6051171644292049518604) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 6567806592340562624548) (lf 1663051) (lf 1663051)) (lf 140753864818872) (lf 6715389545532692463640)))) (node (node (node (node (lf 1335429) (lf 8855301930079440338968) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 107761535320076) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405666967755) (lf 846777896021721124) (lf 131405666967755) (lf 131405666967755)) (lf 3227907)) (node (node (lf 110512261177481) (lf 94563637510188) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743847) (lf 1153029266142167052) (lf 34637770743847) (lf 34637770743847)) (node (lf 6510288921) (lf 8707718980185845383210) (lf 6510288921) (lf 6510288921)) (lf 3375457)) (node (node (lf 114908697059465) (lf 8855446071655795523656) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015777091735) (lf 6567806583544469602324) (lf 105015777091735) (lf 105015777091735)) (node (lf 7449944167) (lf 1044949475376562256) (lf 7449944167) (lf 7449944167)) (lf 1080953531370700830)) (node (node (lf 14765490316) (lf 12617580552) (lf 14765490316) (lf 14765490316)) (node (lf 565315) (lf 130853695766576) (lf 565315) (lf 565315)) (lf 62129722695729) (lf 7084261372214724771856))) (node (node (node (lf 2483134469) (lf 8264916051025648255006) (lf 2483134469) (lf 2483134469)) (node (lf 25841543503883) (lf 8781388846397831544844) (lf 25841543503883) (lf 25841543503883)) (node (lf 62128917192783) (lf 8707800041680603316260) (lf 62128917192783) (lf 62128917192783)) (lf 3522841)) (node (node (lf 1155085) (lf 8265042159511796252716) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 114358739402766) (lf 62125695688721) (lf 62125695688721)) (node (lf 794719) (lf 1071960077219250224) (lf 794719) (lf 794719)) (lf 3457393)) (node (node (lf 1220629) (lf 15839420524) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 846777894947979284) (lf 4362543129) (lf 4362543129)) (node (lf 16175145191) (lf 1153051260133146692) (lf 16175145191) (lf 16175145191)) (lf 107215269134382)) (node (node (lf 1351843) (lf 8560036922513145774088) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 13960183888) (lf 15503794375) (lf 15503794375)) (lf 141303419347177) (lf 79170474721296))) (node (node (node (lf 2617368583) (lf 900806792530427934) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 7674611223571009454092) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353737) (lf 1044938478783889446) (lf 132506252353737) (lf 132506252353737)) (lf 3326251)) (node (node (lf 43433863667727) (lf 1008916274136809518) (lf 43433863667727) (lf 43433863667727)) (node (lf 864788446778294416) (lf 846774596010393614) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1990885) (lf 846777896961245234) (lf 1990885) (lf 1990885)) (lf 878285499884830736)) (node (node (lf 10671546503) (lf 950360688390766642) (lf 10671546503) (lf 10671546503)) (node (lf 12752224434) (lf 96768029491236) (lf 12752224434) (lf 12752224434)) (lf 15906726059) (lf 927847087293972544)) (node (node (lf 88859811120682653817520134) (lf 1153022668803866632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 17181769832) (lf 128106595147913) (lf 128106595147913)) (lf 7852679253) (lf 8855364976076177129488))) (node (node (node (lf 79791760605864921497911300) (lf 864783491727212584) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 9002812825677532119052) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623764) (lf 8707655929791062081578) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3547567)) (node (node (lf 26939175854093) (lf 1080963973643927606) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852154901) (lf 101165002326036) (lf 7852154901) (lf 7852154901)) (node (lf 7047258181) (lf 1071960077756121144) (lf 7047258181) (lf 7047258181)) (lf 878307490654584856)) (node (node (lf 119307280490633) (lf 6272523563778688778248) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 17181229094) (lf 12953575583) (lf 12953575583)) (lf 1957999) (lf 131954482479188)) (node (node (lf 31338833174537) (lf 1152999579327774732) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 8707628904894762926116) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 208915397509228) (lf 8264916047727113371672)))) (node (node (node (node (lf 1335431) (lf 8265069170114444247064) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 134149814779916) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405532717199) (lf 1153022670682914852) (lf 131405532717199) (lf 131405532717199)) (lf 3547567)) (node (node (lf 7379454317793297612932) (lf 7379517379178834346028) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770711055) (lf 1153049057351761932) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101272217) (lf 1153051258388316202) (lf 15101272217) (lf 15101272217)) (lf 3490145)) (node (node (lf 114910844559501) (lf 950356287525617672) (lf 114910844559501) (lf 114910844559501)) (node (lf 855785096552530070) (lf 1153014973027663892) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15638257863) (lf 140751448539216) (lf 15638257863) (lf 15638257863)) (lf 107213658374184)) (node (node (lf 10551960982613777399830) (lf 17180983304) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 12617924658) (lf 1613893) (lf 1613893)) (lf 13577312605488510795824) (lf 8855148803294062952464))) (node (node (node (lf 9463472261) (lf 86867056115742) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 6494001588452941152268) (lf 11611234443) (lf 11611234443)) (node (lf 5436416017) (lf 1153051257985663012) (lf 5436416017) (lf 5436416017)) (lf 3522847)) (node (node (lf 9731940491) (lf 8855446056262632734764) (lf 9731940491) (lf 9731940491)) (node (lf 35737416605713) (lf 6125057700878335901710) (lf 35737416605713) (lf 35737416605713)) (node (lf 1585320401457315920) (lf 7674728336952530599984) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3252619)) (node (node (lf 10268876933) (lf 950360687451242532) (lf 10268876933) (lf 10268876933)) (node (lf 101717107875993) (lf 1098981673104474132) (lf 101717107875993) (lf 101717107875993)) (node (lf 15638241449) (lf 1153051260938453072) (lf 15638241449) (lf 15638241449)) (lf 123158389325870)) (node (node (lf 1351717) (lf 846770197561163784) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 16376103028) (lf 1646665) (lf 1646665)) (lf 141303419347121) (lf 8264961079325340647440))) (node (node (node (lf 13355786375) (lf 8265069173412979130398) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292645) (lf 1153014972490792972) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670280) (lf 8560226090190170095654) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3522863)) (node (node (lf 113809185431687) (lf 131948912214062) (lf 113809185431687) (lf 113809185431687)) (node (lf 8855301943827363070096) (lf 1062952875682791438) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1990887) (lf 1098981675117740082) (lf 1990887) (lf 1990887)) (lf 864780748316999696)) (node (node (lf 1253401) (lf 116011228954686) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 104464611000356) (lf 12953559213) (lf 12953559213)) (lf 1941613) (lf 1008911880586788928)) (node (node (lf 819747502366670982) (lf 1071960074534895624) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107668971721) (lf 17181868148) (lf 128107668971721) (lf 128107668971721)) (lf 17248985305) (lf 6346391613663047041048))) (node (node (node (lf 84122371432583) (lf 7084369471799921393704) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488486564) (lf 8560117989505461846028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 581655) (lf 8707664936990316838954) (lf 581655) (lf 581655)) (lf 3375433)) (node (node (lf 44533509398543) (lf 8265042170506912530496) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852040213) (lf 134150351650836) (lf 7852040213) (lf 7852040213)) (node (lf 6778560549) (lf 8707908139066776682552) (lf 6778560549) (lf 6778560549)) (lf 1008913529116033048)) (node (node (lf 972878684850667668) (lf 7231754255613330292744) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292319) (lf 129753781469226) (lf 12819292319) (lf 12819292319)) (lf 16175194319) (lf 684626311284719632)) (node (node (lf 26940786647049) (lf 6493920523659648335884) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315431437) (lf 6789194542823244169252) (lf 7315431437) (lf 7315431437)) (lf 17248936127) (lf 900803493190025240)))) (node (node (node (node (lf 1597579) (lf 6346436652957855711262) (lf 1597579) (lf 1597579)) (node (lf 128105521225897) (lf 6493992581253686394892) (lf 128105521225897) (lf 128105521225897)) (node (lf 1071971074416623758) (lf 1062952877159186468) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3195149)) (node (node (lf 2885787659) (lf 8855256905078282829868) (lf 2885787659) (lf 2885787659)) (node (lf 26941189365801) (lf 1153052355886694412) (lf 26941189365801) (lf 26941189365801)) (node (lf 1007691) (lf 846777896827027504) (lf 1007691) (lf 1007691)) (lf 3309923)) (node (node (lf 7674638247921714299016) (lf 140751649488910) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1515577) (lf 8707655917696434176020) (lf 1515577) (lf 1515577)) (node (lf 15503777959) (lf 1071986466303623276) (lf 15503777959) (lf 15503777959)) (lf 107213926809644)) (node (node (lf 10671538318) (lf 846766899026231304) (lf 10671538318) (lf 10671538318)) (node (lf 125357748953282) (lf 17181327410) (lf 125357748953282) (lf 125357748953282)) (lf 141303419363565) (lf 8855193839290336739344))) (node (node (node (lf 10000375941) (lf 819741999237611550) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8707610877302113878028) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 8560081975002093977638) (lf 62128917192777) (lf 62128917192777)) (lf 3326245)) (node (node (lf 11610988677) (lf 1080963973643681838) (lf 11610988677) (lf 11610988677)) (node (lf 62126769446953) (lf 8781388847497343172622) (lf 62126769446953) (lf 62126769446953)) (node (lf 1585320401457315920) (lf 8560226095687728234544) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391869)) (node (node (lf 3691192343) (lf 1098994318561935396) (lf 3691192343) (lf 3691192343)) (node (lf 12953526425) (lf 1153035863748902932) (lf 12953526425) (lf 12953526425)) (node (lf 15638012073) (lf 1153055660864077932) (lf 15638012073) (lf 15638012073)) (lf 927848737836482614)) (node (node (lf 125905692598437) (lf 7674638242969750470664) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 127556503011396) (lf 57729796874249) (lf 57729796874249)) (lf 141303419117745) (lf 864770298930003984))) (node (node (node (lf 11208417415) (lf 774711497971826728) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 7231916387398939181068) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898621072) (lf 8781713119864653971494) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3359031)) (node (node (lf 711647915559436422) (lf 8265006136212335362102) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388627) (lf 8707800029585975410702) (lf 12282388627) (lf 12282388627)) (node (lf 1925315) (lf 8781713126461723738162) (lf 1925315) (lf 1925315)) (lf 107212048072720)) (node (node (lf 10330573011789929414664) (lf 17181597884) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 129753378816036) (lf 1564735) (lf 1564735)) (lf 892973) (lf 927851487487967304)) (node (node (lf 1035927981061849222) (lf 9003074032256896827400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 8560036937906308562980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17248886969) (lf 6715371531134182948888))) (node (node (node (lf 110511187370119) (lf 8265006128515753967656) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488437388) (lf 882808890453426188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728663) (lf 8560118005998136262698) (lf 1728663) (lf 1728663)) (lf 3359055)) (node (node (lf 44533509398537) (lf 1008911876090396736) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 6567779561946705330196) (lf 31339772796967) (lf 31339772796967)) (node (lf 15638241445) (lf 882809993186279486) (lf 15638241445) (lf 15638241445)) (lf 864780749256523806)) (node (node (lf 2080595987) (lf 6051171642093026263048) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047669808) (lf 97868346441776) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1974385) (lf 7600743184681767469072)) (node (node (lf 57727112224777) (lf 9002677717688710758412) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495254455284170764) (lf 9002803831672416895012) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 1949886) (lf 7084369463003828371480))))) (node (node (node (node (node (lf 1106053) (lf 7379562404179991855128) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 97865930522636) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929465358) (lf 8707664933691781955620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17248952513)) (node (node (lf 110512261111941) (lf 1080956277062533160) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941189316623) (lf 140750105968652) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973385289) (lf 1044938479052324906) (lf 5973385289) (lf 5973385289)) (lf 3473749)) (node (node (lf 97316511015053) (lf 8855365006862502707272) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107957927) (lf 1153011674492731412) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443547813) (lf 1044942878306795588) (lf 16443547813) (lf 16443547813)) (lf 107212987596830)) (node (node (lf 12617678988) (lf 93467615510536) (lf 12617678988) (lf 12617678988)) (node (lf 141300197728441) (lf 114361021104176) (lf 141300197728441) (lf 141300197728441)) (lf 62129856913457) (lf 6346391609265000529936))) (node (node (node (lf 1409359877) (lf 6715389548831227346974) (lf 1409359877) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 7674584201973245181964) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7583965263) (lf 8707745998485074772004) (lf 7583965263) (lf 7583965263)) (lf 3522833)) (node (node (lf 13624270987) (lf 8855301941074556616748) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688745) (lf 93468018163726) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728715) (lf 936852088397889584) (lf 1728715) (lf 1728715)) (lf 3162479)) (node (node (lf 12013707411) (lf 14161428530) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 8707664924895688933396) (lf 35737953558553) (lf 35737953558553)) (node (lf 13282128667113555558440) (lf 1153035866970128452) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1008913530458210348)) (node (node (lf 319523) (lf 1153011673687425032) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 17181376568) (lf 1630279) (lf 1630279)) (lf 141303419363537) (lf 819734300642885648))) (node (node (node (lf 13221798021) (lf 864777995511398430) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 846770197829599244) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858284177) (lf 8707691956389057855526) (lf 114912858284177) (lf 114912858284177)) (lf 3326247)) (node (node (lf 43433863553039) (lf 1080969471201902638) (lf 43433863553039) (lf 43433863553039)) (node (lf 132503030833321) (lf 1153012773601722382) (lf 132503030833321) (lf 132503030833321)) (node (lf 106994141370981130044981282) (lf 8781713125362212110384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539325)) (node (node (lf 12282175639) (lf 1044951123838697520) (lf 12282175639) (lf 12282175639)) (node (lf 12685041835) (lf 1153055654958497812) (lf 12685041835) (lf 12685041835)) (lf 7449960491) (lf 1080971125167358006)) (node (node (lf 1026915284114751620) (lf 846777894142672904) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 129757942218856) (lf 114912455614661) (lf 114912455614661)) (lf 16443662515) (lf 8855337954478412857360))) (node (node (node (lf 40133852274697) (lf 774711500521963560) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577765) (lf 1153018271025725452) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327135043605) (lf 846773498377797674) (lf 64327135043605) (lf 64327135043605)) (lf 3473729)) (node (node (lf 927828394254614662) (lf 927841584434233398) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852204083) (lf 93468420816916) (lf 7852204083) (lf 7852204083)) (node (lf 1876069) (lf 882808893406216248) (lf 1876069) (lf 1876069)) (lf 107212584632344)) (node (node (lf 101715094462613) (lf 76974940848136) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 12617826342) (lf 12953575583) (lf 12953575583)) (lf 131957302050988) (lf 1008919577168183374)) (node (node (lf 57727112241189) (lf 6124958620587021942796) (lf 57727112241189) (lf 57727112241189)) (node (lf 647243) (lf 6789167521225479897124) (lf 647243) (lf 647243)) (lf 140753864687800) (lf 7084324427007554584600)))) (node (node (node (node (lf 1597573) (lf 7600959361861928157208) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 114358605185036) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967751) (lf 8560118002699601379364) (lf 131405666967751) (lf 131405666967751)) (lf 3252619)) (node (node (lf 110512261243017) (lf 1008900880973807660) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841409253391) (lf 8707800028486463782924) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973286937) (lf 8707746001783609655338) (lf 5973286937) (lf 5973286937)) (lf 3408225)) (node (node (lf 114910844559503) (lf 8855446074954330406990) (lf 114910844559503) (lf 114910844559503)) (node (lf 101717107859607) (lf 6789167512429386874900) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047274535) (lf 1062963873886077008) (lf 7047274535) (lf 7047274535)) (lf 1080971123556745246)) (node (node (lf 120958896734348) (lf 114358336749576) (lf 120958896734348) (lf 120958896734348)) (node (lf 1614019) (lf 134152230699056) (lf 1614019) (lf 1614019)) (lf 62129454063665) (lf 7379409277394614468624))) (node (node (node (lf 4630618117) (lf 8855211861385427648542) (lf 4630618117) (lf 4630618117)) (node (lf 58827026571307) (lf 9002749775282748817420) (lf 58827026571307) (lf 58827026571307)) (node (lf 53331750412305) (lf 8707908128071660404772) (lf 53331750412305) (lf 53331750412305)) (lf 3359007)) (node (node (lf 1140957195) (lf 8265069181109560524844) (lf 1140957195) (lf 1140957195)) (node (lf 35737416605737) (lf 129751902421006) (lf 35737416605737) (lf 35737416605737)) (node (lf 778319) (lf 1098981674983522352) (lf 778319) (lf 778319)) (lf 3482023)) (node (node (lf 5704425491) (lf 16376291444) (lf 5704425491) (lf 5704425491)) (node (lf 3825541145) (lf 8707691946493453205524) (lf 3825541145) (lf 3825541145)) (node (lf 15638257833) (lf 1153052359644790852) (lf 15638257833) (lf 15638257833)) (lf 109964249595950)) (node (node (lf 1368227) (lf 1153012773199069192) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 15570796648) (lf 13490512007) (lf 13490512007)) (lf 132507057856721) (lf 7084369458605781860368))) (node (node (node (lf 9597689991) (lf 8265042151815214858270) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 8560054939110678544396) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085524113) (lf 1071960076548161574) (lf 123709085524113) (lf 123709085524113)) (lf 3391789)) (node (node (lf 87420906365067) (lf 1080973869248479278) (lf 87420906365067) (lf 87420906365067)) (node (lf 1080969475564863656) (lf 846777894545326094) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1876163) (lf 8707691962986127622194) (lf 1876163) (lf 1876163)) (lf 878288798419763216)) (node (node (lf 12282224791) (lf 1098994319501459506) (lf 12282224791) (lf 12282224791)) (node (lf 12752224426) (lf 97867541135396) (lf 12752224426) (lf 12752224426)) (lf 16040943819) (lf 927848738507571264)) (node (node (lf 100616656707719) (lf 882808890184990728) (lf 100616656707719) (lf 100616656707719)) (node (lf 119311039013061) (lf 130857722298476) (lf 119311039013061) (lf 119311039013061)) (lf 958549) (lf 1008885487811330064))) (node (node (node (lf 79791760605869319544422404) (lf 900812289283047464) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884133) (lf 846777894411108364) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308434414017740820) (lf 9002803834970951778346) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178821)) (node (node (lf 44531361898509) (lf 8855446061760190873654) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825508373) (lf 12617678868) (lf 3825508373) (lf 3825508373)) (node (lf 7047258149) (lf 1098981675520393272) (lf 7047258149) (lf 7047258149)) (lf 900827138058944536)) (node (node (lf 119309428007061) (lf 6493884492663606050824) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292319) (lf 96768432144426) (lf 12819292319) (lf 12819292319)) (lf 62129856700463) (lf 1080987066810892384)) (node (node (lf 57728185999399) (lf 81373255860236) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315529797) (lf 9002776810074652622884) (lf 7315529797) (lf 7315529797)) (lf 25502367860) (lf 8855211858086892765208)))) (node (node (node (node (lf 1597575) (lf 1008889885857841176) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 17181016076) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071971074416656582) (lf 855787294299766820) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3178761)) (node (node (lf 7379454317793767399558) (lf 7600878308063751618604) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049777679) (lf 8781713105571002810380) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777865) (lf 6789203556619568693296) (lf 1777865) (lf 1777865)) (lf 3514795)) (node (node (lf 114910844559497) (lf 1044951121154342920) (lf 114910844559497) (lf 114910844559497)) (node (lf 828762948696850582) (lf 6567833605142233874452) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15638257831) (lf 1062977068025610344) (lf 15638257831) (lf 15638257831)) (lf 864783498371137576)) (node (node (lf 10551960982613777399822) (lf 6125057697579801018376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5704851525) (lf 107764085456946) (lf 5704851525) (lf 5704851525)) (lf 13577312605488242360368) (lf 7084306408210998558736))) (node (node (node (lf 10000343173) (lf 1008893184392413214) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 6789149493632830849036) (lf 15772000427) (lf 15772000427)) (node (lf 7584096337) (lf 1153055656032239652) (lf 7584096337) (lf 7584096337)) (lf 3178789)) (node (node (lf 11610988683) (lf 900819985864507438) (lf 11610988683) (lf 11610988683)) (node (lf 62126769446957) (lf 846766899428884494) (lf 62126769446957) (lf 62126769446957)) (node (lf 1585320401457315920) (lf 8560172052492199690288) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3449251)) (node (node (lf 83572884127876) (lf 116011094540324) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416639145) (lf 8707745989688981749780) (lf 12416639145) (lf 12416639145)) (node (lf 16175145161) (lf 1153052362060709992) (lf 16175145161) (lf 16175145161)) (lf 131952334995502)) (node (node (lf 3020234789) (lf 6789194527430081380360) (lf 3020234789) (lf 3020234789)) (node (lf 57729796874309) (lf 2097340) (lf 57729796874309) (lf 57729796874309)) (lf 132507057660081) (lf 8855256889685120040976))) (node (node (node (lf 10134610055) (lf 1008893184392724510) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292621) (lf 6567833600744187363340) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 8707800042780114944038) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178801)) (node (node (lf 113810124972175) (lf 1080987063388209198) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 1098981672701820942) (lf 1466419) (lf 1466419)) (node (lf 1892547) (lf 140750106279986) (lf 1892547) (lf 1892547)) (lf 878307490117713936)) (node (node (lf 31337759301641) (lf 116012436914256) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581245) (lf 107763145932836) (lf 1581245) (lf 1581245)) (lf 925805) (lf 1008913531800387648)) (node (node (lf 1035927981128999074) (lf 140750105935880) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035209) (lf 6494001601647080685604) (lf 128107132035209) (lf 128107132035209)) (lf 17248985273) (lf 7379409281792660979736))) (node (node (node (lf 92918464454791) (lf 8264961092519480180776) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707655931444491223180) (lf 8707691942095406694412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777863) (lf 9002812842170206535722) (lf 1777863) (lf 1777863)) (lf 3424585)) (node (node (lf 26939175837705) (lf 8855337980866691924032) (lf 26939175837705) (lf 26939175837705)) (node (lf 1387172460663029780) (lf 17181081620) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 15906709733) (lf 1153049060304551992) (lf 15906709733) (lf 15906709733)) (lf 1080971123154092056)) (node (node (lf 7969822186296669536392) (lf 8559919828922833928200) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 130853293113386) (lf 1581121) (lf 1581121)) (lf 16040943823) (lf 6715299469142098378768)) (node (node (lf 57727649128485) (lf 6567707499954620760076) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495254455284219972) (lf 846773497975144484) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 2097390) (lf 83568521232408)))) (node (node (node (node (lf 1597587) (lf 7379454321087469649950) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 6567779557548658819084) (lf 128104984289417) (lf 128104984289417)) (node (lf 1071970524325265550) (lf 1071960076413943844) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3244301)) (node (node (lf 9597722763) (lf 7379562415175108132908) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 846758103335731214) (lf 35737416622125) (lf 35737416622125)) (node (lf 614427) (lf 8560118009296671146032) (lf 614427) (lf 614427)) (lf 3178857)) (node (node (lf 936845489248256140) (lf 14161182740) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362543159) (lf 9002803822876323872788) (lf 4362543159) (lf 4362543159)) (node (lf 1908841) (lf 1099008064067895404) (lf 1908841) (lf 1908841)) (lf 900827139401121836)) (node (node (lf 12751986838) (lf 7231862342004387381256) (lf 12751986838) (lf 12751986838)) (node (lf 109964384813188) (lf 12617973816) (lf 109964384813188) (lf 109964384813188)) (lf 132507192107217) (lf 6715389541134645952528))) (node (node (node (lf 11074117765) (lf 8264961087021922041886) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1153012773467504652) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 8707655927592038826022) (lf 53331750363153) (lf 53331750363153)) (lf 3162407)) (node (node (lf 774698310208405636) (lf 900825483422728238) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695639569) (lf 1153011674090078222) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709823844560) (lf 8707800048277673082928) (lf 123709823844560) (lf 123709823844560)) (lf 3416479)) (node (node (lf 3691241495) (lf 140751649669156) (lf 3691241495) (lf 3691241495)) (node (lf 12416524441) (lf 8707908119275567382548) (lf 12416524441) (lf 12416524441)) (lf 8855486620552901755048) (lf 107214598209590)) (node (node (lf 774711505958748292) (lf 8560081958509419560968) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135164195684672269221896) (lf 129755526299716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9445818464107210014928) (lf 8265006115321614434320))) (node (node (node (lf 13356032135) (lf 6715389554328785485864) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 8560081960708442816524) (lf 130303739125925) (lf 130303739125925)) (node (lf 696403) (lf 9003074048749571244070) (lf 696403) (lf 696403)) (lf 3350935)) (node (node (lf 7600770206283894702214) (lf 8855301946572114755638) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308953267) (lf 8781695092272004923406) (lf 16308953267) (lf 16308953267)) (node (lf 1925283) (lf 9003074055346641010738) (lf 1925283) (lf 1925283)) (lf 1008895936393117712)) (node (node (lf 10330573028832560988180) (lf 1062977069569114216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356211759) (lf 130852890460196) (lf 35738356211759) (lf 35738356211759)) (lf 132507057823917) (lf 109964249694280)) (node (node (lf 1384489) (lf 1153051256106614792) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 8707610890496253411364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248755897) (lf 7084306412609045069848))) (node (node (node (lf 110512261111943) (lf 8855301938875533361192) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189349415) (lf 936852085981970444) (lf 26941189349415) (lf 26941189349415)) (node (lf 1630359) (lf 8707691958588081111082) (lf 1630359) (lf 1630359)) (lf 3457359)) (node (node (lf 10035389073414974177288) (lf 1080969471202066496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638441930791) (lf 6789140490831622602772) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443613413) (lf 936853188714823742) (lf 16443613413) (lf 16443613413)) (lf 878307491057238046)) (node (node (lf 12684796045) (lf 846754804398145544) (lf 12684796045) (lf 12684796045)) (node (lf 175926223028280) (lf 101166881374256) (lf 175926223028280) (lf 175926223028280)) (lf 62129856946281) (lf 684626313834856464)) (node (node (lf 31339370061833) (lf 1153002877862707212) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 1153018272636338212) (lf 1695823) (lf 1695823)) (lf 2105585) (lf 7379517368183718068248))))))
set_option maxRecDepth 524288 in
private def p20827 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x376c4144e0f816a0082706c3ab0901382e17982f518190f361e684809c1304f444940d389fa14fa067c0cf01a6008225cc4ad0971381e35b86769c0b050c04581729c070ce42f547db8756111c3ed46758cfa19d2235c45f08d537fe6ff83848c23001434586108c6b12c431a456b836215aa700c13b02bd222e1b1888a9ae708144d3468988fe05ca336c6970d11189e33686268cfb1b2433e47a5857a0aec3d24163836235ca0adc16308e6056a6f7c5e30b9237ba6ffc15f10d21992181c47308e20c0a6fec6991bf719ac1c246ad8d5e1ab232ac66d0ca9219e25888668e2712c415480c30e260e026fccdcb0cc537de0a781a29beb0f2c2404df386e217e26f8cdaf070537b60458d569bd7020403a80209bcf117c1cb84689bbf00d405f465d8d921972335c66d0cd519fe357867e9bb30dcc0cf44b5891610f425a4dcf8a2e14fa6e1c5cf1b8936d603a8dd3016a06326d8c14310c936ae033815c9b530e5c5dd4cc3891610fc25b462f8cc219a436486970c5e1a546f681948c6b376409d8699032a19b431a4c59973e2ed41788b529707057c435c69110d31adc31548679b62065235ec6bf0d7a17c2430c6690d2e1a5425c442b88562182432c36d033d218e6f3862e90bf104c2bd45c988c6172242ec4f70a7d18ce3198ddf070120761b985fc8fb7035c20c452d8b9e370a215c42b0c0221a42ff852d0bfa0d74256886b06ee0dcc1b8881d10be2174167813f05562e341c08b810cc20d143648b6f0c5e0a4c0cc47138cd236d40cb471189ee158a296c42b0bfe17d4435837710ba0b3c1558b8306c60d7c6e7442b885614b2298c6970d2914b643583771b522172215cdab0fb6178c2fb85130ada17e42f387110e2614dc29885750b461694431852d10ba219423185c9060a075c21584c310d110ae1d4848b085612bc25c8c5919861a3414386c90cfa10223edc49b0fb6219c2498869095a352c34686950d921a5c31786690bf237ac1b9881c9bd70d7409d81991bd617dc42e886b019a15d44324099875e120204bc097000e02626f7c5310a5937b623984b89bd70d741b8885f10ba0c9c6ddc2ab070536ae43083771b7636ac5db85d70bfe2e7c1bc82cf170136ee6d58dbb103a0dcc5d44dbb9b7621866df88609b7736ac5d48dbb06e2217a6f4c49b02e9379e364868c86d70dac6db4dbd893636f26b2c14d1ac93796067819c9b930cb46e44dc18912117c6e04de39a960dfc6f0c6951bbf1a5c3344dc988be122409d8dc88c13124c3044ddd833e0d340a4814f05c1376e1b78db69bb3123425c4dab9b56219a6e9c135026600826e7c85f103a36de0a7819e9b57117c2e58dd30d7e1a146e7846d025a04c43ed849b1b5636dc4348dd7895613026dbcdd30d7e117c34285cb06ae373c23681310fb636dc6eac3731b4d36ae24d83570bae05d40a18db71b55373e241848510d212ac6e74dd38d1e352c4348dd18956124c6e7c601098137362b985ee9b971afc35e4dc9826237026e1c48908be04c46e14609895618242604dc78bde15cc6a54dc588be12146e1c46d0a56352a6e0c46d02be18a634286bf0c5136fe30183690bf11a060a181748ae71a0435e452d8a5a13942b985f69b7b051c0ba4db7903a172c4308dbb10be36dc35f86bd0be60dc42fc85ff0aae21aa6dbc68f1b6d36ee2e58db986c236e418f837e9b7312c433086630d921afc31786bd1a9212842f74db79a96219a6dac6970c6536ce03181029b630dfc6d7c62f0d9219826d6c147062936ae30088689b530b3c1558b909b4f050c0cf41b9806606e26c1c0a10ad518fe036863f0d72185a28ec1af0a3a360a6cbc1af090214746cb4da589fe15a26d1c4970901368626d85629b3f126c2f44d9d80ae12026cdc1b30622075a6ccc4970a7a17a26cbc05f03b1365605282389b2706cc2e382e09b23190c31b4d8f836613341704d8d8a1e149a6c5c3af004136261c684670731361e04d80ed016536162be85609b07017c0ed4d818a3a12026aec0451ab935062a485628c3b1aec30e460b8c160012316c1ad1a8118560b086150c5907160d684fd038935fe2818d7d835a07121d2c38f074935ee289853e9af301640ec4d778a0e07060d681c08c871ae431f460f8c1e190a6bac54b0951195e0c184a883a7139401081d30042054418c42c38cae0b0a0e3c1ad0a0e171c0e3800b05c1192e32086bb0c9535ce2a682389ae306b40e343a3871e011c28483a29adf06b427e81c08c931ae43244d6d88f20c62310c68b0c4106fe0d681be9ad706b40238509038515ae2a882388acf159c265856a81cb1b2431740e381c600440724d698096143c0e54d67815212a233cc6af0cf1113e248844f097d3596069819c9ac70b0415487fa9ac307ac0f089a09abf124c30284c087c715442bd43dd87c611dc1ee4d5d871e14141d24d5b835a14240e3454f8a9e12a26acc49902ed355e24c81788a571a3c294c6bf0d09131629584c50a511a0635f868e87f30f9c1fc46138c261a026aac3391aa7126c0bc417b8472154c254417182f611e40b84d518a1a151c2b84d4f8292068a6a4c3611a9135362c285811a2d352e25684850971352609f81949a8f12b4221848d0969351605184a89a87137c2658d418086071a69fc12705c128960d281b892eb2894016802912e928965128025133d) (ReplayFast.packedGroup 6 0x100a450c49b0a720cfc2f5489f890a10c41cb86a681ab03540104893890a38a207fc0ff113e22944518605890a10c41cb84b70d1e14a4302482990c612da3d0c33f011205c234ac1431bca35946e946058b9e11a22fdc2df0b91147629a84e48a13108434a44bd8a120e920edc143033903fe03588a5097a181404587a11146121407f8e290a521a3c4528485087212da07fc8a5097a01ac302808b0f42228c21c808500fa023c03184990a6e076c22283cb11420f9c0358d951126121425b86990c4e14744148143033a030407f8481015a128c0c4451d890a12dc346867d01ca04fc0628199080e17fc1ae856d0bf5076e0358d950f4210e421584990a3a0f646b583a50992076c5b4451d80d636543d08439085614740df8b6997862da40f38b589c7719fc3494e3988ea1012453c4250805181645184850c0a38a4294868f114e108425b48a780d6126445184850a6e0f841d588a10d0b109425b460580d612642428173028620a4342842108a21e8430284b68d0b01ac24c817308fe14dc1f046058d1e14a4346867d00d6126429b8685088a228406285cf0c0a11a41ca83de8d0b01ac24c853707ba0e5434244bd9146229445384bd0f42110c24284b70d1e372c2ab85cf0be538de05681869c5b051430a4e1b893e064a69ec3ab08b512f625e88a700d6022c24c8485096e1a3c33d85291c5205cc0b8856708fe155c70d85d90bba173c69e4e29825a38a23f3c0411c2d12fe02083a080d71f9c25f88a700d622946afc4ab1abd01ae03584390f4112fe210806b0f42110c22088a5097e227a3f3c7e71c5a12244514e2d9c5a228a71ac0db033938ce04f80be897f12ac248c491097d38b66e887e71c5a2292718c3fb1c5f12742f64e2d896e1a3c2948e2b826238a62e7845e9c4f0dd42fe4e2586e617e270ec5f90bee0d742b68199080e19fc318409980ae0262314c1311b81056e314815a9c2f351405f4e13814a15aa708c54f082a0fb26d4c3ab083135a609e832302c118161d383ab1ad22282229c4ff0ac501ae22984211b5201ac2498605098536a60358453114e10cc44f84ab089d052e0a8814a90c314ac234406b914a01ac2298e11114e14e443088a11b5210c444f4e11887a10b444f88a1011a125c29e8e209b53023424b8e2090c3109422946a788d61a56294868f096d184e30986b088a71a9c34a84530ace180470e88a68d5f05240104695914a1abc34a46b98aae165234ac8a30d2a1f9c246806b096e1a3c294845f08d6172c6cc8397113d1a5634a88a28d5f1abc45146a78d72124c26186050d4e229a35cc8a3114a1ae443087e7091a12dc348886902ba04f409d8e1111251ae645287e7091a12dc035806310c21a3c29486b908d52186430806b0fce05644c78083011a36a444f48619c2621826d4c39f1b51384e24984ab097d35a61f384049ac3127c2024d5b89de2892661c4b70a56117a430c86111492f160a4812a9743146c0ee46958fce123409884b710d61a52430c7e700d62e8419b8893027a123425b869110d2057c09888a28f4b184430646c989f60e8235fc13b1c491aee0238d5a88070f9c201469580d61f9c18e83370d291ae61ca8397113e1ade29e83dc8d6b0fdc24e85f0800b001430f46af82621f9a354c3ab07b1015602a84808d4f159c352c5571789052e0a58020895b12b4430462f895a18ba0bdc1b102f51a7615787a4896312b466141b989ea06e2257c1e91ac111b60f88d68832f12c40cb41cb834e072a119c1a9046508c60d4823087330e341cc4405895e101222fc45f08d911a622f846888df117c23744bb895a12ea0c9c4b1032506662588198881712bc2054409895e1022201c4af0805101e2578406800b1ad4002460b8d76182a338c6bb0ce118e635d86388ca31abc32846258d5e189232cc6b70cb119ee35f867a8c9f1afc32746538d92194a32fc65f0d511a2e32f86a48ce7197c339461b8d16186a263c6b9098d1a6e35c86a6898f1a6c263460d8d3a131a002c60d0009382628781cd834e073225ac4ad0969381609f819589620652701c48d096f12b425b4d49896235226fbc49b1c0536f624c8e049b2b0ce46de4d83836236526bcc3371b3135560d78d789a7f06c46c14ba78a360f8a1cec38f073904ae232812a838706b40e141db835e076a0eec1af03b907660d781d883af06bc0eb41d5835e07521f6c39307d90e7e1c7839e87430e3c1d043b387220eca11cc1b104710b860d982e08d2f06cc69f4677828e3552315c36f1bed18560108dd3028205ca25ec437114d01ae6e88e170fce22942158615113e01ac453832f0bfe2e9a035c06b091a12b421e8521097a1a4435b86770c560f0c23a832f02c1185624b86150a6e17fc2f546959c12057a30ac8a30856185441488a71bb6224c19485670aae2e8a30ac8a7114a10dc09d842b0d2a0cbc30a46959a961a4435b862b114e1234713842b1a961a5434b86b11c2608140ff85570b31389e215813b11260ca4712c13102bd385e70b88a49c4710dc2ab8d349c37388445083df072a386a710c3ab088e0f8270fc5671c3b155c5e94e1b8aae0f9c1fb46858d1e1afc342845f08d2172c2ff85e29c33004c09b4615891a18546a54e1791461f9c18e8e130681185630a86989c2b14dc2f14e13891a352c09886910d6e18ac0af813b1c23)) (q (ReplayFast.packedGroup 6 0x3c561d58f1490c310c41cb8861096d3d5627f8f539d8a17f27a8c55d0be53d3e02981dc9e9b10c43e34e019c0221ac7484f4b81760d640c64f498d5a199a7a3c2ab056e1f8a6fcc37d1bf217ca309c56f1e8a184c2ca4f458ade101a7a1cdf907013d06003800901b937c606183631be2066279fc69d056a10aa72ec2bd056e10aa4b2c5570be5257e0c58e5d031925264a4895f0b0e259279ec0b703193cee1c88461090138b623c8e2c99a3334479d824b047a324a79dccc9048a31ba647ca6508ce27d2634cc69049a08fc6474c699972091c63443eb87d602aa4f8c9fb13e2092c4fa4f39836606bc18b4c8d847e3232344c4770d1113ee1f083db09f60e923e5c04f006a024a039c43b086e109c3e5407180e200040394f37828e022419a81789e6b051403e81729b53111c6d44f1b829a049401046298b9e18a2053c4a5014d371e2e78dc68e270d8c3894ed58a9a3c6a4dbc1fb136d3b362a68ecc9da30bcc76a4e7d847a39f21b2c13f06c938ae0288ed097cb00e45f241b9891238aa0d2c1a503713cce26d84d50af617f2353c4850d4d3a663198196883b107420d83b11d31384625a843d1baf1a4c35685989a3f12a4053c0a71c2130f62308391093612025eecceb1a3e0bc460e47298aae15743944b05867a126c6eb49ad89ba133c2b0421395fa2cc41718b048387084c0e144af935230f42578bdd03ea26b2798c38f072212641ef4f2f9c7e355a796cf2b18fe092c6324f2b847a09146504f29884a10c43ae4f27871e0e44045849907b53c8e2258f229e4b296453b824114893c8e1c983911c8130f64d489bf17f2079461e4e53871e0e447294f21842a3c0278fc49b08c20e4478ec14709013c6e12c85649e332bac1758ae49e2f0e5c3a94f1581a20fac20c4f138bfe17da788cec50bed1aa621d86b88a5f1114354451d8a5e1472787c2b91e1b15642ca44958956125231ac4a10c693c2e0208f098a020e922bcc517040e13f42bc4f07836606c41a84e6181423982236c1a708d93c1674185229e0712b41c14eb7807e3ada780c4fd007e070a77fc51703ad3bf630d863a9df7146c0eb4ef980b20752460c8c1018a1ea277bc51703b13bd607580b288ab0ed422a4ef3891623ca310c63b0c4202ca778c04b1dbd3bbe10580530a360762776c04b03993bae07480e29dd302940734ee7809e039a772c5871dc714342924ee1809a0a5c76fc51103953b762be8ec49db7121425b4ed98a4a3b5e34586468983029402c80e6892b12542604ed585de30824dbc1f703fa26da769c49709360252768c1651cf13b3e0148a249d9b140c12f85689d1f14342778e8f1d95217e2a4851b0b3e217a765c02d14493b2605d81869d8f3b1c17782e5180d3b1e60882e9199d3b162a485609d8713dc27f85e29d83122c25b4ebf9c5a05ca75eca5b17ee093c6554bc98a9a140c12f8564971b2f3c5c6858d17912f5e3568692935326a40fb81eb0406265a4d4cbd703fa079c4d44ebb9d7632c25ebcbd713313aee6118249150d2e6601b809496cb2d3c5b281e717313ace75d8eb3148e09145114eb3848e3aca75dca83183a090c6444eb983ce07ac5fb4eb78a06070a661c48519853ad631386989d67093c5f44c8d849a3232758c23d048208fc6008ccf1cda29a2668cbef186609045fe4c09945e30cc1268bfc97af07c45eb4be5842606fa594cb2917ca09141218a6a97cb301c1238a1e965331d45f2824f14852c8e281862c95fb2c8c5948c0905e62bf2594c2f105de2ca2591ccd116460bd46004eaf8a060702756c439086e1e0a755c437096d036e06d80d900413aa60788ab29d4f06bc0d682249d4b135c26e857a9d47132c2bd4ea183ba146c2fe4e9f8106089401f812087f70fec3474e9d8756104c1f04e9b9b02077274cc3eb0041033e74680cf03413a5e0418077004139b601f8e6c9d2b027c0704e4d88763932749c6bb04493a4624684b89d1f1494741c68b0c7938fe23c847f07bd381671f8e049b2313bc5128d910395383e0468e8290cb02e4707414982922192746c149033d3a2e2928e8980da3a1e30d86a29d0b104c22d440787ce101a357c14d0d5d37060988dc08cb70d5c0c542f788be196c17b4e838a763a0622883dc9cf739ec7418e8118cd3a0e11e8249148d3a061218a5a9cf72fdc73d8be89cff08f41258c889cfb09146554e7b847e288a73cc12502a539de0038e189ceb010c739c5071ae139c60048019026d39be02283a48a2b145424043fb8cf60fea731ce63176939b628182711ae1057e09e815e9cd7049c09b4e69872e11aa733c5c70d2d399600482389cc72e541758b529cc309840b14e5f846e139272ec03d026d196e336865a9cb7278c4bd80f71551396622184ba9caf0d84256837e9cab023c19a81471aad394e24b853707b1370609e85cf1b8139466e585ee9c9f02940104e4d8aae0fea6e0c3231b81392e0988e498646057a723c0a1047139161c984a880d301a40814e438d32189c0814e418aea105a71fc8631a950d961b2855381860662054c553015208e271ec5031c3700fc6b84dd78c06179a339c0c51c36101a2bcc1c3000e07622bbc6730c7903fe2bc857709c901ae03580ff092a375c30080fe9c5f189c3634e298756105a24ec49d07f535962ab8e2f07ed22960458170914701041cf44038752) (q (ReplayFast.packedGroup 6 0x358407f45338f22126c6dc85330f9d36e630084948a670d8409f831f06fe395c330866908e2122c32e853109761f0c1808db90b960bac17685330bfe10dc3e84533976e178c5b18af706b214cc316505186de369a6abc14500fa355a7f0cd21184609146454ba997523f845cf504f95de2ed41798b9ea09b0ba41768b6099ab0c3c6cb44d389a614fa610c26303812a960e48aa4964b2c945808c2105da300a592ccd5164a0bac59a4cd585ea0ba466a40ef81de281277ec02b1dfa01b2326c6470c9a412e0e580030465057e193815e9667033409f819882b704c40ad81b896572cac17782e919a52cae59982e3165531060f281f5188141264eb83bb1a150fa61f4841ea08f004c00c80e09dfb3bf40d24fd18d1e12ea1fdc3e7084a155c1fd84ba9f2f40dc75a8100855f3e5c15282af111d35fe6bf8279037d35f60d68fd11af94116024802501d601b2821c4e90a1e0ef42c585249d7b2d4c11e8b70944710bc25d44759f7e22f21e1cebd1445055e247847502ae0f0a820ccd518420b8c677503f865a18a281ec1c90531130e24984c2a077126c2f3428780720712026c04d050e072a57fcaff05da304a75ed03b1d7a0924541503b849e092c52d4a23983a288c75e503996c22b942338b56a06f10e425d50358d6214c425d4c559c1a118e23185d0887f10fc62a4dbb86be36ea414c43910520d92305c2dd060e00840dd8224815f0e3432086450c16186c057806c84bf097c7b0503380ae016c240816f1ced22862ff88a0a0630b046fe8e58a05f0cb41bf420b8a9a360a029c0530416076270fc57d0c02387a79cc1471e71330e2e78cc2a05b0c7c1bd4f3986723ce2034c2bb00d13d162138f44a057121422f4469890a11a2734c4871cd11f2e08287ca9e6b126479a4ddd869637726b6cd6d0bd540a6031853d07bd3fee2e385d0881312ec6a58ffa832f0314217819709760d7434685fd01ca19f42b684089b8f352c34680e51a9212846e350278582396479fcf3f0d3140963be902386560e120cbc42f0976065c346502189161214481501f863e395a80ec86706fe39462508e510cc5406e28385d09c2314847084a23849a288a80cc5cf0c65218e1b288630975405e00f800f026d40560938f72a0271474115501189fa18b20aec86b02b9403e1a18318a01b13fc2e841d385be074a805c46508c60b82786c2b71e1a17f2804c5ff0bce178c29c8340a00f17fc6f94ffd819a3ff2194c5cb1b8901960328328a00b15642f850038a6e0f72700c48d1c010ca619481609ac314cc2f441978cfa03940628199032e11d46b0500185521eda7ffc43709393c562238f149ebf00fc7af4ffd86c60662786c56d1e193fee21687c89c8b118472244b7888612da7fccff90f72110c47b4ff9887e10f43e04ff78ae617c23d3c3630f4d3fd616082b511391df615a82bb0855187e30f877c8ce715b42ca4409881219ca720c6710d4119ce2178672881311d42044c5580ce040a615c44b1c8104ae16e812a93b3276461581e518a93fce1228b709fe32d8c0f08b6c839f0d8c45e4061839e01827f7c2b707013fb61278b8a9e8f3d1c3fd829f0fdd3fae32f8646914f0ea4760868d0cfa229a7f4c2a511793f9e02181be9fcb04fc1b081989fc707a47784fe186f22e021a5c1b303620d2a7efc0431eb53f761b18dba9fb70dc42fe831b174e0d4a7ecc3a908460efa7ebc425019a101a7eac5551e4a091c1268c649b3b016c6ce4fd38b6a159a7e8c4cf00413f3e1b183809f533ea43474f3f8cd60e0234ec69d1e7e39743ce4fcd8aba155c44e4fcb856a0e027e4c0e315653f1e2b68fb48c6715642f941958c660652201c42308053f166b1877505561e0a7e1c62f05560e027e0c1470bfa103c2404fbf85821e9a7dec2bd07093eee2ba8fb49f730b0415587ac9f6f0aec4444f5f84ba3d7a7dac3710bf90cd60a3833502ed3b261ac8ec89f670eac22384fa9ab3051c04783351ab1187e06687748c1f183c30f4fb1856e3c321fcc42907f136ce0608db29f5f0d847ca4fad89563d2a7d5c3090901362e1c88d8a9f53372c2f94fa7856e0e12718c67b1b9638c27d2c23504f13e8e1b288be9f430b445c54f9f8c3a18627cec0b70295359e11e8c2282f7359c0bd4f9b827e3e5231fc46d009618fa7cccf9905560adc4474f9991ae0a7c45a4f9790e20a7c2154f958aba3e4e1bf88670d7b198c25086bc9f230d8c1b088ba9be30aa46f84f8f884e03347a24f8d81760b141394b47986e2d1c1748ce29f17048420981189eeb13247ba4f89828e0c627c3c2590acd12f602384bc9f0b0e7c4518045030d3e0e0218d7c9b030ec424041d583aa075c02e8d809f03156c15c80b114c13dfe0d681b104e5074e0d982dd03a53df61ad85668d930f443644f7b81860ab40804f798a02152c2b04f778a9a15827bac4d30ac13dce02181369d5326547548b909ee311e418a4f6f809e02427b6cba31e9f2bcc0ac89928447088c7a7822a9ed7095c7af4f6980820e92763cec7165e2c0c1718b269ecf09b42b34f65899a136c2b04f638ada1aa27b0c5031ae13d7e05080be81ab034406a4f5d846a0d3a205c47508153d6e2838d7c9eb316cc08f4f1b81860a8408045538276154a6dec6951b791d1e0cf81a1013e3c6a3a2c7450e8e008269ec3df1a7a0f727abc5011cdd) (ReplayFast.packedGroup 6 0x12f4023823b11da139e31684e70a062582476c4bd16e608ec57388ed11de27bc5bc48ed897a23b24f7c467016203fa4b0c23b0f9e009402181bf03be081c4768247178e21e45b5850f0096149c351861b016201b2476cb7507ea2dca44ec2110bc921e65e383bb177d0ad65d8824716e1011e11d8879113a23b4501850312c218b40238039056a08fc5738b73130e03dc4778b7908ce03fa477c50311dd0ad644e88ed140621e4281823b056a2854477c8bd0ad10ad644e88ed1406258401c8967008e283411d88790a0618b44f784671d5e03fc15a82b901fa283c47788ff06760bcc5044a0396de280c11e8a0096df092411f8b4a96b308fc5b8496184763d8443c48ef8b66285a476c89d10f22dbc502823b04862d34281862d15d215a445e8b8f09b635c4757800b05da0bcc5be8b7f066e0b8245ec4db0ba1228e26d8568913b21e411d889d1146237c4728185117a35d42b448e59d7a2e0246fc925047a248245ec17f117a2ba411e8ae4917b13fc45e8b8f05ea2d3245ec23b0ace05fc28084ff047a40e407f88bd130a00d446f48bd81fa22f246fc23b02fe140427f823d207203fc2b380bf013e2a8c07a88bd96b216cc5b148a3913a08ec43c892316962dc40bf818515ce35d42b484ff05ea2de244ece6d10f308ec4208805113a228c4968b75047a2ec443c8b5c914708ec125824116962dc44918878913b08ec420880516de2e2c4928245169a2e0443cc03f030a385a420c841049a091c5b7484196ea08fc5c54805940a284c1208a028f6f022422f45778ab237e227ac4f5073215dc0d246838d5e120222fc49b0d050c0e181845e8d070cfc0bc40699d6a01a232dc2a90701195632a86828a2b07245b644758b0616344b0437b854a0dea227c5150a7d073e1ae838083130e5c65a4175839e1edc0ba88df1ba223bc81b86990cd6062418e8475070906260e787b702ea237c6e888ef206e1a64335844f0312067c1ae84750701062632d81cf0f6e374447790370d1e14a4227818910f2050c402884100ce239429e8d991c7e172c1ca846911d921060ba88df065a262a32dc1cf0f6e05d446f8dd111de40dc3488869089e018c32d813902862014246832d02c1196e0e787b702ea237c6e888ef206e1a64313844f033a030423a84390205113e0e787b702ea237c4208dd111de40dc34c866b08ea3f3c45e41cf889e073a284c4ff0ac1113e227865b1009113e476818910f21e840968dc3039f3744477418982ea237c0e7880511da06244778d4b0d3219ac19588a306fd062628487b7039e201447681df0956113c7d6818911ca0e7c44e8567037e0e5c2ae81b7184d12b61b981a0839f073c420817511be376409c903f11d9073e0ba88df039e05d446f83311ba223bc24684ad1fd20e0a451c17511be0d74451450982ea237c15d8bbb11de36e44028331070a14243314bbb82ea237c15d90370d3219ac1c0838506ba0cc440288a39b4e073c420474588e612e232dc48d09721a3c284c529037223b20bac8ed02ea2014304852d11dd13ee610868e86b7125c70641759c3e23b40ba88e5072e13ec259845d0f6e10e45dd88a31f0a283c1ad80b1113905d60ba8db1108105d627d87b7087223b40ba812d198505d647684fb0f6e10e476d86990c4e126479a865b0a12061c73f80b7017a1d140a0833d02e939fe0c380ad09f61edc44e8f1b1179142627d87b7030a0d6c7be889d1f9a02c450944fb9c3e0cf424d88ed0b9e23b4242886111ca022c6f688a508fe04b409a845f0a1213ea73ec49b016a02e471a80751bd6374c720c1411bd138d671681789c3f18244774e0b892e0f82189c1b3035e0c4a69bc373069d2f6e28885470522412a4eccd3717b607c44ec4d37836a07f44ec452383963b5c2914adf95be2b6c1dd898093c3278469b83bb1a5d25d601589749bfb13dc2b04dd7858239642218dd6854f402c2544299854e15bc14c4dad828a38d234ec2e319bd11d68008474831304d405c818885631a7403582b110fe0ae43cb42b185620acc3e04da38aae37e26b0ca0501d626226a6cd45199b33342544d1d828a015266accd516992f8e1238be299ab2dbc1218a04999b153c20683ec983b16f4168488f983a223a610c529037130766af8e1f1121300e6d1853e96672ccc6a68d0d0afe343a599cd111a32162c68e4b2d965a39fc73e8c66965b2fdc60e824117d107b60fc81ed17b12ace5968e0b19dd1f463e882e705e2300a3e8cc0d05d633323e7c2151add021603e80850f933d740104027804e13ac1dd846707321f0e72085268f7b084461047b384c62f923d6ccd503a91e46279824f1d951dfe14485708e8f15742ab88b28dbb00f43a340ff81fe36fc3de44c3895a0e0224ac48d09721a64335902e81ff1eb426187d1055612543e780ff0efe1b6e246832d1bfa12e2261c4c30f221ae62ff8e248987064478985ff0aea1eb407187c9019a2aca24ac5330f2218042fb8df30ada1eb43d9813f092a1f442ba87c9019a0f9c70e842109851256299879105561254261877f08420c9c7ee866b0d661ae2299c6011c4910261af837b1b5e2cca07fcdbf0f7a37543c880ff0a661eca07fc0ff06c61eb207fc3391b721f3c24d86dd0db637cc7da83710bfe36b43e882df1f720e0433186690c5e372c29884a10bde12d420485cb0f86)))) (q (q (ReplayFast.packedGroup 6 0xde40b041938e721cd403281930e5e10f4760868f1b9619ec19d83970e610cee2ab86b4832700141c984471b523c9c06086e702763a4434680e503261284047c5571fed01a626784dd0e7215842ab860317a5019639c800507260e44032845d00d2105a032c739000a0e4c1c8801d002e019406e8069083d0196368873500ca40da034c5570675019639c86d100ca0afc38a8735071e0e443488869092e14f40478f3507be1b9c39580630ec9019636880690e72007400b836900ca03721b4c7350da21ce481b86930d5a0da2032c4970e6a110c1c7839106ce0dac0d08da70e5603043738d470d221a64434862700ca040c814871486d300141c983911ec6107a034c7390e6a1b4439683690e5e12d434c86270e02110c00e801700d20e2600283930722117420c43698e6a1b4439687010e72125c3988d4b0d321a4c31386ad0e6a110c002838f07260e442ab86a91bae15b428f841f1b660f7a034c0c101ba040c034843f00c61c54373814308bd0d560028393072230ac2ab8738867700142b686d10e6a110c38c86930d5a3c3c38e85750b2a0a6c38082bf0e2a0d541b4833b07111c6625d87348e031c043ad872d055a1b5a380c7010e720aa4371470185560b04368439987760e62378c5b11ecd13d62d58e84806700cc27a459b8a92166a365c26b1fa5129e0318974814f129c05346a58072259a33fc2651e4109c61388eb68c633c8c00242a185520a84035461386e23f02300c4270c2501a603484b089e70b041c186690a62396226bc4f3144910be125824d1401101e254847d033d100e26588bc87f710943e643f79d5a1e0421d881a87cf02940d043b393f227f417389f6871713cc7674333971a0ccc2c18587178d0cce5c5857f171105f6174873c82a70ed41d940df96ce2e041448bb28197035c0d040c98c0237ca002c4610e32001419980c906e21cd43858743027e03346df875707ce3ff4318867f1f1e1dc42ff8e1d0842108c72987608193137426b85f90bfa17fc2bd40058e32037c201840702a603a46df83331d4a3ed42fe835d0aae10941f3838b09760fec346868f0d32039433e867b0cd63e3c1fb872d0d961cac0178fef1fca352406580c902fa0012203c333084a054c6df875b09761a340728ea50e723ed40668fe502e9054e387833302a615bc37d4153880e0ccc3878557084a0e3c1c888a7206a1c042c884970a3e054c04583de880f137426b857b1f69100e06f84031e25080610081fb1331100e3788f29066615b420188a70e01100e3788f29066615f4201867d0d1a1a1476d848b0e9d100e2b686f108063f5c39740df86661a9438c80df15623c4c2b68333085e101c71d8a2281bf12cc22d8017003a037c19986a5085e1374267856115622b742ab81970e1d2bfe24b83de8d4b1a943718dbf066610941f386d70d721b3c25d868d01ca19f436880cd1c723ff2352c333084a12cc26e84cf0afa116c2b086a49563031457f4aa7954e0a445584b058d1e1a1257fc0c70df52bf63948cca90c308fc50b4769991632c41208d208ecb12346b4475d890a21823a7c76d0de21d7a109c21315fa0b9c1758afe811f023c29e8f308e7b0bbc5c94325864a0af41be4703828630f2378c4511ca50cc61988fbc88c312ac72243338e321184378870302760ccc3a7903f0ec91c66712881d0bfe3a92230c4611b721da2230c76506661d3c2308391093630f478e81430e7a371c381421395fa084c17282e918250cce582873d06663c7c80b4333960a1cf41998d950de10a1e10d828686672c1439e84cf09c217443b285cf06660e3c0988b3116720cbc38c8d79072e1d72582c765160a37043784b0589c2133c2e88b0489cf139c5a94f35829e3cea78dc12d1b293b665108a45048a29da76bc2631aed27be27583bb13dd39262838ffa92cf085c7ad425b84b639ca33ac13d1c911016076896687530ea41cb83e71fb219d42024ecb8b9e40aa75ec34d0472136c1704eb59e660b826ddc3271b7534f66f887e28577018c69e40b38576408a002c005016536ae10e82ce8d7f0cb435f448f891e36aa204c31f081138de0968e3682a7005c00f81531e75056e196815a9cff07b44d54e1f9df617da70bc46512bd373e01b81369b6301141cf4065891a04f40324d8982de059c2404c278fca04fc3ea486b88461094456415f90d6057a2cdc4f70b36158a5f2c049077601b474384c48acb15242d0856497771434292869f0c860a442364b7d85e62d824c3c23b130d2dce0f8850f077613c4236855b1db12dbe01f8a0d847606fa4f7c0311b111aee11d86ba839b012c28781f10399261e27e8e1a92c308ec01c81be91df08ec5f248ed841a373a291c11505a10ad615a8a0a89cf3fcc5d841c38a1e148a037c047047601bc476824309cd01be03780470476070c5f28993048e261a0e1c06f008e08ec28181c31fa626520e1c039038523b60238b4b0476091c47647bd89b64032037c047047601bc3de8247048623b65ae8fd316c51ef6037804704762d2c273c24f16ea3f4c5bd406f847601bc15a8b231c6e01be47684bd008e08ec273806f0a061ef44778fd30f9e1792037c247097a0094031823b177e258428387bd0f9e35dc7b68bc710f2077c10384ed16d6143c02585271d0e01ba4b0c24715e612f45df89ef17a1139e11d84e691db) (ReplayFast.packedGroup 6 0x13346d04bcf96f22e3c11f8a14965715745e74af996562be411e8bec9e4315745794f1d8aba2ec2787c24916a539665d88e5916a53b6611d82d09da307a45f04c0f8492303a451c4cd11453b3e51582eb14d53b0e41282ab105d3a9e3c482ab0f2938f611d823d047e2d4c71e8a0a9ca339441c04e5b9cbe0d3a3bfc5110efd107620b841c8da30934368439989da0e6227ac10f09e9385e2518e169bdf07c482149f9805227e2305cea70c1502161a58084815f00940574d6186e20d3a110c22120252eee0f88bba978b17fc6f749d980c62762202ce5b1ac203c4202472b88020a5c3954913978a244a75dc411090137961a289669227050c6f2891299c70e441c98ce28d6f023435b483786be20da75bc32709e70d842794e8b8a6e3a2a756c3631f85353e8238d4e9ad30b047db488982ea235c0e488888847155c6b443a9890e108c1d44ea586c60a7c2614e8b811611447054e818a6e022c7404e87868a0d1c18a433581120cd2742cd97063121de18f832b10ed39661278a0a898b131474380708a5f14dc2974e5388f2178a722c6af0339073e33181ce9c87175c5da4221835e06b411043038cc2198c32e8529060538ee15584c292470d7c26148df91be248a71ccaef1756119c5da4e1d86e60d4a70acc8f0855381618f88029b9b373425c4dd789aa375a6f3c2c1057a1e6a194c12d0651123e1558fbe82af123c22081569baf136c2bd4dc786be235a28dc5190a3612042ef83189b6738143f24d7985560d7c1c04597855610dc2cb4d69886e165248bc2ab0aae245a6b3c49901163eca6a4c14502f134d67618f109a4f10dc25d4d1f8b0a32a2431c44310c5345e07b8b7e89fb13f428385e899f73aec730897699c7107c0024cd5865a0e12669cde11a8d32ae1668cb09563022c5584ca39a2e306c1278a80993f076418c4c9188623b02647c9d7184607f468d4c89835a06cc5924875848e272a3eec875065a0c7c3ee487590ea0c8c3ef4c0b9632328c1768c969447288c63f8ed90486304234ecc0b143e092c34e4c0b85c60b9c60448419082334c60582f119c5320617a8c9a943f287c5f9824d180d31de5ea82f515ed21064208c1505d633ea639ca9905da29aa637c23f048e32641768cc8985b1c546164c658096143c7454a3b947632c25f2c02b17c9291e11f8c8693ef0eec4fb4a3b948e322a4bbcc8b1ace32c220bc3910726105c00248a988ee178a435c86b115e10c4454496b92d607ac0f4897692d725ac1018a3a986f25bc51a81f114bd291e11f8a868e331c645238c37047e2a0a61bcc89148f09341208a4696572cac57d4be79fe22e425dccbe71771300664b8c010496333a5d1c55d17452ee65dc8bf4971710cc1cb83fc943b15745ba8a1d17152dd62ae8b74943b08f45ae442f943a10bc5ae8249142528765a68fed14091b9e3738a1c962708fc58b8b1f05ce2c62587c24d18c52c365868b0f19020bb46394b0d961a2c4c1728c76961b0bcc1738b0c985b2c44615cb0b049a27ca609cc6f14a6093464947158e2a08fc1238b1c8e2b27d412089fa8df71c5437d4be3847a092452a4a8d98262ffa50eca8d143a093c5f14a1d943a09145204be79e5a2f9c1208c1096572be41208b0292732cac49c8b06982731c41218a6692670b9c4994bf194622ffc11f8bf0981f09346084bf98a0e386a5f6c24516392ee67958c6495f32c44585824b15f12e3611f824113fe39b45a24b398886390c6a34b3588861662598cb9f172a0b8c17382e5176a2d4c7ef8aee96032e7c5a982ef15dd1e7621c84370f392b76040817095672acc0fc81ff17f12ace64f81f5181d2ac624c8e2095231a3481b4a8d8dce2fec636824314c1210617182e7186d2016420880494473b64123824f17cd286e68f81a29407280c50d8c9b05c62ff250dc2f105ce2fca501cca317ea0bac64b49fd892e17fc70a437b86560dea4bdc373069903ce079898f155a03c45c340f381e603d407e897a81e726240798aa893f313bc0fe8a2493ef07c4148863e933324341cb89108c7f009431f497588c6178a4b3c55d14262dd41218b5c8c5b32445478243185909be281826f0c5924e660a82e5181507460e883188bdb15cc2f649179e8617c2489cdeb02e5229e24482f6850f17a414383688fb71df44508ff48fa31f440fb81f5122d1f464898203127101360f5804c8c1f07ac307804c8f9b128c0c6404d8a1e01323b2c03b1e111d3e27781e70a1e149239ec2891fc51ce60b58dce8e6b15242bd47318b7a105a397c04901e201b2396c5b308b91cae2888ee10ae33fac2b8471d8476090431689f28e3332ac52d824718cd1c567ea8f25047e31fa37dcfd519411b9e3738249049a08fc5f646e78da228ac11e8a508da309041258a1a8d3b0bc434e464b89fe118a2c8c017003a037222fc4871bcd10fe21d84370f89106620c8a8d1a4e0fcc6964419883234d41f88a9a88330fbc1fa8a9086f3029406e436995663b4458082f116690d563e890408467151c148809d1de2192c119433b991e2972135ca0319a9064e13582d080cb01940b0c00500d315d478940659ba201a43968065099e137439c8735000a0e4c1c881930df6035c3ed841f08321cbc2b6842106aa122c76085610d1e1a44349867b1b9621a435685910b2a076c1b9833b03461b9c5dc83bb0272)) (q (ReplayFast.packedGroup 6 0x226c1b08865028a1edc215888f039220ac45780cd053222d42ff8e1f158d20ae03587230f4605143db82af0936052409a8d67076222b41cf8481072e01a416789448fd71c8c3d187250e4e061c05a80b909363afc39287270e461e8c0c3833d00d61e8405c814901160444456839f072e0abc65247239b7e01ac391882d0fd6223c1508713070212843318dcb0bde173c0a447eb8e4620b40358363111d1c8e3918dd50fd91c8e6df815500d61c844168ddb1c0a1ae445a881d058215b4333c38517fe199a390c7ed0cbb04ec81f814886d701a44574367885622d46d08e5d0a4210cc2cc414982923744458430186e630da0a4c14900d60c044158ddb1132375440e83731bb21fac0d08e8d08f2123470983530972364c34c90090cd622cc6dd888c82930c04415836706ae0dac0a4834f07ce3af2180c30108e336fc0354301915622641b0813f0e461c8418f8e5706fe219c7c9848308e2198433184a10cba372c18085ef05ae172c5e287469157401c459888d06c60aac81384c301fe123424587eb1e4622aa19ec33d1cf9331e6ab88a51e2a374a62dc1b11cbd07964ed81e518b5330608b8688997f32fc2c58585198d32fe6608cbe93b327644c74f459efa2bb2430c86116f53bfe1758b5086532c041948c589de316cc7784c71848e31c2768cb6317a6093c50b4e37825a05726a4c005088e105a208c119024210440734435886a3c943e284330fa533de0de81bb03a5238e22f88e2886b10e421a4c4198823e940a5443f891a12e434785290372216221ac43f086a2432620c0bd1f392e2e5c58e371cd12ffe35686a8938703fc4c4c4371db517b62ab85ed1d550e461c8838f07b101ee03d8d488cab30c467b81f913b50a667a286550531113e1e6844e82f311dc23f81788a2b3bec28a498593123f8c4c2820316b526be4d789c318823b424bac1d71dfe07542648974935f270c4d381e1135d270e4e18c4117fd308661080fe97af2f5c2114fe3931207dc0fa89908f930d2c3e4415d891a04ec0ae8e909fbb2d3c1728b509faf155c24e4f7d85e22b92436c2bf10d90a1e2e5812d050e05da436c2ad10d93ad62ee84ae8a5714ac8154cc18afe33026a7cd4f1d693cee29e83409d7b3af41a74ee3853a40f2632c56d084530de40e8f7d1a6d2fc62c28f3a8003079c000453b859614ea368c24d0da110fe074843e82a313a4771406182a2018234ec29b0d391c760f88c648da31c743684be392d630da31fc1f10c7d2a365468be317e13f561598e109c770d8c71d4fd3963a32e42338cc89de712147794daf81c62ab2665c55d17a5325611f8c94963704c458d4cbb9b5e0d92533ca671976332a0c4c433031132ee1fa8cba9f9f079c4d74daf9b5e40b27e0cd9502e9386e0bf8d9480df01bc5094d178d5e067a453c5cf114d2e268268b9b05ea2d3a4c4c989171207f45a64a0989fa386a4c5c98b1a2e28227d6c81d06e638747bece1303412e161b0813f1f2526ce1b181958ab20adc7f786bd03291ad609d82ab06c6245c2508194880f19ec6e586b4814f0dcc40e8407014e06824b8c989170a0eec5c4487592e221d44d949938aba264a3ccc4390f3138667e08e18861f0c3c2404f4187f61f4a1ccc02b07313bde05d85669de339b40904e199a1a27441dd8d048077025c7b7849700760f625ccc0371c322e626efc0a11bbd09fe13f846c94b73df44dc8a5b01f2329a601c0371f59145e1278a8680bf145c77b805f18053a0e0cf8f408b4708ec11c40958b4602526f7cef1170123061c58e831bdd11761da845c812b144c4604055812a014602880548387012c0e14f9f80963e7a732c98d141603e45d641bf838206fc2658e649807017460145e59fbe179273fcc4b190a0a446884d1385e2344a21fc441087d07b616780bb05a5078e0f18e7f1889078e0f181e503da30320f1c99d03c6271a798c0071e613f0e149886e9f833f0468383bd139d3f061db83b913a53efe21a843911013ef60928167026d2b5620f8456956f2b544f4824f156d3c1627781fd1e0a27e2687cd0f1832093c53f4fb98b9e03fa7becfb91ef937063d78dc10ef1068e35781a29f7303f407b8a7e9de33bc45554fb791fe37044064ed39cee3b4a7d6ce7701213e7e012806c9f2b370407f4f7d92e603ec4c74f678126025c24d8d1c9ec3150c3954f5b81fa2eb25edc64917b53bc6078898c88b30ffc1da84589dbf0a2476f45118a1a144462640dd81d203722b8c5110ae23bc27a6c5511c8d3cee1de8bba9c8f095c723459b8476166a069c3d701a52e660b58b98839700a431089f881a7168c069400189de143c3a7869f0d42190c31c81cb000228922cfc59f1a813c9621c8f249e6313240ec4f2d84fe143c292868b0c991cf639e8feb0efd3cae05d82389dc715fc7714e0f9c1e3e7c397479183ce1d3c74187909e53000c0364f2784763d82069c5130436034a792c4371e991296252818c9deb05ac0c34e938476159a25fc501097d383e04d8ef485ff0bfc7044e05865a38126f3c13b1f291afe24486be8a770234707853b1d2535a6193813d0c51230620983e2908b21146b48901057e21f2422c7d31bce1efa161c643058502fe11d80be8f1b412468d40c7818e230406180cd0f75031e3c68845018e20c2791c08b0ced070e27481c29b4315742ab88b497db) (q (ReplayFast.packedGroup 6 0x3c6b382390ee21d843b582ab03a2062211cc067000a003c1c78d6709c2007c78f82e102c208e43b1876d08620e5c3538b9705da1d7211cc0650556074421b8b8683a3019415584e109ba065c00f8f1f05c200740e8827906b208e41a94279832e058426785f506b23c4457e41d1832e019c0b0800f09ba133c67181090ac217f41ac8345060601aa0cbc19702c226b20cbc06703a202ec13c84e1099e0aec5d8836d17520d242e8819686db36fc0b085570eb50aee03381d10176061c13e800f003e133c7c1833f026d074678e806a827b06e43a9406782c204f403381d11b7e1bb437b86cd0582374437a844309761a4c3568f63103904f603381d10dee1b343728557099e13742b080650b22030c55740679ba236fc09e80670ee210e438080670ee236fc3ad84bb0d320cb46fd4067935a155c03381d1202e04c4579406780ce1daa0adc32d2061019e09e848d096e1a4c35686990c4e110c0338dbf071e155c3a982c1166a165428f856d19c6030408182bb06d904f603386e101fe12346df86d71a961a4443486bf027a1b3c79a86d280cf125c03386d90dc61b8425a8c210d1d019e24b8dbf00ce1d5c3a9815b0e95019e24b80670ec61db43b8815b89f612c2033c49705820db4033852d0ec1019e24b82c106da019c0ad436d8ebe1dac0338b3901820e22181cd710dcd07466df8db9099e13842e88f1f003e0b8400781d10e861cfc2e78dc3176a2e6c82683591ae107466dc84cf09c2174438181d10d9e1c1c37f870b0b9e0c7c8188bd50bfe1c3a0e8cdb903a21b5c3ab8753090a0c0a0e8c31f187a04e40e880651be203fa0e8c31f187a04e42e781d086d70c7c6f1430390520192150c71904f201aa13dcbf317fa0bb457d4197972a2e7c1738bb482930d6459240d58aba2ec45b88e3d1701020613d8eb300d7065c18180810292352c34785290b9e11a41ca8dcb0be6370c09680d500d60a846ca845f1f9a3a0444a42a180d6126c04081491b8604b46a586990cd60a8406a836d0f3e1f6c0358081070a130c18e868106d50db6035808102923c6c6e142a18542020206ac08101aa0a86242814883a30d8480e40d58102407c18f806b09721a64335837f06ba0d7c6d3882480d703540e8819706ae01ac04087d51bb61f8c3f2831f06be0efa0e8c1d106da37cc0cb835700d6020415087e5203e120c24585e70bc63cec3f4436d8542065c1ab808100d617fc3f787e306530d8c75682d18942245a0e8c5cb03a20a842ff87ef0102065c1ab806b0fc63d1c1b18e511d590a860cb83570cba01aa0e8cdf30b9617e41ae8149010212146e684a10c6a36ca0cbc14901aa02042428d4b0d1e372c0cb85cf06021f546df806b203e25943f290070fdd065e0408d4b0d1e14a416881d1010212140cb8dd50f0e02046ca8dbf0f3e407c03541d18102352c34785290542074426884e305a2174464442d191260202150c4cf09ba003c1c780050c621ca42b18d67177e0e5c38f41d18b9e02046e2812d030e39f47218bb6832f065c6ea82d101aa074415087e285a302040a48d4b0d261ab406a819706e61ae42fe8c650fdd07460cb836d186d065e23881d101aa065c3ea87e5184e0c7c69e419788e207440408197104e0c7c1689031105d0b461bb80e9114217fc3be8caa832f02040e884710292352c3478dcb090a065c2e7901f0be6225c0348fcc83a307440358603176d07460a480811a961a643358329078203543ea8339028e126c040837701d222844178ec305a2409c221894306ba329c0e886131f6a0f8c1a7432981020fac18e83291b86173c0968bb517f2061a1f5c0811a961a64335837f20620d8c80388908783409421543bf9bc605221d3c5ff176d0dae445882686cf1144801413d827a392a06ac081091a12e406a868e867b14dc705430386ae01aa17bc48509721a4443486be853312142f640819ba20a6441680810e4211c214ccddb053202043f681490262122444d83230b9e0bda14cc2d71f59035629481b90291020639187a30e4a1c9c0408dbd0d2a076c0a188ad0182035c0a488af0752018c24d817281030a640a4808111360d5c03585cf063e20b41b0888f01aa10ac4508da11f3237e206ac7230f46052414c85cf0102226c1ab806b063e20b41b080d503920a941bd8df90cc60c0c6d08529025a117c3448e8b1159035639187a3011622b40a484870112018c14c839706ae01ac2e7845f0d0e19e43568fd906d60d9a040c2990e461e8c3928727028e19dc6ca833900c6022c0408075025a04cc0bf8149115a374c24383971cd21a1c33c8fd9115e035474383ea85330a643f58149026604d409687230f461c94393849b067a051c33b8f3700c6022c6da842b115a128c2438481074e0e5c73486870cf20f041df851f0a4210844358df7116a035420e85a9023d0cf63f58149026a1c8c3d1889b067a05ac0458089115a10ac1cf8321072e339a19ec82d11361fac0a481330b9e36fc035836110560cf41a68d931a0120ae0a485cf063e33c4692833f1fce176470a433d86ba173c6df85ff00d63e646d0831f1bf10a6614c882c855f3ad44d742998e461e8c3f581330e4a1c9c05a8deb0cee226c43281450f6e10ac19e806b1cfa0a6477c81072066223c15781c912810a663f587270e461e8c392833d00d604cc05a8deb0cee) (ReplayFast.packedGroup 6 0x3a5a27dc0051c69139600286ae89c7001473e44e1800a2f12042c00501091376002860a89b3001443241d3800a074a110c0050441133e00286dc896f0014716414b800a052a258c0050a39033e00280ce890f001434a4483800a1852239c0051ba511c600284e48043001401044618cf614a45c5442b8caa10ac0fd81fd139910ae6b98c148333066460444299a263062197c7dd06420cac19787fc883b0ed429f4417882e10741778b7c883b2e9417a8b5082fb10740be8fdc883b2bac57682e315c9105e7a28af487830f0449a895305d625321e0c3c1126624f21e0c2e305e2253a0abcbcf161a055c1e043fb9d1a376c1708e1c87d721845c843c5800a345a0abc2f305da055a1e0cb1307650e1e1c38340877f308c28b8d2087270bb45d2433b8676304c00a846718550cee120824706750e3e1c7839105ca1b445854391961e290a1c7c7150482091c1728a5687130eec31f43858df60db4172830285ab0b541c28ccf05da33e21c2c2d505e60b9466f436d993229ac11f8c7486370b9453543038e2a2c4216acb43164e0b9c597424985e633420ccc199049e3324124819880bf083402f42af97de30cc1238a2e84f305fc21741d18492093c66482eb193106ce0cc8ecf05d6092c52b41999532092c53241978426280c0bf869d1802303c53c82eb1441055e7588c9680e701cc0ab842900e63d020abc90f08720fea0a4c7bd1b49006e61c824d146500566348a4a801b36fc0e880150dfa006c00686eb029204c43a84149891a12e43488869033219d439d4015800a07446df800d0dd6006c27184df035a06bc00a812d1d2238040ae868f0d220c74191832f00c6372c70388690e761c5c1898221044e0d7428f85390a7a18d43ac8749200a055c03582c50da9024e0bf835900d609ac2d08966802b005409d86290ea1005624681ad03660c7419182130e76172c189835d0c6a3732006c015001a138c0d684d1036617442ff8840802b36fc0e8801b001a138c0d684d10366024c2e88212801b00341818014801b04b400a81d11b7e126c00d800d09a21d441d284850b9e1d7476587490a5214bc34786850e9900560e88dbf003600540968dc30ea1024e0968759086e330c3a840159b7e074400a85dd0bb20e2413c40159b7e006c0e8849b067e0abc00a80930eb21c5c0d681af02922ac43a6842d13b233041ef8557072a101c7e841499b7e0cfc15782d509c606b426881b30ba20522049c75905361c5c3a485571c21005600d8dbf03a21d64157833f0e2e003426c84d1002a0c6c0cb87490a7e024c21e8521022e1d442e78d30832f05a43ac833f0e2e126c0d681af0366022c36a8443032e17745b28b69209a0f2c48f8480863705a400d84b31b7e07443ac82af067e126c26f84d10bae176418d808b18aa116c2b08e2286371c5c00680150e92024c21e8521022e34ca157c1d11b7e006c27184d1063617440d781ad067e1c5c157816b0eb20db41c283898b9e1d421c2c33f0e2e06b40d781b304f21774257808b0daa0afc64d8bfd05d22c7a1b6c759067e1c5c0d681af09b213443a4853f091610f429084b5095e1a440318e07078a0e5c3a8431b9b7e07440d781ad067e1c5c2ff8be6860736fc0e884e309a21d442e885cf0bfe09e60d681b3168d07460e884e309a2174413c42bb96f62d8c1218a1684f317fc0cb4275847a2c1a0e8c01b03a209d40d881b31e0e0d4c1ac835d00d606560ca82b708e6130a13ac1d1036206cc39b83631e0e0d4c1ac837100d605d418f8f9a83a306c40d981d11c3a1c320e8c01b036206cc0e88e1d0df1074615581b1036638741a9835d098612143824197835a06cc0c4cb63173a0bac5ea401b9ba206cc0d8819700363874384401b831206c40d98f0706a60dc41ac835d0e661d04035813f053e37c41be86df0cc2198c3298dcb003617fc0ca876e803701ac26f81ad09a206cc00d876f0ac618cc2ac8ce105d630d200dc5f70ada1ccc0c8801b002a01a43b380e7019a2b2c77182cb0e3506660d781b306ea053c18d41979b7e37443aa4189863e06243a0416182c208e40d881ad04d506261968f390de505860d881ad1efe39ec035413d84ea2cb4035410b9e7a01aa033c0bb00d5007e2648ea2803b198433480e50a621d140cc4017800a06c4727400f9d9201aa002c017001e00140b0876d0ebe122c00f4017801e11843b5400f88c205841c784dd099e001400787610ee20e5c2b08557177d003e242800502c2007c3028762800b005c0338005001e0e4c00e401f803e15b400b829b00cb2f5c755401f802e019c20b810f19c5007624b8da902163eca00bcdbf00ce1184002838f001e138400f801d002e01943ab813d0dda3c7c1708d670ea61d2c78b889f0eba04b417a82ed0f4235f4602413d88c205846df80650eb61d5c2468eab0d1e14a409e4065832e0584032818903a21bdc0b084610ee2123425c86990cd6335414f823986b201aa0e8c18900ca07441558239096a1a643358cd5047212d434c866b091638ec6bc86e51bb61ba211cc43709760aac34c86930cd61ab411c8cd50ddd08e60338005092e111c6a483910ada147c2cb41d180ca0aac230818900ce001437a832d202e1dac0e881310ec22c8458c8497088e17741c841d18dea0e3c80b876b072e2c6a0c4c06500ce11840b08005071e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c45085ff00d21b741ae8343068a138433a809312720c741bf8de3003a22e406688e6832b08e436f8559032a0dac1b188b889131b740ba413b8dbe04ec11c8665065a12541ae84891d221a6436e866b1f4e05d2244c13b0cca12541b1832d091208e47488df30d3217fc3358fa711a91996244823902761b7c4008df30bfe03240ca83630fed122611c813b0dbe121417b8ea50fe204ec11c8d4b0d1e372c17b83710dba4064064413b8dbe3744332880311d6381445d813b0262122411c829f1bfd19966e89007017608e4371813b065a3e9c33288690d7e26cc46946e39ba2401c05d8239056e205c3fc901906c63d0a370cd750a020d6236fc239063e04fc7d7461f80d2187a36ec5ff0bf10cc67488de106611b6676c86e689870dcc261437d856e0d7c2b7837d1e923ec235bc4e90a1e07c4292465b996630fc1468c6c8c131aec35b8a0c8a47304c664824714c90fde631836d048e295a19dc33b1fa50a9627683bb0e39032615280c90fb20dcc11c83f71bba068406b8f3287ef1fec30484ab017620642428dbf101a03243ec878307ee3f1429184bb06be1a3c0ba85290c56173c1b580c108d20fd47cb46098192029c3ec44c3834215ac06b8f3307f5032606482a59032374405d855d06d503266e880bb1b7e2064242880d01921e0c00787fb025a0d8c6e2889f0986378c2e58813054a0c746cc87e086d7352c2e78fa88193196c05d86090ff620346b1865b01760dac06481748cb736fc40687fb01870d8c061801d0cb5148e7e284c280d73e34035423b8476148a180c23b06011b5e11d8d408dab08ec451414984760522002c00500d516462c8806a8da73d7403545378a6e01aa368c23b1c651b3e11d8a08837f08ec0df46cd8476377a357c23b17d914ee11d853a8b3f08ec2cf451d8a3a01aa0b1c23b02c51a9e11d87468d3b08ec808469584762fe2348c23b0e210ac611d82b08d0f08ec7f34685847635ba105c23b04151a0e11d8da48acb08ec2b2468184761f9a33cc23b0f9d19d611d8d76810b0214035465d8476307226ec4dd00d502a611d80a88cab08ec73944538476114a329c23b1f3105ee11d817a8c6308ec59145d59e9601aa2bcc23b0af1165e11d8f008ad708ec7094569847615aa2b3c23b1d5d157e11d8e748a3708ec6c1447b847634fa204c23b1ad5071e11d81c687c708ec6a1426784ce01aa0ddc1bb00d50ea611d8d7084c7098c035425d84ba01aa132c26500d509a6134806a84db09b4035426184c201aa05ec0bd00d5095612a806a84b30964035425784ae01aa11bc23700d502de05b806a838308ec0e042cd84760b32167c23b059d0b26164806a858f0b1c0354359847615a213ec27d00d509de13b806a837b06f403542c58abe01aa139c27300d508d6162806a832308d403540bb9b7e0f8c0ba89010812376442d813f0176126c28d881a817724041f18175063e10240c8806b06b2376442d88d70baa02ec1d4890f019a2b3c2eb863115ad0ea605d890107c605d418f8409032201ac1ac856708f60ec474d83a90b2d02ee2ea890107c605d418f8409032201ac1ac85671bb2216c09f88d71be21f4c05d85f7150e2b64066890f1a6a103c69083f31a29175648083e302ea0c7c204819100d60d642b3847b00b63a6c2ea8bb7075324041f18175063e0ea4204819100d60d646ec885b027e235c6f887d30bae339462285f5111233b416282891939175648083e302ea0c7c204819100d60d642b3847b00b63a6c2cbc91112020f8c0ba831f0812064403583591bb2216c09f88d71be21f4c2e78dc918a2206c3db88888acf1204488895d12a2173c2eb895a881306440358359176e064403583590272235c48083e302ea0c7c3b7840906e6216c6f887d30ace206c0a0814512223b242e7816708e633bc11a8d9306a1159e48081390a3740fc4884409832201ac1ac83e302ea0ea4480831f19ca175c3188d0087c724040c8806b06e20d641a688d71bb6216c1b183e3028e0c2440d832d19c90f8e0c8806b06b20dc448088d71be6376c42d836312aa0d3416f834f1f6a146c2cb83e312aa24442e78d010a0a175467e8e0d13310ea66e389008323235c480819110b6159c329890f019a0d8c11d8f99081205d41d4881b065a379a1d4c6771222018c04583a91219102620489008323376c0c84567847636842b389011f323e82329c23b0ede24442e78f510d8a19b422f81b9121a206c24c808b1ace388422380b9024236ac2b146318b9e24421b5c35f197506460ba8631103624040c8836a8c6324040aa89111ad2206a314cdbf11fe173c6dc8901090a185431487c10eba23dc318812d026a3b2c6b38529160a23ea318cdbf11fe173c30a8db9120218a43e0875d11ee022c24d87a1114a05cc764887f0bae177403585671c7e15740db84bd186518a63148fc1118e0d940728a908c5304b46e188fe866b0cd40ba46159baa180e1b5860310910dae6ea8db910b60dac6ca812d1b8621621b5cdd502ea20e41af8db910b60dac42c460b850a2dca302c55d16b917b63218bda8bcf060425441d197622d4c1258b80836707440d945d982960c62002c00519ed165e0028c5a8b2300146204563800a331a29fc0051225036e00280da8a6f00143e4452f800a1a0a296c0051c89068e00281a28a3b001472d4517800a) (ReplayFast.packedGroup 6 0x3bec552456f8ae6349a14ec2391f72375414e87c10c661b14298855b8f82270c3df429d89361ebc2ff806911421ea44ba80c701c615bc16681c9053a2b02218c185014d0b667df82d908621e6a16dc03f0da10b663cc8880853f16f42da8d0e84c7126c343896102e508b660c85bd1845073651c8a851ec22a0a0e3cc3117c207c44d3406f8aba01ba0e0cbdf185e07c44d141a797d6091c51340af94460a7c37d80af034e21d43d98a6f048e31e20d3c0af038e1bec51181a707ea28dc10381c11e6228320d3c0af038e00ac1c684e9034e143c0258b73025e07341318a450a8a0a341168a6f14e20d0c16c8a6884c702bc1fa81c6845f36fc32e41c78df6288c0e3824718f6098c63c41c78df6288c5398a4504c6182a097c6470d160eec2ad86b6815f1bec5118c7f14ee06a404e8ceb0f66098c43a8cf3077600941c684ed0c3e33e476b855f03be081c5978c470096071c32080af0ce204bc1cc41c78096143c0d481cd08da0bec11781c7199e0b6616c82db0f49187e675826319e613b42e5861f0d0e07045068b2f05aa132400389ef001619bc17d8643039a0764623461f8776077c1038c470a67143c29384eb87761a8c30d80b11f3d11ae27684eb09d234aa234c4690eea36fc3bc85330d721e047e280ff090a248c6ed877688d337446df87790ee61dd41b1878108d203247e28f3f1a4d11a63b985ff00d2187c7e4404f809e0082143c339028e126c2428d4b0d1e14a4234828708d51b8e18f8f028dab15b440e46a588ca3dca341c215059d19d62b3826684c71aec1314645816e0082055c0ab00410d561b4812706a918c650a8a0105d6281a2b1c6e30ac5184678583dc84030814100460d9d1a036c0d0460b99d6091c53743e7833e0f9c27245d98f3a02ec21d879a8b8f014404845c5808600fc0c345bb87ae3d9a29fc55d178d14767368631030d002e50681c10016363a262c4c512ed097e0b1800904bd13c62dd85af04f913163b48e6d1475121e0fe893e82bf12340af8e9088a702842d143fb8ada01920cac6e503290c4e18985d887870dcc1fd42ff9afe09ca152c02b054907be0f782fe8293052411c42778dce09da1c7c45304710e16341823884e739ec139419d80ea062c0c6813309b104162438143033e14fc0ce8173020a0d0c0c3416b82d62e620f5c1eb1e590d2e1a5851c84fb0f0c13e40fb926e2564125894281df013c00b40ed81da03bc4f180fb155103be07a80ee82b32e047878a0a8247157c32a8039071e406c0ac8385024605244c143858daa2c72091c55f071e392480d84db02460c7432a80090d2a0e1422984f0870b056480d84db1c920e3c091831d0cea077c35d86950abe15f429c86d506360e1459b8b3f01ee146c5f28aa082b3406c26d8e49071e048c32a80090d2a0b940ac84530b460db20acc55f0cea1aec1c78e492036048c17285c50b8e05640ef86950afa14e436a831b19b6336407b84c48b8f1b5464c45c5871e195401c8e4902922712283c17506460322278c5a307090c6e18d89fa871f0e3c32a80090c150e3e2aa81230d2a157c2838e49071d048e32a80090a0e22f42d1901b0b8e1a942eb812287ef11b4323868b0c8a186c287804b09da0eec2928f8100d906ae61f8cc501620e22091c1490d2a1bac27883f718e2052435d869509e231a41c681ab0cea1a9410c820903be195401c80230abe0c0c63689c1187e3314091809d0776012c28784ed0b8a184405782db08da08bc30646eb8dd6093464a46eb94aa090454d46e9942e2f4c1268b908d4b1954004869502921bec305c507117a168a00ac241003600545248a4f0c1625b22e2c67503be195401c86bb0d2a13c44e08cb9187e33140258e09077602ba278c655007225bc2af89f50046002433a86bb14ba0e3453084f12036136c2e285c714ae06ac172812314b208641048a5f146a1a94025850f0b4629042a2822d0f491b9610b89608d4b1a9435d896f16e62972371c6e50dc62d84372c2f105c62e6a371c2e7169d1b7e6c98e671c810a3e147829716ed13161dd84c48d7f0cfc6cf46bd98520eec4d2466581fe0e5c3dc466183e626fa2b7c56f0f0909ee13d8661162e0bac58f466185d23202329c5d70aed18863108a248aef2e2478c8af48adf00743cb44e1956613840fe8bf48ac72e9477f8b9289f704d42398d1d09f513f6185834089c3080c559449f98ee2d8a076cb87141e03b4556440b88161efc21d80ba881710e421b87c087033744411801d10f90dde490891f05d2249a18ccdd10f2600743df42698aba09a214fcc7d19ea091c53a413b85e63c8200ec01d02760c6414d829e863308e409d801d028e0ddc19c80931d0e0c641c0840a862f403c18b440b9b2a19dc0bf87b312cd0e062da85b11bed0c6600e813b053f08e40a383391d0e0ce424d8d950cee05fc1358195807213f41d44093828e0ce4743849b04720dc418c80930f6e3b640234093859e24946cb401d8dbe374400e82390276024c03488bb1f2202ec2ac81950f6a3f2c35e8712832b374432980bb001a23ac2e790190aee1b1418e866d0ac6238a049cdd1003a3e4436f8dd1003a23a411c88bb053e065478980bb0ade024a0cac6df1ba2007447488bb04720a7c2b68093819a0e0474c8661093e039433e840b1ff9007611c813b09361b7c006819502ea)) (q (ReplayFast.packedGroup 6 0x17f40438ea1003e375c087810d0ba217a41a08225098606ea01dc03b1bb2066c0a782390bfa15ac76c8093082601ca049cd4f1c3901ce1e186af014e10c40c181e902a900ee6ec819b029a053c23f84791ba200c408d80930bfa01cc210800d02363744306843500763a72049c42101ae021e00680cf0bfa3a846eb801f0ba217a41a08e9f098608d201dc087007500c6018801d0236024c6ea85ff0c2a02cc0d38d4a8167173c082801d1ba206ac36286c30d8e19b4356866b0166117c42740b3803a3744097883f067202cc0b78792825f00746e8812f0f261e8404583810d120af41928e0b06ba10842fe85570ce504be00e8dd1058204ba059cd590165041600e8dd1025a05fc2e78dc303561b1436086c70cda1964734884f020a19ac18c82c1003a041424d8dd1025e20fc0a38015067219dc201838f032904be41b902c820b05bc18e833f05f20e040db8238816702cc1c040939baa00742ff86151ba2046c0498857032e04142e585d702de21340978ec082df022c45282431bd9041608d801d1ba2215c0cb849b020a005435f883d10420af412484b5109a08a40b742498d321a4c33586ad205a0d7478682388453007411c837d1069065e21e842d109a05be5588852820b0cac18f88211e6e20f2049c01d0bfe18546e880ff10ae0b04818831f012620f2018c031023608e408285ff0c5215640cb82290c52156408d8e9302de3bcc4798eab0d1e372c31985cb0d7e3f5443d416f8116090c3db826310f606dc0b7424382ce38fc6ae8d9e8453126c3d0887b1d2606dc1598e1111e6022c0b98e3f08120b3c5fd4197a0321b142988988820b08a411c800d093600c4082811b1ba217fc05d8559032e1afc1c082b3059e3a4c66441978452374405d86330d8a19b42ac803111fa046c2eb8403032e0e3c32a8243025a39a423788f5072a022c79742439b2a1b7c7634031806217fc08d8dd50486175c24d8403071e092470d81470cee065611c8e87032a1b62124c11b006237542ff824308060e3c6e885d701761efc11c82b90ab21b7c76c8ca1024632641718bfa8487374405d82290d7e0e04422823905a615640db8cc90ace2ff2114cdd10b9e23f20d3c68f1b9606aa018c03105f6031c2ff8629088612ec347867b1b96069a0d5d0190471069e22185570be212740588238825f1a3c6e58633047100c6018812f0aba08e2097c36b11b500c608d80150b9617fc31485570ade17ca00dc9c9136e266a00ac3391b3d002e17d86bb0dca0c140058031002a069c1238c69003631ac4d881f1025d069e51a8be314be29744b7812f809604bc7044015849a0052018c6bb0356069c4b582a714a22a4c5458979147a0a0401883f6843f30b410f8229034e31ca10fcc2d0486091c120821e8487304c17683908357298465c89c10cb606aa10fca5714ca0bb44fa4205843e2c3412382d483832e4c1c98aec82df268c617893b03be07041028c1102de1eb210ec21d0486337c1748b4284870bd41758b26843b30cc58182ed180d08664e589dd05e6260a09dc13b17a106ce2ae896713262f1c5098b6b0d7621e431f41998c562e820cbc13515b9055e2bb817f0c61046e11c85d302ae261c0bf811b0bba084a0abc11b032e086433c81230d3a087c0ab829d049a0b542d68bc8832f065c2d68e92832f174c10e81970236084c12481b303320cec13d421d86ae046c59482770b72174c12182e7043a288a0cbc1830236065c12485d3078205ea124c5b906ae087610e82ce832f177408d85d3032d046e1ab811a84870abc2ad8243049e324a08dc2390bba176c2e98347068617f42cd811b04921a7436781a88237174c2ee85ff068617f433c82cf0a6a14f408d8416854f323454482411491092613b817f04922ee214ec307181506a609186fb03520c0a124c24915f1087e14e83b282370d1c34e817f0b3609dc1ab81830a2635ec476821f062e1a5c1538dd7081a105408d8ed8862f00342fd831708e211f42a7438d803a0e341cc8339173d0e661cc835d06c212221ccc37f1bc6198c334862f1b9614c425084b90bde122c2e588d513fa232a1c6c01d176e2e7c2eb8339176a173c45c855717090db61a38a1c8677287c17689f1049a2c0a183c30705e60b9464d4307963e0b9c58b43038a460bcc38a8b0a853b0a7453682e514f10a7617982ed14d108a66648b1d05da32620f4c6bb024606a429181e918d208a41818b7518de0bcc1a18ca10dca002c4e0865b043206aa114c6bb07ea31a20f4c12303521aec19d86a714c106a635d8123034e06a438a824118e62a2c54c834300620bcc54486fb05021b944bc800b147a07a41fb8a9304330864342400b860e082400541a98246069c35d8a51182627cc17682f314861bec1a186e503521a140058307002906a610c82090029069e11f8b7482ab18b41cc824f034d01c60ef853307760e346e8823f03520a7429385cd0d3e1a8c263861b0a8e0fc482280b100e205541148207067640541b6422984522b1462b84f518b914ce1dd85328ab7294c1228a988733289c5478245149904c60988468853b0eec27687c30731000e0018efc853306b40d8813c818f37440638dc101fd031e7dc87bf053a03fc06387c10ab61a3c33d8529205604b40c38437015a3f5c14c40c79baa1ebc03488a11e261ea406380e30f2e) (q (ReplayFast.packedGroup 6 0x9de0058ce884eb002c5cf426f801626e2135c00b159909a60058ad684c7002c569425f801627a212dc00b06a109460058c84849f002c5b8424d8016321a125c00b191509260058c66848f002c4da4243801625fa11ec00b155508ee0058c9c8473002c4e3422980162b2210fc00b150d08760058d148433002c68d42138016314a104c00b19e1081600589d683d7002c66b41e980162b620f0c00b196107460058d028383092c0be41b7828200820d9c00b175906ae0058e6281ab002c06a41a989de079c6c641878016061a0d3c00b19f5066e0058187031a128c6c4419780160e9a0cac00b1d7232a40f08c1a8327002c62583f3147106160058c1f1a22346446089d48307002c5b340e39e26002c13e813d053215d40718e9506e6001c1f3414b82960c520bfc00b060100b60168d5a82fb002c5d8416f8016019c2b28111020e045405c8ef70de20d642da86110a9a152c1d0841b19162b646918e191a2a0a4c20088c8816b002c03384cb016a391c1658b6f09ce002c0888107022a0b2c2658e470b4216c4280861119162b646918e19191e3f0a05ac16f099602d4795416f80161314033415780162eba01fc00b007e0ea4265845301a905560058bb481f7002c78e40bf8016239204fc00b176d00f600581d10016028c04f8369007a3dac0a4409f8016027c30382cd066e028c731800b09ce2ed45a98e4705ea136c34b8aee813f002c051809f01f616fc7a68fe08147002c72c409f8016108404f827d053e0efa04fc13b0b7a03ec2f180fb027616f445485ab0926125c05f809f01462b5205fc00b092e124c09d80fb0b7a394c45485ab017e115c01e8b2502aa391c1a48e8307d105560058fe081f7002c07d85dd176d052600584e68277002c0e840fb801614e4006813b0b2e0da41aa81490bb616e409e80fb001602840c084fb12bd052600585390276165c1b4803d00160d541b4903b026d04ee29c8685001609f42dc83be8263002c15a411b826203fa082c0371da5006e270801a810f10ec21c80ba8017046c0058239020a021c0bf82ba810f002c0438af6820b041404382390236002c35d813b162a2cec0a489ff1cda09a45a24149848e2d141f88b3d0b6e3a4a09dc239001609bc6654105847204ec0a4817f04de04120a4c13b010e08e408d800b162a2e34590413b810e08e408d800b027605fc58a82751641021e0438403070a0522043c1550472046c00583eb029204b411c800b093e002c043856682ab04b400581491cda127a0a4c2390016332a027c035013e013a09dc11b00162a3411c412f8136048e016862082370d1400585f8820b002c37440d7826e1ce40228afe81671a0c13340a9994e347c6564093982e34041788ce4810f085444e40719bea3d9a037cd2d0b1a34a2023c94908ea251c2bf894a80632a045238ca8804f282c5ac8b80803b2ec45c0824d1415002e1ab806f003a00c400582390246011c1a3855d004e39b409d8ba2804f201401380391e4d011e0e0804715ea0b945cd404785ce0bcc5754027808e2012005c01d0016085c03780270472097c023ce931de2011a013c01d0016085c104803103be01bc08d823902461aec790855d0a7e264c5b58bd1177e143c013403b9ee217a2018c01d00621a94137806f047205fc402818302f5007611c806f00e202cc329806f00e202cc0498921010e00ec1a1834706da2d541358b4b030a0a040a486e120720072049c0710ca6021c11e8071068e175c049408780e201bc5a68ae905de0bd45bf85d7171d01c6037817f04d609e42a6803100e1002e11c800b00de035c0548087037e159c34381a8810f021c13540a980de002c06b8123020a0d1c054842f02fa192c32b4105824609aa06bc17f16de02ce20b817d02920db2005c06f0062003408d85d7070e177c11c800b0166287413580ad030a055c18482dd11be35d42408d450952011c1f683b109b102ce1a38345015202cc32b857680172dbc0df85670d0e002a059c92f124e0d4c17581bf1241007641a801d118502be25187ac814f2d6c57882f51795024e5bc82f515cd01be11c85ff00dd021e1a380a904260f0432b40719ce2168a037c06f053600c46e885fd0ada3b641678e930126021c056817f047602e4088826900e206d434a82110c12094c7b682190c9e032435585930b2a0ef421b881080e3024c043817f04d23a4c30280711e41024e03785fd1d260b3c01883470ad2002400c81370aba024c108825b05a9021e16781df1d26046c4b3853f0aba284c35d88ef040e2efc4c98b6b09da14ca038c2ef05ea2e8c2eb8bd080df0d0c037817f00e2021c13480939d8e175c10e408796de1a54108826905a901c603785b51dee064a037c6cb0bea0d141a1829b0062046c6f286bb11de021c0378fb51db20b3c0748211040e02bc28385590126143c053807105ce34e464989dd153227dc69540718d7611ac63a8a6b138a33640388cde814f156435d81b50b96157c3198f4f06361b0c3288251014e33744e289f719b1029e17282fd16820a443f8409398860b941738b090abe317a037cde511de17d41a283430062046c03782cb1dae1a1c10284fd00de03a42ae8b75165606cc1488b6a810f046c29f400b943a30b4005821e80e715140f5403b8bfe12b46ec819b029a053c23c8031001a046c01d80d7019e) (ReplayFast.packedGroup 6 0x35401fc13b007e007206ac0d5094a39840ac42dd81160012168cdbf059a095215bc4c705530f7400241db872e00120e0ce29000906767ac827c82b712842d984c682730a8413980658a061582002c197000a003e74980fa800b065c03281391ba20b44007800510a2233c1b1849482733744007800505a2065c06488cf10a2242c24d80651a961a64335848506c600146e1837b0186407c0968883066a1f1a007c373001d031605b83c4801f369c002800f0dba0322007c0651ba20b4424680c5001e067c096813909720cb45c140c580ca374416880c5000a1b743e382a90db5031600286dd119d00160ad80c5033a3744168848d000a0fec2fe406b878a02f40c3400580ca06746e882d1000a0c9c0ad80c500d60d741b9838319a61e3a0cecdd102b606741b98da70ef6031416890370d2617f43568c64833b01ac3eb806b00ca056c3c7800510660d7c6dc902705a1056e002806b0afa0194065883305560d7c426831f0b9e368a002c06b000a15f441d80cb1ba20b4403280050f6201ac41d83731b4e056c3ff406b833a0194002806b065222da035c06b00ca0ca40ce406b833a019403587f5063e0e32035c065033a0d8403584ed05561eac0ce8065064e0d8470084ed056e0702035c06b033b3744168406b833a01ac032419d833a00143ff8db905a2019406188b6833b01940028dd105a2351c34680e51d6e22dc1b1855280d70c7c279400580ca00146e882d11bb63ed41b8883305560cc436d84010fae19dc7778f88800b374403282d11f6a0dc400682f105e60b7416f8551033a076c0e4848905ce0af4155886f066e001428b806a85cf1b6c03241db80ca031436d419d85a206747da856d018a15f47928bd7097503160628064833b0b44006837103b60ce40ce41db80ca0ca43fa419d828e126c0ce87b709463a120e4c57d0ab2139a0a1c1c90305031616082ab0f5501966df8dd105a223cc6a5868f0a5201940dc8dc3100e04b40ed8143093637a40b98187067e1f2a032cdbf1ba20b441d482e70f7210e425d868d01ca210c0328fbb1f462362032cdbf1ba20b4417387b90872210c0328457018a36ba1d4cdbf1ba20b441738ff909761a4c35688f70f72210c45f82ad10c6108c7e388d885cf065c6df88f71ba20b44693868f1b9636fc6e882d111e6370c80c81c081b3076c6d6818b01b211ca168cdbf119a23d40cb80bb05ce1f141d4884f06c60b4438943a99b7e065c17387c511ea233405d82ab06e620746d3856d10220cb433342e7919a0b9c42780cb86e620740658dd707d10b9e6df88f501760aac1b1855702fa3d94749900d1212173c17383a91bf208d41b8887689eb02f432244f19b7e3b62198c339066e1f5c198881e833b067433b406580ca37444824065a04212e46df890300ca212c478868f0d3214a433584f111c20dcc35c8da7120e23246dd880e89e341440dc880e80cb13c40cb890700ca0dc446488e11b7e23c415590210dc501966df88f1032e241c46482ab0bfa15b4810806489e336fc4788363119113b624683271e05139e749817c89c316b42d784e0871f0e3c1fa82b2807300d401c827c85cb065417281f7078513861c8820507720872110c4a9038901ae11a806b046e08820e0c06703810b3e6df82ce89b70e5c1c0432f9b7e0cba1a0cdbf06811366744815082c7058c07d40d7824a035a0e0c12d030d069e0d381c089a7132c26941c183c207041a240a995362b8c07589de8017002c05444c780163862049c00b0125009e0058026803b002c00e4031801600c214cc00b05310a7e005829e839b002c0e6428780160a1a116c00b0459131600587cc82b3002c0ac44c3801613c225ac00b1de912b60058ab68953002c2e2419d80160672252c00b0a3901ae005806a8943002c3c6410b8016042a230c00b08c110a60058428893b002c2524493801616420f1c00b03c5122e0058e7e8913002c369447d801614da23ac00b14b511c60058e6488df002c6f7446b80163d6a22fc00b0a21114e0058e388697002c1a544438016328a21ec00b18b110d60058b008863002c59842ff80160bfa150c00b054110be005897a81bf002c06f442d8016385a20dc00b1a6d105e005904e810b002c042441580163582206c00b166509f6005827c8803002c5d443f780163e121f6c00b17b909ce005827287d3002c6ee43e7801628e21e1c00b17b10f060058a80877f002c62643b38016306a1d4c00b1a010e9e0058a7a8743002c53e439980162b421c9c00b19f90e460058d0a871f002c4e743878016320a1c2c00b19490e060058baa86fb002c683436d801631221b4c00b1a090d660058d0886af002c6884355801627521a9c00b1a310d460058a84869f002c691434d80162eca1a3c00b189d0d160058c228687002c5f440818016020219dc00b16a50c96005899c8637002c606413d801604f218cc00b15dd0c5e0058942862b002c4ab4307801633fa181c00b153d0c06005892885f3002c4a8418d801606320c7c00b031d062e005818a85e7002c1a742f180160d32177c00b1a190bb600589d285d3002c65442e7801632ba172c00b18750b8e0058bf685ab002c65342b98016312a15ac00b14fd0ace0058972855f002c50542a78016306214ec00b13a10a4e0058ac28503002c4d5427b80162e0213cc00b1319)))) (q (q (ReplayFast.packedGroup 6 0xb2415b840901d215f405c85a90b6a020414f844300aa146c0c384cb1cdd01560be819309d2015425683bd039a009438e405585020d5414e8f61048500ee2dc809e802700ec0c38013006e016c2168105032e015409b8079024a0f342f4405b80b6027c07a8187002600dc0b080750266005c0108097033a1a1c0c840978026016c045803b030e01e46cf822109a637f413e40799fbe01c613e84ff0235016e07a8187002600dc034805b026605940b680ef031a128c03880ec80b7300c0c3403b802612d40c3803701ea0d04216810502d6376c2e380790076005c052812506b63b9a01dc4b5085a061c08f83cb07ae035c240401382c2061c027818d0946004c07a80a500760d0481984728077376c009805b009e061c04b80f5014a063401d84a30682131c73b830d06b60de42088481000a36c40748f8b0bc2177c4f08971179a26545b68bc10b0e0a9204bc04f01ea02940c3803b068210b417883091cee0de420884810bbe027a02dc013009e061c07a80a501ce39dc01dc04f030e04cc09a80f5002e016c0cd401381ea004c1a484308027013c0b0818701ea029401d827d002611cc04c403b81ea00ec0c38097000e15345e48f751eca37f480685e908f2158c64f8696812f03d402780a502c2061c0098021024e0bc201dc097009e05840c380f5014a033c23980bf065e12a47ef81c5202a00ea067c00700b2015c1898d53065d02fe02780f5014a025c0b0818708e60cbc6db837904fa013c090844b098616cc2608d6c812f013c0b08187131601a40908013017e025c06784a9013e16cc13e40bf81ea02fc110827d0a9a37f207ac2ff095209ca05fcdd1131601a40b0801302421084200804f030e04b40528473017e2f2400d84a5067a0dec2e7852b1c0502fe0c381610026013c052847304fa026680a82f0812f112c77482a104e616cc2d785e48027013c02b8d530026001c09b8186809f04642028068806b012c28781e71b2100ce05c813f04e201a413d833b006a11bc0bb827908d600a42d982b104c2093c019815709de356c31b863d0c861a6c345827f0306217c1a6858705063b9422c8d50806702e409f827b00d200d413c846b0b660ac405e817708de09c419d86c90702013c1da83d5079200cc18085d308a6003404c8481024a13d2027c5b31eea217201ac0b9027e09ec1808069006a025c027823d01ea16ec0d9404f8b5a00d40278f6e812f02fc05c8765000a025c0888db90e5902fe05c8765070209c419d815709de04fc13d812b076a02fc01981a50c7a1a2c772834d0a9216740ad850908a5056e2ce8301017206046a681b30922176205fc13f0d9a02fa05cc15b00ce02fc05c8e61027502e603380b9141902fe5b780be82ff0fbc1c3417784e226142ee817702fe09bc0fc82e282ff07fc0f9832482ef08e418d81f50475056e03381ed0b6a03ea0aac5dd1aa5051e0ca82e5077d013e27b87cb0932113c0068141009d04fe166826c82570cec0fb8156822306cc1c083b702ad03fe270815a81b70d541ac83bb06a5031e140836d07760efa047c08f059a1024508811502220f7400280c701b60ee45de40db811e0b3450881151785031e04782cd142204444c8408f84ca2842042c3750c56389c06d8465143501a604280ff1ba201a40cb817480d3021407f87b500d205fc3c587a7018e3a44042817f01fe1e2c31a808e81ff3e54063c46901fe031c0958197090a01a4042901f06d6155c0ba412b82fe3ee403480850f160c7c0cb87950f123a9c1af8da2823709f47bb8272818f05fc6dc8793010a1ed409f806906c20c7c7dc901c80ff01fc0024085810a11a4034832d013e09d42eb815501fd021604280691b720ce413a832b0f36395417d408581fe370c0968d95023501a60428dd10872102c21280690789021616b8dd10872065c1fd8557010a11a474881870d1e3fdc056867b1ffd02160cb83fb1ba20b5c063848d0872051c7dc849b067205dc25d868f0cf6372c6b2863302560dc404284e685af374409684391b8603fa0bfc17f018e0eaa0bfc06b085e04b41d58dd508d20c9c16b88a701fd01ae1b9800d02fe122403543ab832e376c6e883ab1baa11a21d5c175091a1ed424786da85f7001407f83f709b5074e1d58004818f0bec06341af884210cc0e041a3846e06440e94011835e001c0088059034513ce2e0856b054102ce6df80b289db36fc43640c79b7e031a273cdbf0cc9102e6df840a898f36fc27e42b19b7e0ac20f6cdbf03d912fe6df8fb6897336fc3ac44a59b7e21f2166cdbf05990b4e6df82d2891b36fc3d744399b7e1efa1fdcdbf0f810f8e6df88f8878b36fc3dd43a99b7e20221c6cdbf11f90e0e6df887e86f736fc43d435d9b7e202a19ecdbf0fbd0cd66df88c2866336fc46243299b7e231a18ccdbf0fe50b9e6df8846831736fc418417b9b7e23fa0b1cdbf11b9056635d82728293056418080a10d7603540c680450356049c0a4800d1a8a1a040108d8b08a201e419e41498d7602840c684bf02920c040bd4159814235740c541558b9e055206ac15506760bd418c40a181aa056406a82e70142100c34a8e47029102861738181082e0b9c06a8329029202840b1432984222dba173c0d5030e04c405183e30d0e157c33c82110b46367c738403d880600f216fc0d502b33a4c2da809e81ab) (q (ReplayFast.packedGroup 6 0x28605080c90c06027a050cdd1087e02ea04bc2f304b60dc434b408f838e07940fe8fce811714f40024089889a0012043c08900d1003e31480bb001e1854043808b00d1021e18f81750656030c43988d5050e370c0968d5903b5003e30a800f00d2126c05d8087206e1a64335837f06c205d419c82f904ee184c22d400f81761854045849b04ea0cfc19c817506c2378c443800f0baa235405781428117003424d831d06560c7c2718175030e19dc79b812d0116221c44f800480f30a8400b804e804f0f740028079011e009c4de408f876e0ef44dd407987ba001465e89bf077232da039c5d300e501d64ef83bb1a5900ee166803b059d013651489e5009a286202dc197019501260af8174807f126c25b8d810905006e00d8201156619844d0403b859200ec2da803f02620b2416581bf059200fc01d85b5014500fe01d82cb017100f60eb830b0622158a01dc03b19960b2201dc03b05923984050818c80770b2c33a82c9057602d40b740359b9e061a015caff0009009e65a83bb197900960d685d3096240542e4401d804e0074012802b0cfe0adc08a84f1003a00ac01280270cfe0adc08a8035059900ae00e802b0076169407d84f70dad00ee00e80250056009c15b81150b5613c2015c01d004a009c01d82b7022a00ac73084f1007a391a01dc01d007e00ec278403f8056007401281150092391c2a08e6102fa08340ef8107004e0d3401f836907320db42c0872a809302e404f403f82fa04541f781b2805700fc015801d09e200ac77b8024807f0cec012801d02fa0914125803f022a08ba01fc17d048a009c0bf8250804b009401f8e92804b0094051403f804a0074015803f0b7a3b4201fc0250056007401382b70b723b42015c027007e0072012c027003a0094015803f8b6e16c415b402b804e007401f802b0cf20ada015c421003a0a6c0da80250aaa0124129864f0d5609e403a83e70096009c1d0802b01d2043c12f805b0782025c1dd81f100da185c3218ee10b29012600e827900ea009402480b3004e007415b850309e203a4087839904c60a4c76a859f154e0e22024c279004a140c03a8027009201e415b808f0b3e060c14780eb0c7e055a047c027013101e6012805b81660072024cbc9004b09e403a802700b600740be82b700f2027c04c804907420db41be84f103e2012c01280e9021e18fc26c8399052a0d642fa8392809313c4074810f07ea00ac12f83c107ce01240f88b7309b20a541a885f5074d01e6013805b056e00742d585bd02fa01d413c80cf00f20e4410c821f04260d3c275815080b7007401d805b003901d607d801d040e009c16785790b6e0ada02dc215059d00d60ef82070422085401a805b0411009e01380fa80e7175c113403f89e20072013c1491d25007601f801d1e16009a018c3df0009009e01f801d004e3bdc013803f01fe0d9c0024027804e00fc00e80311d2600fa018c5b300e5009e03481b304f203f413d401d803a01d413980270746009c0028075018e00c44b880d70776036a013c08f004e1144749408f811e031e03a80c71d25036e159823f048d035e1d0823f070d031e2d683ea811f0adc0ac80759d26023c0138075018e114400281a7074603fa063c11d0ad6170a03ac08f004e16cc03a408f8a9a009c105811d0b5e1a42013c069003a1014105802680e701a40f08205034e03c416d81e880ab0b04276403580aa023c01a85bd08a202e40638224806b01542d985a70b7a01cc09d833b030609e406f8157005200d2039c05500e61134063c0050746026613c815707760e02039c0550b7a023c2d9817d0b4e15f47af8099076a01cc0c180df0386055a039c26f05020bb412384e9048201ca04cc0050746115c06380db07fe150c22f809904de091c144877f0cbe090432640998ae21cf41488248811f01542d9817d0b4e16f413e808f013201a405fc27904f603dc15740998afa03a422883a3000a031c06d838f0096026417482a50709026614482c31dbd025e1d082a50781023e02a85b30b7a007203ac11d041613ca02ac05500ea048415b80b9044a0e8c29d806680eb0adc25e805500d203cc23a82250066038a02ac5a90b6a015403a82cd02fa02641da80bf00ea0b34034817d01ae060c07c808f06a209940c2408f81f2025c04783b3078200a426b82570c6e17b412640979182025a06bc2cd0afa0ae41ab82ef09d205445dd86a104a218e4168838b0459033e10c820503e2084a04cc099073e0ada04cc2b7008211c40344075856e0524163405b863a00ec02d8075056e026416686bb044d026601d8d5f00b601d404f85b502fa16a42be82c7013206cc1da82d88133026405fc28105da0d5414e81510d3e0fcc2f682b304ae091a04cc099068e0ae41df815107e61a841f3863904ca0e2c1e1409982ae01a435b869f0d42190c31c846d0716025c24582d1054d025e23884e904ca095c0c28bf1068501d602d803b0afa10842de85b70b560864102821302fa0d3c025850f09d201d4163807902a22eec34f824b0c863bb40f782fd03a20d240f540798292128203ac50f040a15f416680751e0a08b203ac25504ca092c119821e80b700ec16482cb00b616f408a85b708a23b4400284090941016e16582c901d200ec2be82b70812015410c8205042608741a283bd09de00a438e40558596) (ReplayFast.packedGroup 6 0xab405040cb8b32028205cc1c9014102a621d80a080ff119427a4001816601fc05c80a900020012062ce6704b5030e0c38e6b04b501a60348012816f03ec00940a98116029e05c8030811f15f420e40898afa03a2042c57d08a902062be811480e315f4038407b8afa04e2032c57d00c9017e2be805e803f15f400f40618afa1cd202ec57d1ea9015e2be8dfc808f15f47ed40418afa3e1a01ec57d1ee900d62be8f52804715f47bc401b8afa3d9200cc57d174d00462ee815500f606da007c15704f6161c1a6400983c208642c7821c800f000425580071e160632003c007085a03d40008089001e038c00484ab02163332004c157006a05f2003cdb9000300047b484d1000e047c266801901ea038c06f80c3097a00540b986970355001e25e80190002010406a811b026d000601184bd011e09f4004801b029603d407180cf01be030c26480110afa03b400385ab058e16f401e8eeb010a02a40a4800103b2366c0a681d700ba3a12008c4cd031a03d40a584bd011e09f408980cb0102033c06f84a3030e011c00882f1024e11f40308696802312f4047808100320042023c0f50296002406180a51b3a0372008c3490021008e7378186803314147b481188023001c0a58011022603d406780c300320bc40908187085a39dc09d401984ae096a008c0070012023c0a580f501c6033c06f84bd04fa045405b800f0022104c06e804700ae0502008c00f1d520bc42fa8332800f00240a580f501be12f407680071dd6141423785bd0311002607a80e3019e030c25e8019000e133428280cb00120044011403d8b7a0862011c5770ac63ef449584808023029c00b836f0d2d002607a8019000e032c28284c9011e006c0a580df097a0024008827d027e16f46aa857d16c6285c5e9879116d9004625e80f5011e006400385050196134401180c5002206aa011c4bd01ea037c0a5801b011e006400385050196002407680ad018210841ca829b058e040431186250cf61a4c25d83f9110900262688009016e14b2008c34902790026264857d04fa04fc2d585bd010a02a400081d9007a0042000c009147e2a744f68297000100263c88e8f18c1001e07a80ed0afa023c00d814b01c6037c25e8f69074a09f40038009004616ac16385bd01c205140428d5b0c7a1a2c3a780d909de14942868d3a81b313a429281510a16076463040198296006408a4085957e269c0758a30803303d407180cf018612f40a984cd09a214140658019029e120425180848033006406c815b087a0564240415b88ca402c09b837682b33ef427280b7031d0066251852f090217a400c8fbd05c215da0a9ce6f1ed2061a047cf571e16061a00dc14b01ea038c06f84bd03be023c0a580f501c6033c06f80c3097a056425e80f50186037c06780e302a612f407a80df01c6006c0ef814b019e030c00782bf02b605320a9c1df02a616f400d814d0fa2056e4a3893103fa24520a9c1df02a502ee7de842d0901023e25780bb011d05660ef81130b7a054e215814d12c6121c48c414d861e07520a5c0f501c6019c0c38d5d008a033c06185e9031a128c7de84808287089400940f581ea019c0c380f7808a03ca07ac143029612f407b80f5058a09f20a5c1430b7a12f407a850501e6011424f4143828603a20a4c91b123203ac48e4145952a2b8407589da828712ac0c680f7808203ca005c1430016163c2c4835281df10540c880f706e2052a01ac57f0699005e0d082f30362133c0a2819f029a053c092847f08f2369c02d8017006a011402183e909aa07747128149001e17f420980ef088206ca0a4c49d029209f400985ad044905262d48730828b067c0a681251b4e016c0d080e1001204da0a1c00b05de161c1ab41418166120209fc2c7037a09f209dc37306e239e4240413182ce10f2095c57d0225048604586be81470514051411f828a050427a411d8a32054a08dc0d5024e06aa078c0b301e101a60468068823335740c34117832e15ea072c1d301b603ba064c067030d02ee2de8112814702e424040a1832e003a035c1d301e1012605981d30009003e0078373001e369c0648dd1017602840358ddb025a0122050c00f1bb6003c1b981751b4e12fa007c0a301ca028419f8383022e05d46e8800f0bee145419440a1822e0284072849b1ba2003c05184b9207617ac36f84f908c617dc12d8ec51996019c0c884fb030d045e0728dd1001e37ca072cdd10176028c0648e910d1e14a408c40a19ba2028c0508329022e1a3434780e50a520d940ba8df3001e032408cc1b902f5045e6e89037017503a6074845c812303a4048411581d2116a070c0e901c1044e07482d280d3048403440db81b601a2046c08d00d1043e16e806880cf019c034410d889201a2084c10900d1041e0878068820b045403440ff821a01a207ec11700d103ee08980688107020c03440f9846a01a203bc07700d10346068806880b7016c03440f78692068a07ac3b5073903ce1da839e800b0f8400240f187b20012077c3db000903b6222800481c70f4400240df87a6001206dc4470009035e1e58004819f0f1c002408d811a0012065c39b0009031e1eb800481870f3c002407d80fa001205cc3af000902d61d680048167125c00240af8532124a051cdd10176028405180c905ee02ec050849506c62352051c00f013d))) (q (ReplayFast.packedGroup 6 0x4ac0a8808b000215b409d85fc807f061c0598481024a04d4051816500f20124002402f805e02b400e804702b61a3c33d80dd01ea38c41fe846715e500be056801d02b61a3c33d80f502c224b41f285e6804b007425980dd01410076026805b003203740ad81b30d1a036c33e82e707c6050419a401981ba0074031802100b600940d980fb01fa061c009812d010e0062012cc910d1e056444f855d025a0322010c4b301ba00ba00ec4b301ba00bc06e81b30966021464886930d5a1a3c29480dd003a0a6c0828107031a12740c384a3025a03dc73480f502a2032c0a7856d0a3e01d41bd8fb5083e03e400f847708fe0ec42f48e9b0abe01ca00ec4b319221a4c356868f01ba0074010855d02b2032c0858334804300340428067031a061c01082a104fa004c02784a30086064411b8413007e009409c401d8966021428f801d00ce013c20981388093022c095404782b61a4c35686990c4e037419a8145019e0b9c36a813c808b006c34b403b8112059a018c53102b500160028007006100be04481b28057006c12c80968007000c0ab401f813e177c006809f0172007c015803b0bba00bc6e8842d001a0224040802903a601442408045030e13d405e81290122085c2bb4045806e3ef201dcdb90936177404480588057007c05c809f001a019c0c3849d0bba177c015833f0026131408381350266019c25a8db9000e362402480a707620212015c09f0172007c2ef8067030e016c017842d1ce239dc0158013066e39e4025804f1d76039a015c09f0172007c00385dd0bbe019c0c38e77085a00bc07c80fd06823ed41b885fb00760bc42a88fab0056103c08e401f817201b40338187013e17742ef801f008a03dc08840458172019c0c38069008a03e47de8137068202ec09381d3008d007e0338187096a04d415b8f09074a03cc00f814880db02a40d9406181ea101a02cc0810052074c03e8169096a01fc240404d8b9e03d406e8fa91db5012e39c8217023501262398191015501160228037055100ee179825b060a1a5a017c5d7013d00ae0728031016a045a014c0890055009e27f80ec80430a8413e84bd14ce1064010806f1a5a0404697809501a6013a010c02101ea2a6a010c3f517a500661d4815d05cd000e16f802f09de009c0fb8003025e0984157400380060b7c12c803b005e02dc041807701fe098476681b103220084038826905ea0c0c09382eb04d5000e16f803b000e0124001801907760e6200cc0490485000e16f8261004e046401781f70076001c024800301b6006412184ef13f200a431d861b02d601b402589e68007147c4c08adb15be27ac00181ca80930b7c13082590a3e004c16f8ecd04b2089402c822b014a00f40ee830b09ba0bc201dc03b036500be01d81b3004e04647668b5f0a9a05b47668b57009a009c16f82611d9a01245a4802f14010126766804901fe2a8a026c04905be096405b8077010e03fc03180271d9a0064107810d03322a8c16f82611d9a09645b180710bea1004049828b06620c640c58e37030d0126013811905be098476682590a3e012402680070d7a013c42f8142809b0124766854d0076263c1dd816d184901262a6851f009205b41544049804e0b7c1308ecd04b2147c00380db0092018400c89a9009a25f44cf8969132e00be017860f1b0d013628f84a7009a2afc4f28ab5011a0e2455d408d850a17d455c404d8e5e185c30c86430c3a361c0264061823230a44d28abd145a00bc1018e0e80930b7c1308ecd04b20232013c2df04b2009c7668b4c804f0b7c12c802704c22812013c2df0a9a096428f8049004e01242778ecd05be096428f800700c10236009822500b61302030c98504de25c41c28003024501262778ecd05be096401d851f0092026c09181df01b207ec087823b068202cc18b82d5028e035c187404985be096401d822901fe0b5201dc0e30076018416f82590a9a05b41c2402782da009a00fc049003d0186070817c8077038c070842100c2037c01d815507e211ec530403b8152147c1ca8421076e0aa406f808d0075037e030851f072a10841db82a901be03841f880f104ae095454b8a2b1dde28f40f381a50c7a1a2c0d440f18152018407080e307e2019c530406181c6037c16f825904c20fc4531851f072a10841db803d00c2074c078416d8a0203b20b5cf290245008e2808023023e0702015c081000e074c015416783a60202050c0810365003e00780a08013002405041619c9a0282047c08f0141022604480a0810b0214050400b80160282040c081014104ae09580a080e301c4050415f835e028203dc07b0141019603280a080bf017c050406f80de028202ac0550141007e00f80a082b7349c050406180c202820acc4610141055665f80a082a72cd40504151884602820a7ce110141053635a80a082972594050405d80ba028202bc0570141052620680a0828b3dec0504047808e0282020c041014100f601e80a082833e3c0504035806a0282011c0230141006e00d80a0827f1804050413d8d52028209cc3330141047e76e80a08033006405041198b0e028208ac2c10141044e15e80a082170a8c05041018b06028207ac557014103b66c280a081d7109c05040e988660282071c58f014103862c580a081bf161405040dd886e028206cc5210141035615580a0819f) (q (ReplayFast.packedGroup 5 0x1c00180f502fa00f405c8009000a087416a825900160adc029825109160ae42fa828d060d002e000800501ea05f400383950a0201840e78034800b0004004800301ea05f401080b9015203a406e80eb0166002c0118855029a205400f80048017000407480b301d6037405480090006008415b806b021e21540a688148013000c07a817d001203a406e80eb016600644684009803e001c00180f502fa02e413b82d505de0964136826704a20ad4153809d03f600b431b86490461001e00080030536007c003800b001217d42004007800606cc00080d5022603a406e808b10e1000e00080f502fa000c076854b023e001c01d8081083e030404480b3022a108405c800d0052018c00f85e90b96040c717814a801b03d40be80070112022c0958015013d001e07a817d0006047c01e80210172001c008800f053603e413380fd011e027c7da80db0bba075c0f1882310e200344424011800e147c07a8421001e0a6c00b400f800e03d40be800301da153401e801d001e042400980f502fa000c076854d007a001c00e800f021209cc04f85db09be02e40dd808b010a034400880c2803b03ec06382730436023a007c0b900ce013a002c10f02f20012003c0f502fa000c08f80b9000e007404c80fd001d007607a817d000603b400f80b3080617a2001c0f502fa13fc27b801f0bd202cc00e84cb0172019c01280f9000601ea012c0b9000e019c00980fd0131007607a817d09ee13fc04480b3003900866e8800100b602a408a8021003600f405c881d06e6106c1a5805d008213dc012831d0bd20b5404480b2804b000408a856d027a37ec359402181ea05f200cc02300d5005e00c80ca802b00cc009400d819a04fa000c0010172374407a801f002e00341c685cf00422f4421e80150a06010c0774021804205f200bc187086a105c12e8e4904b500560008dd101ea007c00a8163071a173c00b8cf91a560c841918397094a04841ae401780361a5c04b8ecd0ac5005625e8d5d0ac601141f6400180020b7c00b8021004a0dc417882f3006a1224015812704c23b3427b80151cee04dc01b801309ba08aa012c001002e006c01e82df004a019402b802b012e0984009801f04450096000801b002e0b7c11b809680430b7c013805d046e0dc4062401780020b7c0648021000202cc00b802700ae007600f85e8802f00042a4801700020b7c0c3826d001d005e00085550a3e022c00b805502a6006601886b0802f000416f80c8800300bc0c3800106e6005a000c01d004a00bc0c3815b0d261ab40c684a3003202cc0e9848101ea284c058803f000202fc01c80af1c55000605984b30536) (ReplayFast.packedGroup 2 0xdd1017203d40be8003000e001427b8057023e152c000801f0012087416a82770ba6099c214400981ba03ac0af88d08003000407a817d000a015c2a5854d09ee047c00380030036008400480a901d20374075815f011621540a68815003e043c0b88d53201a08840984009862a0b5402f848a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20827 : (runProg 6 (evenMask 217) (s20827,get4 s20827 0) p20827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h38 h62 h64 h78 h80 h87 h90 h93 h102 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s20827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4996 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1007,(R (R Z6917 u16 16) u80 80),Z1007,Z1007⟩,⟨Z2006,Z7434,Z2006,Z2006⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z178,Z5385,Z178,Z178⟩,⟨Z1150,(R Z7004 u30 30),Z1150,Z1150⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),Z7595,(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,Z3686⟩,⟨⟨(R Z377 u16 16),Z5779,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1383,(R Z7193 u30 30),Z1383,Z1383⟩,⟨(R u113 Z2554 113),(R Z7774 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4220⟩,⟨⟨(R u78 Z715 78),Z6745,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z7334 u16 16) u30 30) u80 80),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2843,Z4746⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5202 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1036,Z6936,Z1036,Z1036⟩,⟨Z2049,(R Z7459 u30 30),Z2049,Z2049⟩,Z3378⟩,⟨⟨(R u65 Z226 65),Z5466,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1204,Z7049,Z1204,Z1204⟩,⟨(R u45 Z2311 45),Z7648,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3794⟩,⟨⟨(R Z405 u80 80),(R (R Z6234 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u26 Z1415 26),(R Z7237 u64 64),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2647,(R (R Z7793 u30 30) u64 64),Z2647,Z2647⟩,(R Z4346 u106 106)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z6788,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R Z1780 u102 102),(R (R Z7356 u16 16) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2870,Z4803⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5254,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1099,Z6959,Z1099,Z1099⟩,⟨Z2068,(R Z7511 u64 64),Z2068,Z2068⟩,Z3500⟩,⟨⟨Z300,(R Z5544 u87 87),Z300,Z300⟩,⟨Z1221,Z7083,Z1221,Z1221⟩,⟨(R (R Z2484 u80 80) u111 111),Z7675,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3876⟩,⟨⟨(R u107 Z542 107),Z6354,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1460 u90 90),Z7287,(R Z1460 u90 90),(R Z1460 u90 90)⟩,Z2681,Z4494⟩,⟨⟨(R Z931 u90 90),Z6825,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1861,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1861,Z1861⟩,Z2889,Z4864⟩⟩,⟨⟨⟨Z139,Z5317,Z139,Z139⟩,⟨Z1131,Z6978,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7565 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3614⟩,⟨⟨(R Z349 u87 87),Z5673,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1304 u90 90),(R Z7166 u64 64),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u113 Z2518 113),(R Z7729 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4032⟩,⟨⟨(R Z590 u16 16),Z6678,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1578,(R (R Z7305 u16 16) u80 80),Z1578,Z1578⟩,(R (R Z2781 u102 102) u126 126),Z4604⟩,⟨⟨Z990,(R Z6882 u64 64),Z990,Z990⟩,⟨Z1888,(R Z7410 u64 64),Z1888,Z1888⟩,(R u124 Z3098 124),Z4948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5015 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,(R (R Z6922 u16 16) u80 80),Z1017,Z1017⟩,⟨Z2021,Z7442,Z2021,Z2021⟩,(R u124 Z3309 124)⟩,⟨⟨Z184,Z5408,Z184,Z184⟩,⟨Z1155,Z7012,Z1155,Z1155⟩,⟨(R u43 Z2246 43),(R Z7601 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3713⟩,⟨⟨Z383,(R Z5802 u106 106),Z383,Z383⟩,⟨Z1389,Z7211,Z1389,Z1389⟩,⟨(R u113 Z2558 113),(R Z7779 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4234⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z6767 u16 16) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R Z1672 u80 80),(R (R Z7338 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,Z2850,(R Z4770 u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1040,Z6941,Z1040,Z1040⟩,⟨(R u38 Z2053 38),Z7471,(R u38 Z2053 38),(R u38 Z2053 38)⟩,Z3433⟩,⟨⟨(R u65 Z239 65),Z5474,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1209,(R (R Z7056 u16 16) u80 80),Z1209,Z1209⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z7655 u30 30),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3825⟩,⟨⟨(R u65 Z446 65),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,Z7246,Z1421,Z1421⟩,⟨(R Z2653 u60 60),(R Z7826 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z4356⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6794,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2875,(R Z4816 u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5273,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,Z6963,Z1107,Z1107⟩,⟨Z2084,(R Z7532 u30 30),Z2084,Z2084⟩,Z3517⟩,⟨⟨Z315,(R Z5552 u87 87),Z315,Z315⟩,⟨Z1243,(R Z7109 u30 30),Z1243,Z1243⟩,⟨(R u113 Z2506 113),Z7683,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3881⟩,⟨⟨(R u107 Z551 107),Z6478,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1503 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2708 113),Z4554⟩,⟨⟨Z941,Z6843,Z941,Z941⟩,⟨Z1869,(R (R Z7389 u16 16) u80 80),Z1869,Z1869⟩,(R (R Z2942 u123 123) u125 125),(R Z4883 u106 106)⟩⟩,⟨⟨⟨Z160,Z5322,Z160,Z160⟩,⟨Z1135,Z6982,Z1135,Z1135⟩,⟨(R Z2176 u46 46),Z7571,(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3618⟩,⟨⟨Z353,Z5688,Z353,Z353⟩,⟨(R u26 Z1315 26),(R (R Z7176 u16 16) u80 80),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u49 Z2523 49),(R Z7735 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4076⟩,⟨⟨Z599,Z6716,Z599,Z599⟩,⟨(R u127 (R u93 Z1602 93) 127),(R (R Z7314 u16 16) u80 80),(R u127 (R u93 Z1602 93) 127),(R u127 (R u93 Z1602 93) 127)⟩,(R (R Z2785 u102 102) u126 126),Z4656⟩,⟨⟨Z995,(R Z6892 u30 30),Z995,Z995⟩,⟨(R u109 Z1930 109),(R Z7414 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u124 (R Z3102 u123 123) 124),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5024,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,(R (R Z6927 u16 16) u80 80),Z1026,Z1026⟩,⟨Z2029,Z7449,Z2029,Z2029⟩,Z3325⟩,⟨⟨Z188,(R Z5427 u87 87),Z188,Z188⟩,⟨Z1161,(R Z7026 u64 64),Z1161,Z1161⟩,⟨(R u107 Z2273 107),Z7619,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3760⟩,⟨⟨Z391,(R Z5853 u106 106),Z391,Z391⟩,⟨Z1397,Z7223,Z1397,Z1397⟩,⟨(R u49 Z2588 49),(R Z7784 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4254⟩,⟨⟨Z724,(R (R Z6774 u16 16) u80 80),Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2861 u64 64),(R Z4778 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5225 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1063 u29 29),(R Z6945 u64 64),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u38 Z2060 38),(R Z7482 u64 64),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z3464⟩,⟨⟨(R u38 Z263 38),(R Z5494 u106 106),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1213,(R (R Z7065 u16 16) u80 80),Z1213,Z1213⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7659 u30 30) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3831⟩,⟨⟨(R u26 Z475 26),Z6302,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1430,Z7255,Z1430,Z1430⟩,⟨(R u124 Z2665 124),Z7835,(R u124 Z2665 124),(R u124 Z2665 124)⟩,(R (R Z4400 u87 87) u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6806,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2879,Z4840⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5281,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1117 u30 30),Z6967,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2094,(R Z7537 u30 30),Z2094,Z2094⟩,Z3531⟩,⟨⟨Z330,(R Z5567 u87 87),Z330,Z330⟩,⟨(R Z1251 u87 87),(R Z7138 u30 30),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u113 Z2510 113),Z7695,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3996 u87 87)⟩,⟨⟨(R u107 Z558 107),(R Z6534 u30 30),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u125 125),(R (R Z7297 u16 16) u80 80),(R (R u93 (R Z1517 u77 77) 93) u125 125),(R (R u93 (R Z1517 u77 77) 93) u125 125)⟩,(R u113 Z2720 113),(R Z4566 u106 106)⟩,⟨⟨Z971,(R Z6850 u30 30),Z971,Z971⟩,⟨Z1875,(R (R Z7393 u16 16) u80 80),Z1875,Z1875⟩,(R (R (R Z2997 u90 90) u106 106) u126 126),(R Z4890 u106 106)⟩⟩,⟨⟨⟨Z166,(R Z5335 u87 87),Z166,Z166⟩,⟨Z1140,Z6993,Z1140,Z1140⟩,⟨(R u43 Z2213 43),(R Z7577 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3633⟩,⟨⟨Z359,Z5754,Z359,Z359⟩,⟨(R u26 Z1322 26),(R (R Z7183 u16 16) u80 80),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u49 Z2528 49),(R (R Z7740 u30 30) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4096⟩,⟨⟨(R Z612 u80 80),Z6721,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u127 (R u93 Z1611 93) 127),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u127 (R u93 Z1611 93) 127),(R u127 (R u93 Z1611 93) 127)⟩,Z2810,Z4696⟩,⟨⟨Z999,Z6902,Z999,Z999⟩,⟨(R u38 Z1956 38),(R Z7422 u64 64),(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64),(R Z4967 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5043 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,Z6932,Z1030,Z1030⟩,⟨(R Z2044 u111 111),(R Z7455 u30 30),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3352⟩,⟨⟨Z193,(R Z5448 u106 106),Z193,Z193⟩,⟨Z1173,Z7032,Z1173,Z1173⟩,⟨(R u107 Z2277 107),Z7639,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3764⟩,⟨⟨(R Z400 u80 80),(R Z6026 u64 64),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1411 u123 123),Z7228,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u113 Z2613 113),(R Z7788 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4288⟩,⟨⟨(R Z749 u16 16),Z6781,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,(R (R Z7348 u16 16) u80 80),Z1755,Z1755⟩,(R Z2866 u64 64),Z4790⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5231 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u87 87),(R Z6950 u30 30),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u38 Z2064 38),Z7489,(R u38 Z2064 38),(R u38 Z2064 38)⟩,Z3489⟩,⟨⟨(R u78 Z284 78),(R (R Z5526 u87 87) u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1217,Z7074,Z1217,Z1217⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7669,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3866⟩,⟨⟨Z512,Z6330,Z512,Z512⟩,⟨(R u124 Z1449 124),Z7276,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2672 124),Z7849,(R u124 Z2672 124),(R u124 Z2672 124)⟩,(R Z4408 u87 87)⟩,⟨⟨Z906,(R Z6820 u30 30),Z906,Z906⟩,⟨Z1850,(R (R Z7373 u16 16) u80 80),Z1850,Z1850⟩,Z2884,Z4859⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5299 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1125,Z6972,Z1125,Z1125⟩,⟨(R Z2098 u102 102),(R Z7556 u64 64),(R Z2098 u102 102),(R Z2098 u102 102)⟩,Z3566⟩,⟨⟨Z341,Z5663,Z341,Z341⟩,⟨(R u26 Z1257 26),(R (R Z7144 u30 30) u64 64),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u113 Z2514 113),Z7714,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z4016⟩,⟨⟨Z579,(R Z6586 u30 30),Z579,Z579⟩,⟨(R u93 (R u78 Z1553 78) 93),(R (R Z7301 u16 16) u80 80),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,(R u62 Z2749 62),Z4574⟩,⟨⟨(R Z985 u87 87),Z6869,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1884,(R Z7402 u30 30),Z1884,Z1884⟩,(R u124 Z3093 124),Z4933⟩⟩,⟨⟨⟨Z174,Z5359,Z174,Z174⟩,⟨Z1145,Z6999,Z1145,Z1145⟩,⟨(R u107 Z2230 107),(R Z7588 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3656⟩,⟨⟨Z366,(R Z5768 u106 106),Z366,Z366⟩,⟨(R (R u26 Z1333 26) u30 30),Z7189,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u113 Z2550 113),Z7764,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z4198 u87 87)⟩,⟨⟨(R Z616 u80 80),Z6727,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1630,(R (R Z7330 u16 16) u80 80),Z1630,Z1630⟩,(R u127 Z2830 127),Z4741⟩,⟨⟨Z1003,Z6907,Z1003,Z1003⟩,⟨(R (R u38 Z1965 38) u46 46),Z7429,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127),(R Z4974 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4997,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1008,(R (R Z6919 u16 16) u80 80),Z1008,Z1008⟩,⟨Z2017,(R Z7435 u30 30),Z2017,Z2017⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z179,Z5386,Z179,Z179⟩,⟨Z1152,(R Z7005 u30 30),Z1152,Z1152⟩,⟨Z2242,(R Z7598 u30 30),Z2242,Z2242⟩,Z3688⟩,⟨⟨(R Z378 u16 16),(R Z5796 u106 106),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1385,Z7198,Z1385,Z1385⟩,⟨(R u113 Z2555 113),(R (R Z7775 u30 30) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4228⟩,⟨⟨(R u78 Z716 78),Z6760,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7335 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2844,Z4747⟩⟩,⟨⟨⟨Z35,Z5203,Z35,Z35⟩,⟨Z1037,(R Z6937 u30 30),Z1037,Z1037⟩,⟨(R u38 Z2050 38),(R (R Z7460 u30 30) u64 64),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z3393⟩,⟨⟨(R u65 Z227 65),(R Z5467 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,(R (R Z7053 u16 16) u80 80),Z1205,Z1205⟩,⟨(R u109 Z2314 109),Z7650,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3799⟩,⟨⟨(R u1 Z414 1),(R (R Z6242 u16 16) u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1416 26),Z7238,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R Z2650 u60 60),(R (R Z7795 u30 30) u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(R Z4348 u106 106)⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z6789,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R Z1781 u106 106),(R (R Z7358 u16 16) u80 80),(R Z1781 u106 106),(R Z1781 u106 106)⟩,Z2872,Z4808⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5268,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,Z6960,Z1101,Z1101⟩,⟨Z2069,Z7518,Z2069,Z2069⟩,Z3501⟩,⟨⟨Z308,(R (R Z5545 u87 87) u106 106),Z308,Z308⟩,⟨Z1224,(R Z7086 u30 30),Z1224,Z1224⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7677 u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3877⟩,⟨⟨(R u107 Z545 107),(R Z6458 u30 30),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1493 93),Z7288,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2682 49),Z4496⟩,⟨⟨Z932,(R Z6828 u64 64),Z932,Z932⟩,⟨Z1862,(R (R Z7383 u16 16) u80 80),Z1862,Z1862⟩,Z2891,(R Z4870 u106 106)⟩⟩,⟨⟨⟨Z141,Z5318,Z141,Z141⟩,⟨Z1132,Z6979,Z1132,Z1132⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7567,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3615⟩,⟨⟨(R Z350 u87 87),Z5675,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1309 26),(R Z7169 u64 64),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u113 Z2519 113),(R Z7732 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4036⟩,⟨⟨(R Z591 u16 16),(R Z6686 u64 64),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1580,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1580,Z1580⟩,(R Z2782 u126 126),Z4608⟩,⟨⟨Z991,(R (R Z6885 u16 16) u80 80),Z991,Z991⟩,⟨Z1889,Z7411,Z1889,Z1889⟩,(R u124 (R Z3099 u123 123) 124),(R Z4952 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5016,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,(R (R (R Z6923 u16 16) u30 30) u80 80),Z1021,Z1021⟩,⟨Z2022,(R Z7443 u64 64),Z2022,Z2022⟩,Z3319⟩,⟨⟨Z185,(R Z5419 u87 87),Z185,Z185⟩,⟨Z1156,Z7018,Z1156,Z1156⟩,⟨(R u43 Z2247 43),(R (R Z7604 u30 30) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3756⟩,⟨⟨Z385,(R Z5803 u106 106),Z385,Z385⟩,⟨Z1391,Z7215,Z1391,Z1391⟩,⟨Z2575,(R (R Z7781 u30 30) u64 64),Z2575,Z2575⟩,Z4236⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z6769 u16 16) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1678,(R (R Z7339 u16 16) u80 80),Z1678,Z1678⟩,Z2852,Z4772⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5216 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,Z6942,Z1041,Z1041⟩,⟨Z2054,Z7474,Z2054,Z2054⟩,Z3434⟩,⟨⟨(R Z244 u77 77),(R Z5475 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1210,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1210,Z1210⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7656 u30 30),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3827⟩,⟨⟨(R Z455 u77 77),(R (R Z6274 u16 16) u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u26 Z1424 26),(R Z7247 u64 64),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R Z2654 u60 60),Z7828,(R Z2654 u60 60),(R Z2654 u60 60)⟩,(R Z4376 u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6797 u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2876,(R Z4817 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5278,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,Z6964,Z1108,Z1108⟩,⟨Z2085,(R Z7533 u30 30),Z2085,Z2085⟩,Z3519⟩,⟨⟨Z318,(R (R Z5553 u87 87) u106 106),Z318,Z318⟩,⟨Z1246,(R Z7117 u64 64),Z1246,Z1246⟩,⟨(R u113 Z2507 113),(R Z7684 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3918 u87 87)⟩,⟨⟨(R u107 Z554 107),Z6482,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R (R Z7294 u16 16) u80 80),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,(R u113 Z2713 113),Z4556⟩,⟨⟨Z959,Z6844,Z959,Z959⟩,⟨Z1870,(R (R Z7390 u16 16) u80 80),Z1870,Z1870⟩,Z2946,Z4884⟩⟩,⟨⟨⟨Z161,Z5323,Z161,Z161⟩,⟨Z1136,Z6988,Z1136,Z1136⟩,⟨(R Z2177 u46 46),Z7573,(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3619⟩,⟨⟨Z354,(R Z5693 u106 106),Z354,Z354⟩,⟨(R u26 Z1316 26),(R (R Z7177 u16 16) u80 80),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u49 Z2524 49),(R Z7737 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4082⟩,⟨⟨Z605,Z6717,Z605,Z605⟩,⟨Z1604,(R (R Z7316 u16 16) u80 80),Z1604,Z1604⟩,(R (R Z2786 u102 102) u126 126),(R Z4676 u106 106)⟩,⟨⟨Z996,Z6898,Z996,Z996⟩,⟨(R u109 Z1931 109),Z7417,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u124 (R Z3103 u123 123) 124),(R Z4960 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5025,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R (R Z6928 u16 16) u80 80),Z1027,Z1027⟩,⟨Z2032,Z7451,Z2032,Z2032⟩,Z3337⟩,⟨⟨Z190,Z5444,Z190,Z190⟩,⟨Z1164,Z7027,Z1164,Z1164⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7628,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3761⟩,⟨⟨Z392,Z5970,Z392,Z392⟩,⟨(R Z1408 u123 123),Z7225,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u113 Z2602 113),(R Z7785 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4256⟩,⟨⟨(R Z746 u16 16),(R (R Z6775 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7343 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2862 u64 64),Z4779⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5226 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z6946,Z1065,Z1065⟩,⟨(R u38 Z2061 38),Z7484,(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z3465⟩,⟨⟨(R Z268 u14 14),(R Z5495 u106 106),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1214,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1214,Z1214⟩,⟨Z2435,Z7663,Z2435,Z2435⟩,Z3832⟩,⟨⟨(R u78 Z486 78),Z6306,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u124 Z1446 124),(R Z7256 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2668 124),(R Z7836 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R Z4402 u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6808,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R (R (R Z7367 u16 16) u30 30) u80 80),Z1833,Z1833⟩,Z2880,(R Z4843 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5292 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1121 u30 30),Z6969,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2095,(R (R Z7538 u30 30) u64 64),Z2095,Z2095⟩,Z3536⟩,⟨⟨Z331,(R (R Z5572 u87 87) u106 106),Z331,Z331⟩,⟨(R Z1252 u87 87),(R Z7140 u30 30),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u113 Z2511 113),(R Z7696 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4004⟩,⟨⟨Z559,Z6562,Z559,Z559⟩,⟨(R (R u93 (R Z1518 u77 77) 93) u125 125),(R (R (R Z7298 u16 16) u30 30) u80 80),(R (R u93 (R Z1518 u77 77) 93) u125 125),(R (R u93 (R Z1518 u77 77) 93) u125 125)⟩,(R u113 Z2726 113),(R Z4568 u106 106)⟩,⟨⟨Z982,(R Z6851 u30 30),Z982,Z982⟩,⟨Z1876,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1876,Z1876⟩,(R u124 Z3089 124),Z4894⟩⟩,⟨⟨⟨Z167,(R Z5336 u87 87),Z167,Z167⟩,⟨Z1142,Z6994,Z1142,Z1142⟩,⟨(R u43 Z2214 43),Z7578,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3641⟩,⟨⟨Z360,(R Z5755 u106 106),Z360,Z360⟩,⟨(R u26 Z1323 26),(R (R Z7184 u16 16) u80 80),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u49 Z2529 49),Z7750,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4102⟩,⟨⟨(R Z613 u80 80),(R Z6722 u30 30),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u127 (R u93 Z1614 93) 127),(R (R Z7325 u16 16) u80 80),(R u127 (R u93 Z1614 93) 127),(R u127 (R u93 Z1614 93) 127)⟩,(R u127 Z2815 127),Z4734⟩,⟨⟨Z1000,Z6904,Z1000,Z1000⟩,⟨(R u38 Z1959 38),Z7423,(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),(R Z4969 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5047,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,Z6933,Z1031,Z1031⟩,⟨(R Z2046 u111 111),(R Z7456 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3357⟩,⟨⟨(R u1 Z195 1),Z5449,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,(R Z7033 u64 64),Z1201,Z1201⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7641,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3765⟩,⟨⟨(R Z401 u80 80),(R Z6098 u64 64),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1412 u123 123),Z7231,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u113 Z2614 113),(R (R Z7790 u30 30) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4294⟩,⟨⟨Z767,Z6783,Z767,Z767⟩,⟨Z1773,(R (R Z7351 u16 16) u80 80),Z1773,Z1773⟩,Z2867,Z4794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5249,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z6954,Z1095,Z1095⟩,⟨(R u38 Z2065 38),(R Z7503 u30 30),(R u38 Z2065 38),(R u38 Z2065 38)⟩,Z3495⟩,⟨⟨(R u78 Z287 78),(R Z5527 u87 87),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1218,Z7075,Z1218,Z1218⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7672 u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3868⟩,⟨⟨(R u43 Z519 43),Z6334,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1457 124),(R Z7277 u64 64),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2673,(R Z7850 u64 64),Z2673,Z2673⟩,Z4474⟩,⟨⟨Z921,Z6822,Z921,Z921⟩,⟨Z1853,(R (R Z7377 u16 16) u80 80),Z1853,Z1853⟩,Z2885,Z4861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5303,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1126,(R Z6973 u30 30),Z1126,Z1126⟩,⟨(R Z2099 u102 102),(R Z7560 u64 64),(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z3569⟩,⟨⟨Z344,(R Z5666 u106 106),Z344,Z344⟩,⟨(R u26 Z1258 26),Z7155,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u113 Z2515 113),Z7723,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z4026 u106 106)⟩,⟨⟨(R Z586 u16 16),(R Z6594 u30 30),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u78 Z1559 78),(R (R Z7302 u16 16) u80 80),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u38 Z2750 38),Z4576⟩,⟨⟨Z986,(R Z6877 u64 64),Z986,Z986⟩,⟨Z1885,Z7405,Z1885,Z1885⟩,(R u124 Z3095 124),Z4937⟩⟩,⟨⟨⟨Z175,(R Z5376 u106 106),Z175,Z175⟩,⟨Z1146,(R Z7001 u30 30),Z1146,Z1146⟩,⟨(R u107 Z2232 107),Z7590,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3672⟩,⟨⟨Z369,Z5770,Z369,Z369⟩,⟨Z1360,Z7190,Z1360,Z1360⟩,⟨(R u113 Z2551 113),(R Z7768 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4200 u87 87)⟩,⟨⟨(R Z617 u80 80),(R (R Z6732 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R Z2836 u87 87),Z4742⟩,⟨⟨Z1004,Z6913,Z1004,Z1004⟩,⟨(R (R u38 Z1967 38) u46 46),Z7430,(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,(R u127 (R (R Z3262 u111 111) u123 123) 127),(R Z4975 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R (R Z6920 u16 16) u80 80),Z1009,Z1009⟩,⟨Z2018,Z7437,Z2018,Z2018⟩,(R u124 Z3307 124)⟩,⟨⟨Z182,Z5398,Z182,Z182⟩,⟨Z1153,(R Z7006 u30 30),Z1153,Z1153⟩,⟨(R u43 Z2243 43),(R Z7599 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3708⟩,⟨⟨Z380,Z5797,Z380,Z380⟩,⟨Z1387,Z7200,Z1387,Z1387⟩,⟨(R u113 Z2556 113),(R Z7776 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4230 u106 106)⟩,⟨⟨(R u78 Z717 78),(R (R Z6764 u16 16) u80 80),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7336 u16 16) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,Z2846,Z4768⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5208 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z6939,Z1038,Z1038⟩,⟨(R u38 Z2051 38),Z7468,(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z3395⟩,⟨⟨(R u65 Z232 65),Z5468,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1206,(R (R Z7054 u16 16) u80 80),Z1206,Z1206⟩,⟨(R u109 Z2315 109),(R Z7653 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3800⟩,⟨⟨(R u65 Z434 65),(R (R Z6246 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R Z7239 u30 30),Z1418,Z1418⟩,⟨Z2651,(R (R Z7796 u30 30) u64 64),Z2651,Z2651⟩,Z4350⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6790,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1782 u102 102) u106 106),(R (R Z7360 u16 16) u80 80),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,Z2873,Z4809⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5270,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,Z6961,Z1102,Z1102⟩,⟨Z2081,(R Z7522 u30 30),Z2081,Z2081⟩,Z3505⟩,⟨⟨Z309,(R Z5546 u87 87),Z309,Z309⟩,⟨Z1239,Z7091,Z1239,Z1239⟩,⟨(R u49 Z2490 49),Z7678,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3878⟩,⟨⟨(R u107 Z547 107),Z6466,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1494 93),(R Z7289 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2688 49),Z4498⟩,⟨⟨(R Z933 u90 90),Z6835,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1863,(R (R Z7384 u16 16) u80 80),Z1863,Z1863⟩,Z2893,Z4871⟩⟩,⟨⟨⟨Z158,Z5320,Z158,Z158⟩,⟨Z1133,Z6980,Z1133,Z1133⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7568,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3616⟩,⟨⟨(R Z351 u87 87),Z5676,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1310 26),(R (R Z7173 u16 16) u80 80),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u113 Z2521 113),(R Z7733 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z4056⟩,⟨⟨Z593,Z6690,Z593,Z593⟩,⟨Z1589,(R (R Z7309 u16 16) u80 80),Z1589,Z1589⟩,(R Z2783 u102 102),(R Z4652 u106 106)⟩,⟨⟨Z992,Z6886,Z992,Z992⟩,⟨Z1890,Z7412,Z1890,Z1890⟩,(R u124 (R Z3100 u123 123) 124),Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5017,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,(R (R Z6925 u16 16) u80 80),Z1022,Z1022⟩,⟨Z2025,(R Z7444 u30 30),Z2025,Z2025⟩,Z3321⟩,⟨⟨Z186,(R (R Z5425 u87 87) u106 106),Z186,Z186⟩,⟨Z1159,(R Z7021 u64 64),Z1159,Z1159⟩,⟨(R u43 Z2249 43),Z7608,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3758⟩,⟨⟨Z386,Z5807,Z386,Z386⟩,⟨Z1392,Z7216,Z1392,Z1392⟩,⟨(R u49 Z2576 49),(R Z7782 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4238⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R Z6770 u16 16) u30 30) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7340 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2853,Z4774⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5217,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1045,Z6943,Z1045,Z1045⟩,⟨Z2057,Z7475,Z2057,Z2057⟩,Z3439⟩,⟨⟨Z247,Z5476,Z247,Z247⟩,⟨Z1211,(R (R Z7062 u16 16) u80 80),Z1211,Z1211⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7657 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3829⟩,⟨⟨Z459,(R (R Z6278 u16 16) u80 80),Z459,Z459⟩,⟨(R u26 Z1425 26),(R Z7248 u30 30),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u124 Z2659 124),(R Z7829 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(R Z4384 u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6801,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2877,(R (R Z4820 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5279 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,Z6965,Z1111,Z1111⟩,⟨Z2092,(R Z7534 u30 30),Z2092,Z2092⟩,Z3525⟩,⟨⟨Z320,(R Z5554 u87 87),Z320,Z320⟩,⟨(R Z1248 u87 87),(R Z7119 u30 30),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u113 Z2508 113),(R Z7688 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3976⟩,⟨⟨(R u107 Z556 107),Z6494,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u125 125),(R (R Z7295 u16 16) u80 80),(R (R u93 (R Z1515 u77 77) 93) u125 125),(R (R u93 (R Z1515 u77 77) 93) u125 125)⟩,(R u113 Z2714 113),Z4562⟩,⟨⟨Z960,(R Z6847 u64 64),Z960,Z960⟩,⟨Z1873,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1873,Z1873⟩,(R u26 Z2956 26),Z4885⟩⟩,⟨⟨⟨Z164,(R Z5330 u87 87),Z164,Z164⟩,⟨Z1137,Z6990,Z1137,Z1137⟩,⟨(R Z2178 u46 46),Z7574,(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3620⟩,⟨⟨Z356,(R Z5694 u106 106),Z356,Z356⟩,⟨(R u26 Z1317 26),(R (R Z7178 u16 16) u80 80),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u49 Z2525 49),(R Z7738 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4084⟩,⟨⟨Z606,Z6718,Z606,Z606⟩,⟨(R u127 Z1608 127),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u127 Z1608 127),(R u127 Z1608 127)⟩,Z2787,(R Z4680 u106 106)⟩,⟨⟨Z997,(R Z6900 u64 64),Z997,Z997⟩,⟨(R Z1939 u102 102),Z7419,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R (R u62 (R Z3179 u46 46) 62) u64 64),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5037,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1028,(R (R Z6930 u16 16) u80 80),Z1028,Z1028⟩,⟨Z2038,(R Z7452 u64 64),Z2038,Z2038⟩,Z3339⟩,⟨⟨Z191,Z5445,Z191,Z191⟩,⟨Z1165,(R Z7030 u64 64),Z1165,Z1165⟩,⟨(R u107 Z2275 107),(R Z7629 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3762⟩,⟨⟨Z395,Z5982,Z395,Z395⟩,⟨(R Z1409 u123 123),(R Z7226 u64 64),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u113 Z2604 113),(R (R Z7786 u30 30) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4260 u87 87)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R (R (R Z7344 u16 16) u30 30) u80 80),Z1731,Z1731⟩,(R Z2864 u64 64),Z4780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5229 u87 87) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z6947,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z2062 38),(R Z7485 u64 64),(R u38 Z2062 38),(R u38 Z2062 38)⟩,Z3467⟩,⟨⟨(R u78 Z275 78),Z5499,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1215,Z7068,Z1215,Z1215⟩,⟨(R (R Z2456 u46 46) u64 64),Z7667,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3854⟩,⟨⟨(R u78 Z496 78),Z6310,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1447,(R Z7263 u30 30),Z1447,Z1447⟩,⟨(R u124 Z2669 124),(R Z7839 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(R Z4404 u87 87)⟩,⟨⟨Z883,(R Z6809 u30 30),Z883,Z883⟩,⟨Z1837,(R (R (R Z7368 u16 16) u30 30) u80 80),Z1837,Z1837⟩,Z2881,Z4844⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5293,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1122,(R Z6970 u64 64),Z1122,Z1122⟩,⟨(R Z2096 u102 102),Z7552,(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z3543⟩,⟨⟨Z333,(R (R Z5573 u87 87) u106 106),Z333,Z333⟩,⟨Z1253,(R Z7141 u30 30),Z1253,Z1253⟩,⟨(R u113 Z2512 113),(R Z7703 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4010⟩,⟨⟨Z565,(R Z6570 u30 30),Z565,Z565⟩,⟨(R u93 Z1547 93),(R (R Z7299 u16 16) u80 80),(R u93 Z1547 93),(R u93 Z1547 93)⟩,Z2734,Z4570⟩,⟨⟨(R Z983 u87 87),(R Z6853 u30 30),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1880,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1880,Z1880⟩,(R u124 Z3090 124),Z4922⟩⟩,⟨⟨⟨Z172,Z5353,Z172,Z172⟩,⟨Z1143,Z6996,Z1143,Z1143⟩,⟨(R u43 Z2223 43),Z7584,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3652⟩,⟨⟨Z363,Z5756,Z363,Z363⟩,⟨(R u26 Z1327 26),(R (R Z7186 u16 16) u80 80),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u49 Z2532 49),Z7759,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4104⟩,⟨⟨(R Z614 u80 80),Z6724,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u127 Z1617 127),(R (R Z7328 u16 16) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u127 Z2821 127),(R Z4737 u87 87)⟩,⟨⟨Z1001,Z6905,Z1001,Z1001⟩,⟨(R u38 Z1962 38),Z7424,(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R u127 Z3246 127),(R Z4970 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5193,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1033,Z6934,Z1033,Z1033⟩,⟨(R Z2047 u111 111),(R Z7457 u30 30),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3373⟩,⟨⟨(R u1 Z200 1),Z5450,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1202,(R Z7035 u64 64),Z1202,Z1202⟩,⟨(R u45 Z2309 45),(R Z7643 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3773⟩,⟨⟨Z402,(R Z6166 u64 64),Z402,Z402⟩,⟨Z1413,Z7234,Z1413,Z1413⟩,⟨(R u113 Z2617 113),(R Z7791 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4316 u87 87)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R Z6784 u30 30),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R (R Z1778 u102 102) u106 106),(R (R (R Z7352 u16 16) u64 64) u80 80),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,Z2868,Z4795⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5252 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,Z6955,Z1096,Z1096⟩,⟨Z2066,Z7507,Z2066,Z2066⟩,Z3496⟩,⟨⟨(R u78 Z290 78),(R Z5528 u87 87),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1219,Z7079,Z1219,Z1219⟩,⟨(R (R Z2460 u16 16) u64 64),Z7673,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3874⟩,⟨⟨(R u43 Z522 43),Z6342,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 Z1458 124),(R Z7282 u64 64),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2674 124),(R Z7851 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z4488⟩,⟨⟨Z922,Z6823,Z922,Z922⟩,⟨Z1856,(R (R Z7378 u16 16) u80 80),Z1856,Z1856⟩,Z2886,(R Z4862 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5313 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,Z6975,Z1127,Z1127⟩,⟨(R Z2101 u102 102),Z7561,(R Z2101 u102 102),(R Z2101 u102 102)⟩,Z3572⟩,⟨⟨(R Z347 u87 87),Z5667,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1292 93),Z7159,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2516 113),Z7727,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z4028 u106 106)⟩,⟨⟨(R Z587 u16 16),(R (R Z6598 u30 30) u64 64),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R (R Z7303 u16 16) u80 80),Z1572,Z1572⟩,(R u62 (R u38 Z2754 38) 62),Z4596⟩,⟨⟨(R Z988 u87 87),Z6879,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1886,Z7406,Z1886,Z1886⟩,(R u124 Z3096 124),Z4940⟩⟩,⟨⟨⟨Z176,Z5377,Z176,Z176⟩,⟨Z1147,(R Z7002 u30 30),Z1147,Z1147⟩,⟨(R u107 Z2234 107),Z7592,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3680⟩,⟨⟨Z372,(R Z5774 u106 106),Z372,Z372⟩,⟨Z1362,Z7191,Z1362,Z1362⟩,⟨(R u113 Z2552 113),(R Z7769 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4214⟩,⟨⟨(R u45 Z631 45),Z6733,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z7332 u16 16) u80 80),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z2840,Z4744⟩,⟨⟨Z1005,Z6915,Z1005,Z1005⟩,⟨(R (R u38 Z1969 38) u46 46),Z7432,(R (R u38 Z1969 38) u46 46),(R (R u38 Z1969 38) u46 46)⟩,(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),Z4992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5012,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R (R Z6921 u16 16) u80 80),Z1016,Z1016⟩,⟨Z2020,Z7440,Z2020,Z2020⟩,(R u124 Z3308 124)⟩,⟨⟨Z183,(R Z5404 u106 106),Z183,Z183⟩,⟨Z1154,(R (R Z7008 u30 30) u64 64),Z1154,Z1154⟩,⟨(R u43 Z2244 43),(R Z7600 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3712⟩,⟨⟨Z382,Z5798,Z382,Z382⟩,⟨Z1388,(R Z7201 u64 64),Z1388,Z1388⟩,⟨(R u113 Z2557 113),(R Z7777 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4232 u106 106)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z6766 u16 16) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1664,(R (R Z7337 u16 16) u80 80),Z1664,Z1664⟩,Z2847,Z4769⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5210,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1039,Z6940,Z1039,Z1039⟩,⟨(R u38 Z2052 38),Z7470,(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z3399⟩,⟨⟨(R u65 Z233 65),Z5469,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1208,(R (R Z7055 u16 16) u80 80),Z1208,Z1208⟩,⟨(R u109 Z2322 109),(R Z7654 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3818⟩,⟨⟨(R u65 Z440 65),(R (R Z6250 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,Z7244,Z1419,Z1419⟩,⟨(R Z2652 u60 60),(R Z7822 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4352⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6792 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1784,Z1784⟩,Z2874,(R Z4814 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5271 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z6962 u30 30),Z1105,Z1105⟩,⟨Z2082,Z7527,Z2082,Z2082⟩,Z3506⟩,⟨⟨Z310,(R Z5547 u87 87),Z310,Z310⟩,⟨Z1240,(R Z7094 u64 64),Z1240,Z1240⟩,⟨(R u49 Z2505 49),Z7682,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3879⟩,⟨⟨(R u107 Z548 107),Z6474,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1497 93),(R Z7292 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2694 49),Z4500⟩,⟨⟨(R Z934 u90 90),(R Z6839 u30 30),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1864,(R (R Z7388 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2928 113),Z4872⟩⟩,⟨⟨⟨Z159,(R Z5321 u106 106),Z159,Z159⟩,⟨Z1134,(R Z6981 u64 64),Z1134,Z1134⟩,⟨Z2175,(R Z7569 u30 30),Z2175,Z2175⟩,Z3617⟩,⟨⟨(R Z352 u87 87),(R Z5687 u106 106),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1311 26),(R (R Z7175 u16 16) u80 80),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2522,(R Z7734 u30 30),Z2522,Z2522⟩,(R Z4068 u87 87)⟩,⟨⟨Z594,(R (R Z6715 u16 16) u80 80),Z594,Z594⟩,⟨(R u93 Z1601 93),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R (R Z2784 u102 102) u126 126),Z4654⟩,⟨⟨Z993,Z6887,Z993,Z993⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7413,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u124 (R Z3101 u123 123) 124),Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z6926 u16 16) u80 80),Z1023,Z1023⟩,⟨Z2028,Z7448,Z2028,Z2028⟩,Z3322⟩,⟨⟨Z187,(R Z5426 u87 87),Z187,Z187⟩,⟨Z1160,Z7023,Z1160,Z1160⟩,⟨(R u43 Z2251 43),Z7614,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3759⟩,⟨⟨Z389,Z5843,Z389,Z389⟩,⟨Z1394,Z7217,Z1394,Z1394⟩,⟨(R u49 Z2579 49),(R Z7783 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4240⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z6773 u16 16) u80 80),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7341 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2859,Z4775⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5218,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z6944,Z1046,Z1046⟩,⟨Z2058,Z7479,Z2058,Z2058⟩,Z3460⟩,⟨⟨(R u38 Z251 38),Z5489,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1212,(R (R Z7064 u16 16) u80 80),Z1212,Z1212⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7658 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3830⟩,⟨⟨(R u26 Z469 26),(R (R Z6286 u16 16) u80 80),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1427 26),Z7253,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u124 Z2663 124),(R Z7831 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,(R Z4388 u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6805 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2878,Z4839⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5280,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z6966,Z1114,Z1114⟩,⟨Z2093,(R Z7536 u30 30),Z2093,Z2093⟩,Z3528⟩,⟨⟨Z328,(R Z5555 u87 87),Z328,Z328⟩,⟨(R Z1249 u87 87),(R Z7128 u30 30),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u113 Z2509 113),Z7693,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3984⟩,⟨⟨(R u107 Z557 107),Z6526,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u125 125),(R (R Z7296 u16 16) u80 80),(R (R u93 (R Z1516 u77 77) 93) u125 125),(R (R u93 (R Z1516 u77 77) 93) u125 125)⟩,(R u113 Z2719 113),Z4564⟩,⟨⟨Z970,(R Z6849 u30 30),Z970,Z970⟩,⟨Z1874,(R (R Z7392 u16 16) u80 80),Z1874,Z1874⟩,(R u62 (R u26 Z2965 26) 62),(R Z4889 u106 106)⟩⟩,⟨⟨⟨Z165,(R Z5331 u87 87),Z165,Z165⟩,⟨Z1139,(R Z6992 u30 30),Z1139,Z1139⟩,⟨(R Z2180 u46 46),Z7576,(R Z2180 u46 46),(R Z2180 u46 46)⟩,Z3632⟩,⟨⟨Z357,Z5698,Z357,Z357⟩,⟨(R u26 Z1321 26),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u49 Z2526 49),(R Z7739 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4088⟩,⟨⟨Z607,Z6719,Z607,Z607⟩,⟨(R u93 Z1610 93),(R (R Z7320 u16 16) u80 80),(R u93 Z1610 93),(R u93 Z1610 93)⟩,Z2797,Z4694⟩,⟨⟨Z998,(R (R Z6901 u16 16) u80 80),Z998,Z998⟩,⟨(R u38 Z1955 38),Z7421,(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64),Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5042 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1029,Z1029⟩,⟨(R Z2043 u111 111),(R Z7453 u30 30),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3351⟩,⟨⟨Z192,Z5447,Z192,Z192⟩,⟨Z1167,Z7031,Z1167,Z1167⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7633,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3763⟩,⟨⟨Z398,Z6010,Z398,Z398⟩,⟨(R Z1410 u123 123),Z7227,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u113 Z2605 113),(R Z7787 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4274⟩,⟨⟨(R Z748 u16 16),Z6779,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u38 Z1742 38),(R (R Z7346 u16 16) u80 80),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R Z2865 u64 64),Z4789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5230 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z6949,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z2063 38),(R Z7488 u64 64),(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z3488⟩,⟨⟨(R u78 Z281 78),(R Z5523 u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1216,(R Z7073 u30 30),Z1216,Z1216⟩,⟨(R (R Z2457 u16 16) u46 46),Z7668,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3861⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z6314 u30 30),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u124 Z1448 124),Z7274,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2671 124),(R Z7847 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(R Z4406 u87 87)⟩,⟨⟨(R u26 Z894 26),Z6819,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1849,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z1849,Z1849⟩,Z2882,Z4845⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5298 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1124,Z6971,Z1124,Z1124⟩,⟨(R Z2097 u102 102),Z7553,(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z3545⟩,⟨⟨Z335,(R Z5577 u87 87),Z335,Z335⟩,⟨Z1254,(R Z7143 u30 30),Z1254,Z1254⟩,⟨(R u113 Z2513 113),(R (R Z7704 u30 30) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4012⟩,⟨⟨Z573,(R Z6578 u30 30),Z573,Z573⟩,⟨(R u93 (R u78 Z1548 78) 93),(R (R Z7300 u16 16) u80 80),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,(R u62 (R u38 Z2748 38) 62),Z4572⟩,⟨⟨(R Z984 u87 87),(R (R Z6855 u30 30) u64 64),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1882,Z7399,Z1882,Z1882⟩,(R u124 Z3091 124),Z4928⟩⟩,⟨⟨⟨Z173,Z5358,Z173,Z173⟩,⟨Z1144,Z6997,Z1144,Z1144⟩,⟨(R u107 Z2228 107),Z7586,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3654⟩,⟨⟨Z365,Z5757,Z365,Z365⟩,⟨(R (R u26 Z1330 26) u30 30),(R (R (R Z7187 u16 16) u64 64) u80 80),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u113 Z2549 113),(R Z7762 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4108⟩,⟨⟨Z615,Z6726,Z615,Z615⟩,⟨Z1625,(R (R Z7329 u16 16) u80 80),Z1625,Z1625⟩,(R u127 Z2827 127),Z4739⟩,⟨⟨Z1002,Z6906,Z1002,Z1002⟩,⟨(R (R u38 Z1964 38) u46 46),(R Z7425 u30 30),(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127),(R (R Z4973 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5199,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z6935,Z1034,Z1034⟩,⟨(R Z2048 u111 111),(R Z7458 u30 30),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3375⟩,⟨⟨(R u65 Z221 65),Z5464,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,(R Z7044 u30 30),Z1203,Z1203⟩,⟨(R u45 Z2310 45),Z7647,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3793⟩,⟨⟨(R Z403 u80 80),(R (R Z6170 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u26 Z1414 26),Z7236,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2628,(R Z7792 u30 30),Z2628,Z2628⟩,Z4336⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z6786,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R (R Z7353 u16 16) u30 30) u80 80),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,Z2869,Z4801⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5253,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,(R Z6958 u64 64),Z1098,Z1098⟩,⟨Z2067,Z7508,Z2067,Z2067⟩,Z3498⟩,⟨⟨(R Z296 u102 102),(R Z5542 u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1220,(R Z7081 u64 64),Z1220,Z1220⟩,⟨(R (R Z2483 u80 80) u111 111),Z7674,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3875⟩,⟨⟨(R u43 Z531 43),(R Z6346 u64 64),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u124 Z1459 124),Z7283,(R u124 Z1459 124),(R u124 Z1459 124)⟩,Z2677,(R Z4492 u106 106)⟩,⟨⟨(R Z930 u90 90),Z6824,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1859,(R (R Z7379 u16 16) u80 80),Z1859,Z1859⟩,Z2887,Z4863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5315,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,Z6977,Z1128,Z1128⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7562,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3613⟩,⟨⟨Z348,Z5668,Z348,Z348⟩,⟨(R u93 Z1293 93),Z7164,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2517 113),Z7728,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4030⟩,⟨⟨(R Z588 u16 16),Z6674,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1577,(R (R Z7304 u16 16) u80 80),Z1577,Z1577⟩,Z2773,(R Z4600 u106 106)⟩,⟨⟨Z989,(R Z6880 u64 64),Z989,Z989⟩,⟨Z1887,Z7407,Z1887,Z1887⟩,(R u124 Z3097 124),Z4942⟩⟩,⟨⟨⟨Z177,Z5378,Z177,Z177⟩,⟨Z1149,(R Z7003 u30 30),Z1149,Z1149⟩,⟨(R u107 Z2239 107),Z7593,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3684⟩,⟨⟨(R Z375 u16 16),(R Z5775 u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1365,Z7192,Z1365,Z1365⟩,⟨(R u113 Z2553 113),(R Z7770 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4216⟩,⟨⟨(R u78 Z714 78),(R Z6739 u30 30),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7333 u16 16) u80 80),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z2841,(R Z4745 u106 106)⟩,⟨⟨Z1006,(R Z6916 u64 64),Z1006,Z1006⟩,⟨Z1996,(R Z7433 u64 64),Z1996,Z1996⟩,(R u127 (R u124 Z3295 124) 127),Z4993⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20827 ok20827)
