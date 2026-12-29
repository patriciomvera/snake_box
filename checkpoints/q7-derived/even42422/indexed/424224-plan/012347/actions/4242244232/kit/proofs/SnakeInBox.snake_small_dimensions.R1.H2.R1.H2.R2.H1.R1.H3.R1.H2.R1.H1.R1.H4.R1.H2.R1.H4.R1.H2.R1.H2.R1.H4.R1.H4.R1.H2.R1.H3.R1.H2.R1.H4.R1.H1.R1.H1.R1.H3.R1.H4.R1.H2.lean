import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s24975 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 12074000) (lf 3589) (lf 3589)) (node (lf 48588453) (lf 14181197181998) (lf 48588453) (lf 48588453)) (node (lf 47643) (lf 16386432490600) (lf 47643) (lf 47643)) (lf 64113)) (node (node (lf 19682827) (lf 17350626701328) (lf 19682827) (lf 19682827)) (node (lf 42445339180) (lf 8458294947518536) (lf 42445339180) (lf 42445339180)) (node (lf 62771943) (lf 8317823746088968) (lf 62771943) (lf 62771943)) (lf 210231)) (node (node (lf 85667) (lf 32241635358) (lf 85667) (lf 85667)) (node (lf 29180138121) (lf 16385201724424) (lf 29180138121) (lf 29180138121)) (node (lf 34019318445) (lf 8315628480913444) (lf 34019318445) (lf 34019318445)) (lf 199555)) (node (node (lf 14645746219) (lf 14183076237352) (lf 14645746219) (lf 14645746219)) (node (lf 15187874321) (lf 28364535850) (lf 15187874321) (lf 15187874321)) (node (lf 13097123769010260) (lf 8316179847344176) (lf 13097123769010260) (lf 13097123769010260)) (lf 26217594924))) (node (node (node (lf 83595) (lf 33317474320) (lf 83595) (lf 83595)) (node (lf 25684176551) (lf 17344989535278) (lf 25684176551) (lf 25684176551)) (node (lf 114383) (lf 11288263542792) (lf 114383) (lf 114383)) (lf 207763)) (node (node (lf 10611335695) (lf 33855393816) (lf 10611335695) (lf 10611335695)) (node (lf 97969) (lf 8880645391555660) (lf 97969) (lf 97969)) (node (lf 33483510503) (lf 6485625849009166) (lf 33483510503) (lf 33483510503)) (lf 202053)) (node (node (lf 5299825134215644166) (lf 33855396894) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 105037) (lf 29974088724) (lf 105037) (lf 105037)) (node (lf 32275027150) (lf 8319476771639332) (lf 32275027150) (lf 32275027150)) (lf 26221245456)) (node (node (lf 6589011495) (lf 17070915889192) (lf 6589011495) (lf 6589011495)) (node (lf 124627) (lf 14524551819312) (lf 124627) (lf 124627)) (node (lf 31780407) (lf 14318368225336) (lf 31780407) (lf 31780407)) (lf 14182433463354))) (node (node (node (lf 51726981) (lf 24452819984) (lf 51726981) (lf 51726981)) (node (lf 16255315481) (lf 14043226085430) (lf 16255315481) (lf 16255315481)) (node (lf 124651) (lf 6485625043702792) (lf 124651) (lf 124651)) (lf 211225)) (node (node (lf 18702447682062) (lf 14181197181976) (lf 18702447682062) (lf 18702447682062)) (node (lf 30791801541) (lf 8882982122217550) (lf 30791801541) (lf 30791801541)) (node (lf 28087851) (lf 16236883769358) (lf 28087851) (lf 28087851)) (lf 210267)) (node (node (lf 7661178377) (lf 17344989535262) (lf 7661178377) (lf 7661178377)) (node (lf 11759150178276366) (lf 15348377084964) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 29678129) (lf 16240104994854) (lf 29678129) (lf 29678129)) (lf 27700010008)) (node (node (lf 8468057615) (lf 8738254339730476) (lf 8468057615) (lf 8468057615)) (node (lf 60951) (lf 28368205880) (lf 60951) (lf 60951)) (node (lf 33481405113) (lf 16383181627452) (lf 33481405113) (lf 33481405113)) (lf 27431583820))) (node (node (node (lf 70153) (lf 16520084232208) (lf 70153) (lf 70153)) (node (lf 8471209515) (lf 14043762956346) (lf 8471209515) (lf 8471209515)) (node (lf 30722597) (lf 7331012052807688) (lf 30722597) (lf 30722597)) (lf 197927)) (node (node (lf 48049799) (lf 17344989535256) (lf 48049799) (lf 48049799)) (node (lf 10890807817) (lf 15346759126024) (lf 10890807817) (lf 10890807817)) (node (lf 6561189211801688108) (lf 6696460157996068) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 199021)) (node (node (lf 5372024291182269986) (lf 24979725352) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 15187877453) (lf 15348109172774) (lf 15187877453) (lf 15187877453)) (node (lf 16593399697584) (lf 8386547786739754) (lf 16593399697584) (lf 16593399697584)) (lf 33865660446)) (node (node (lf 10703752285149200) (lf 8880641096588332) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 8670640303869078) (lf 31733897276) (lf 8670640303869078) (lf 8670640303869078)) (lf 129661) (lf 33865660512)))) (node (node (node (node (lf 9739) (lf 25181200) (lf 9739) (lf 9739)) (node (lf 48325796) (lf 14045636759598) (lf 48325796) (lf 48325796)) (node (lf 12182188888462362) (lf 5780013451320328) (lf 12182188888462362) (lf 12182188888462362)) (lf 57953)) (node (node (lf 44899979) (lf 27669314584) (lf 44899979) (lf 44899979)) (node (lf 16545335) (lf 8458432386473032) (lf 16545335) (lf 16545335)) (node (lf 64872167) (lf 8601222870259720) (lf 64872167) (lf 64872167)) (lf 201017)) (node (node (lf 10276865685341188) (lf 12530044393502) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 7614145052117128) (lf 15347297571854) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8882779749193900) (lf 8175440747327524) (lf 8882779749193900) (lf 8882779749193900)) (lf 211867)) (node (node (lf 14645746213) (lf 17344184225832) (lf 14645746213) (lf 14645746213)) (node (lf 32401366733) (lf 14526160865322) (lf 32401366733) (lf 32401366733)) (node (lf 64349909) (lf 15966568216624) (lf 64349909) (lf 64349909)) (lf 27431573550))) (node (node (node (lf 68101) (lf 16515789248528) (lf 68101) (lf 68101)) (node (lf 25683650199) (lf 32241664046) (lf 25683650199) (lf 25683650199)) (node (lf 54887) (lf 8314800089090056) (lf 54887) (lf 54887)) (lf 201993)) (node (node (lf 37557382) (lf 14591636559896) (lf 37557382) (lf 37557382)) (node (lf 101059) (lf 8881057708419148) (lf 101059) (lf 101059)) (node (lf 32407669449) (lf 6486038165872654) (lf 32407669449) (lf 32407669449)) (lf 214345)) (node (node (lf 24471487622) (lf 17341768297502) (lf 24471487622) (lf 24471487622)) (node (lf 54893259) (lf 55343124) (lf 54893259) (lf 54893259)) (node (lf 15195757161) (lf 6486041387098150) (lf 15195757161) (lf 15195757161)) (lf 28496930832)) (node (node (lf 8468586023) (lf 33855422504) (lf 8468586023) (lf 8468586023)) (node (lf 15725791765) (lf 14525357128752) (lf 15725791765) (lf 15725791765)) (node (lf 65400503) (lf 16792278825016) (lf 65400503) (lf 65400503)) (lf 17067437518906))) (node (node (node (lf 10231303) (lf 24989692944) (lf 10231303) (lf 10231303)) (node (lf 10985778093510680) (lf 8881054755629110) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 124579) (lf 8315212405953544) (lf 124579) (lf 124579)) (lf 210207)) (node (node (lf 13380115) (lf 17067426214936) (lf 13380115) (lf 13380115)) (node (lf 8036632260609156) (lf 17345794850900) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62248619) (lf 7331837491841038) (lf 62248619) (lf 62248619)) (lf 213345)) (node (node (lf 6587435529) (lf 33317503006) (lf 6587435529) (lf 6587435529)) (node (lf 28105873039) (lf 29973575716) (lf 28105873039) (lf 28105873039)) (node (lf 15194169905) (lf 6486041923969066) (lf 15194169905) (lf 15194169905)) (lf 33328787480)) (node (node (lf 5444222897855681550) (lf 8738529217639468) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 111303) (lf 15972897443896) (lf 111303) (lf 111303)) (node (lf 8777846451450040) (lf 16386939738172) (lf 8777846451450040) (lf 8777846451450040)) (lf 17070130262094))) (node (node (node (lf 9808654857) (lf 16520352668688) (lf 9808654857) (lf 9808654857)) (node (lf 33738815155) (lf 14593518774330) (lf 33738815155) (lf 33738815155)) (node (lf 61196997) (lf 13487288907784) (lf 61196997) (lf 61196997)) (lf 208167)) (node (node (lf 9857679021583368) (lf 32241664024) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 5912387943877872648) (lf 15348101308424) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 34020383467) (lf 6204153822991396) (lf 34020383467) (lf 34020383467)) (lf 209261)) (node (node (lf 31590275755) (lf 28476202024) (lf 31590275755) (lf 31590275755)) (node (lf 10892382737) (lf 15349988228134) (lf 10892382737) (lf 10892382737)) (node (lf 124531) (lf 14316489177130) (lf 124531) (lf 124531)) (lf 42753064)) (node (node (lf 63005356) (lf 8881053413451820) (lf 63005356) (lf 63005356)) (node (lf 31765077) (lf 32807643196) (lf 31765077) (lf 31765077)) (lf 32823869) (lf 17349571573872)))) (node (node (node (node (lf 75397) (lf 24441802768) (lf 75397) (lf 75397)) (node (lf 64057508) (lf 17344184225838) (lf 64057508) (lf 64057508)) (node (lf 128723) (lf 7328125834763272) (lf 128723) (lf 128723)) (lf 31777377)) (node (node (lf 105099) (lf 12079128) (lf 105099) (lf 105099)) (node (lf 8470158879) (lf 8881057171548232) (lf 8470158879) (lf 8470158879)) (node (lf 8671741968485542) (lf 11289068849166) (lf 8671741968485542) (lf 8671741968485542)) (lf 198973)) (node (node (lf 10280714512909316) (lf 17065547159582) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8177645701662856) (lf 29967808526) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29679151) (lf 13491047004196) (lf 29679151) (lf 29679151)) (lf 201089)) (node (node (lf 45438629) (lf 17069842143272) (lf 45438629) (lf 45438629)) (node (lf 28105611464) (lf 15971283161130) (lf 28105611464) (lf 28105611464)) (node (lf 33484557013) (lf 8316592164207664) (lf 33484557013) (lf 33484557013)) (lf 32263430190))) (node (node (node (lf 9710085) (lf 24979725328) (lf 9710085) (lf 9710085)) (node (lf 33201942183) (lf 17349552955438) (lf 33201942183) (lf 33201942183)) (node (lf 120549) (lf 6485350165793800) (lf 120549) (lf 120549)) (lf 211217)) (node (node (lf 54075014) (lf 17340426115096) (lf 54075014) (lf 54075014)) (node (lf 11428729413) (lf 8742244364378188) (lf 11428729413) (lf 11428729413)) (node (lf 16524007557320) (lf 8597100506931214) (lf 16524007557320) (lf 16524007557320)) (lf 210255)) (node (node (lf 15829951136902) (lf 26868748318) (lf 15829951136902) (lf 15829951136902)) (node (lf 62235341) (lf 31197024276) (lf 62235341) (lf 62235341)) (node (lf 29679209) (lf 12254362756134) (lf 29679209) (lf 29679209)) (lf 32263430160)) (node (node (lf 14914708015) (lf 12530044394540) (lf 14914708015) (lf 14914708015)) (node (lf 29046973636) (lf 15972895346736) (lf 29046973636) (lf 29046973636)) (node (lf 31779433) (lf 16243326221372) (lf 31779433) (lf 31779433)) (lf 26894712904))) (node (node (node (lf 43848327) (lf 14183076237328) (lf 43848327) (lf 43848327)) (node (lf 65368759) (lf 8742241411588150) (lf 65368759) (lf 65368759)) (node (lf 28627557) (lf 6908249828777992) (lf 28627557) (lf 28627557)) (lf 218399)) (node (node (lf 9716662359303172) (lf 17069305270296) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 54366919) (lf 17074673999968) (lf 54366919) (lf 54366919)) (node (lf 65918635) (lf 23638073364) (lf 65918635) (lf 65918635)) (lf 220075)) (node (node (lf 14103628297) (lf 17350626701342) (lf 14103628297) (lf 14103628297)) (node (lf 8389164252632262) (lf 15352403632164) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409244369) (lf 8174891796815914) (lf 32409244369) (lf 32409244369)) (lf 26221245470)) (node (node (lf 6589012497) (lf 8458016311513132) (lf 6589012497) (lf 6589012497)) (node (lf 126675) (lf 29980392508) (lf 126675) (lf 126675)) (lf 64123) (lf 16521179750484))) (node (node (node (lf 35982468) (lf 16521157978128) (lf 35982468) (lf 35982468)) (node (lf 33604335282) (lf 16517668323386) (lf 33604335282) (lf 33604335282)) (node (lf 62245541) (lf 16373517940744) (lf 62245541) (lf 62245541)) (lf 204075)) (node (node (lf 19662099985422) (lf 17349552955416) (lf 19662099985422) (lf 19662099985422)) (node (lf 28104298121) (lf 29966235656) (lf 28104298121) (lf 28104298121)) (node (lf 34019333805) (lf 7330053738222628) (lf 34019333805) (lf 34019333805)) (lf 218023)) (node (node (lf 8245948021818506) (lf 33855396904) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 13040392777) (lf 16247770634278) (lf 13040392777) (lf 13040392777)) (node (lf 64349875) (lf 16790399776810) (lf 64349875) (lf 64349875)) (lf 32255041576)) (node (node (lf 10774259140674578) (lf 8742240069410860) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 25473561) (lf 16247776925758) (lf 25473561) (lf 25473561)) (lf 66450676) (lf 12070928)))) (node (node (node (node (lf 75399) (lf 27669319696) (lf 75399) (lf 75399)) (node (lf 5588619561984091158) (lf 17344721098798) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25475661) (lf 5851894024521736) (lf 25475661) (lf 25475661)) (lf 201607)) (node (node (lf 27425576068) (lf 28476198936) (lf 27425576068) (lf 27425576068)) (node (lf 50165431) (lf 8882981316911176) (lf 50165431) (lf 50165431)) (node (lf 6489131342348980264) (lf 5992769758186510) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 208189)) (node (node (lf 85543) (lf 27669322782) (lf 85543) (lf 85543)) (node (lf 61709003) (lf 15972886433806) (lf 61709003) (lf 61709003)) (node (lf 32409243343) (lf 16377276037156) (lf 32409243343) (lf 32409243343)) (lf 23128201232)) (node (node (lf 31856089765) (lf 16520352668712) (lf 31856089765) (lf 31856089765)) (node (lf 32267147464) (lf 16383600024618) (lf 32267147464) (lf 32267147464)) (node (lf 66448085) (lf 8601228238968880) (lf 66448085) (lf 66448085)) (lf 24470405174))) (node (node (node (lf 43324037) (lf 25189392) (lf 43324037) (lf 43324037)) (node (lf 8668024526163094) (lf 8879268049220662) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 120551) (lf 8174200038640648) (lf 120551) (lf 120551)) (lf 202005)) (node (node (lf 10884489743) (lf 33855396888) (lf 10884489743) (lf 10884489743)) (node (lf 28642218693) (lf 8881057976854606) (lf 28642218693) (lf 28642218693)) (node (lf 120427) (lf 13075775780878) (lf 120427) (lf 120427)) (lf 211285)) (node (node (lf 14103629349) (lf 27405621278) (lf 14103629349) (lf 14103629349)) (node (lf 10892383815) (lf 14522669618212) (lf 10892383815) (lf 10892383815)) (node (lf 15195742769) (lf 13078997006374) (lf 15195742769) (lf 15195742769)) (lf 33874049040)) (node (node (lf 14910510631) (lf 17065547160620) (lf 14910510631) (lf 14910510631)) (node (lf 45591) (lf 16797529073712) (lf 45591) (lf 45591)) (node (lf 33485089513) (lf 16244131530812) (lf 33485089513) (lf 33485089513)) (lf 14183643782220))) (node (node (node (lf 52240007) (lf 17069305270288) (lf 52240007) (lf 52240007)) (node (lf 8471737899) (lf 8458018190561338) (lf 8471737899) (lf 8471737899)) (node (lf 30726757) (lf 8597099701624840) (lf 30726757) (lf 30726757)) (lf 202021)) (node (node (lf 8139287) (lf 16520084232216) (lf 8139287) (lf 8139287)) (node (lf 54365831) (lf 15343537888264) (lf 54365831) (lf 54365831)) (node (lf 15195216429) (lf 5992772710976548) (lf 15195216429) (lf 15195216429)) (lf 202089)) (node (node (lf 14107824649) (lf 16515789248552) (lf 14107824649) (lf 14107824649)) (node (lf 8389164117101710) (lf 16383598451748) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32408720049) (lf 12667216490538) (lf 32408720049) (lf 32408720049)) (lf 28505319454)) (node (node (lf 15179469329) (lf 8739766168229932) (lf 15179469329) (lf 15179469329)) (node (lf 114327) (lf 29985120316) (lf 114327) (lf 114327)) (lf 66451131) (lf 17345813477460))) (node (node (node (lf 52499076) (lf 33317502992) (lf 52499076) (lf 52499076)) (node (lf 42428822572) (lf 8882979437862970) (lf 42428822572) (lf 42428822572)) (node (lf 118375) (lf 8316586795498504) (lf 118375) (lf 118375)) (lf 201009)) (node (node (lf 20003) (lf 24979722270) (lf 20003) (lf 20003)) (node (lf 31329718981) (lf 15352396292104) (lf 31329718981) (lf 31329718981)) (node (lf 34020383437) (lf 12116655366180) (lf 34020383437) (lf 34020383437)) (lf 205173)) (node (node (lf 8200149547) (lf 14181197181992) (lf 8200149547) (lf 8200149547)) (node (lf 13040392721) (lf 15348110221354) (lf 13040392721) (lf 13040392721)) (node (lf 125557) (lf 8601227433662506) (lf 125557) (lf 125557)) (lf 23128202284)) (node (node (lf 63794867) (lf 14180660309038) (lf 63794867) (lf 63794867)) (node (lf 65385161) (lf 16246167885892) (lf 65385161) (lf 65385161)) (lf 61039) (lf 32241627152))))) (node (node (node (node (node (lf 5637) (lf 24441797648) (lf 5637) (lf 5637)) (node (lf 64320179) (lf 24989692974) (lf 64320179) (lf 64320179)) (node (lf 42571) (lf 16386969361516) (lf 42571) (lf 42571)) (lf 64097)) (node (node (lf 73355) (lf 10501144) (lf 73355) (lf 73355)) (node (lf 97855) (lf 8739769926326344) (lf 97855) (lf 97855)) (node (lf 64869095) (lf 8388192490790920) (lf 64869095) (lf 64869095)) (lf 213303)) (node (node (lf 87715) (lf 33317474334) (lf 87715) (lf 87715)) (node (lf 31327621769) (lf 15346492262414) (lf 31327621769) (lf 31327621769)) (node (lf 8882986311862444) (lf 8385997225615396) (lf 8882986311862444) (lf 8882986311862444)) (lf 201607)) (node (node (lf 8200149541) (lf 14595394670632) (lf 8200149541) (lf 8200149541)) (node (lf 15192072721) (lf 29975148586) (lf 15192072721) (lf 15192072721)) (node (lf 34022484723) (lf 13080339183664) (lf 34022484723) (lf 34022484723)) (lf 17065558470700))) (node (node (node (lf 99979) (lf 33855393808) (lf 99979) (lf 99979)) (node (lf 24878337687) (lf 28479367214) (lf 24878337687) (lf 24878337687)) (node (lf 24202299093072) (lf 6696318960945160) (lf 24202299093072) (lf 24202299093072)) (lf 209815)) (node (node (lf 10615529999) (lf 23097530392) (lf 10615529999) (lf 10615529999)) (node (lf 94897) (lf 14595934693452) (lf 94897) (lf 94897)) (node (lf 32407670473) (lf 11701385712654) (lf 32407670473) (lf 32407670473)) (lf 204101)) (node (node (lf 5299825683971458054) (lf 12806265531422) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14651005509) (lf 28364526612) (lf 14651005509) (lf 14651005509)) (node (lf 32275025102) (lf 8389845516341284) (lf 32275025102) (lf 32275025102)) (lf 26894700560)) (node (node (lf 8468586027) (lf 17345794844712) (lf 8468586027) (lf 8468586027)) (node (lf 108179) (lf 15349185540144) (lf 108179) (lf 108179)) (node (lf 60983) (lf 15967641958456) (lf 60983) (lf 60983)) (lf 14594750326842))) (node (node (node (lf 69127) (lf 16517131430928) (lf 69127) (lf 69127)) (node (lf 16255308313) (lf 8458292531599414) (lf 16255308313) (lf 16255308313)) (node (lf 120515) (lf 11700580406280) (lf 120515) (lf 120515)) (lf 213273)) (node (node (lf 9575653213215752) (lf 14593515615256) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8036632798268098) (lf 8883531878035534) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62773995) (lf 16374323247118) (lf 62773995) (lf 62773995)) (lf 212315)) (node (node (lf 14107824679) (lf 28479367198) (lf 14107824679) (lf 14107824679)) (node (lf 11759150178274318) (lf 14524548673572) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 15195218481) (lf 16377544472614) (lf 15195218481) (lf 15195218481)) (lf 42778648)) (node (node (lf 14914706983) (lf 8878991829134380) (lf 14914706983) (lf 14914706983)) (node (lf 12041175985327126) (lf 29978818616) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 17144231350488) (lf 16248963387452) (lf 17144231350488) (lf 17144231350488)) (lf 17069861826636))) (node (node (node (lf 5509489161) (lf 17069842143248) (lf 5509489161) (lf 5509489161)) (node (lf 5660817894048293914) (lf 8458430507424826) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 26511909) (lf 8175436989231112) (lf 26511909) (lf 26511909)) (lf 200999)) (node (node (lf 24467285126) (lf 28479367192) (lf 24467285126) (lf 24467285126)) (node (lf 14112033289) (lf 14522662278152) (lf 14112033289) (lf 14112033289)) (node (lf 6561611630829410348) (lf 8174203796737060) (lf 6561611630829410348) (lf 6561611630829410348)) (lf 200045)) (node (node (lf 5372023466279846922) (lf 26862443560) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 10892384785) (lf 15349182918694) (lf 10892384785) (lf 10892384785)) (node (lf 16593399685296) (lf 8597654020845610) (lf 16593399685296) (lf 16593399685296)) (lf 33874049054)) (node (node (lf 10703752285147152) (lf 14591639726124) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 111193) (lf 31999188028) (lf 111193) (lf 111193)) (lf 32831037) (lf 33874049120)))) (node (node (node (node (lf 4650039322884967428) (lf 33317469200) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 32797451428) (lf 14183076237358) (lf 32797451428) (lf 32797451428)) (node (lf 114379) (lf 5991119685426184) (lf 114379) (lf 114379)) (lf 32830065)) (node (node (lf 53288587) (lf 25181208) (lf 53288587) (lf 53288587)) (node (lf 8471207455) (lf 8739907365280840) (lf 8471207455) (lf 8471207455)) (node (lf 62770855) (lf 12113699416078) (lf 62770855) (lf 62770855)) (lf 202041)) (node (node (lf 10280714513697314) (lf 12804923349022) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8177095005538440) (lf 15348102881294) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8882986310277292) (lf 8316178236731428) (lf 8882986310277292) (lf 8882986310277292)) (lf 217471)) (node (node (lf 23801976485) (lf 14595931543592) (lf 23801976485) (lf 23801976485)) (node (lf 32401366729) (lf 15350794586154) (lf 32401366729) (lf 32401366729)) (node (lf 34022484709) (lf 16241447172144) (lf 34022484709) (lf 34022484709)) (lf 28505319470))) (node (node (node (lf 5509637) (lf 17065547159568) (lf 5509637) (lf 5509637)) (node (lf 33201942195) (lf 33317503022) (lf 33201942195) (lf 33201942195)) (node (lf 58983) (lf 8385168833792008) (lf 58983) (lf 58983)) (lf 206089)) (node (node (lf 27686409350) (lf 23110637592) (lf 27686409350) (lf 27686409350)) (node (lf 102083) (lf 16520084242508) (lf 102083) (lf 102083)) (node (lf 33481411273) (lf 12113702576142) (lf 33481411273) (lf 33481411273)) (lf 211277)) (node (node (lf 30917873314) (lf 24989692958) (lf 30917873314) (lf 30917873314)) (node (lf 53843653) (lf 29980392468) (lf 53843653) (lf 53843653)) (node (lf 29679213) (lf 12116923801638) (lf 29679213) (lf 29679213)) (lf 28505319440)) (node (node (lf 6589009423) (lf 17074673999912) (lf 6589009423) (lf 6589009423)) (node (lf 6128983214411523140) (lf 15349990849584) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64874167) (lf 8319479455993912) (lf 64874167) (lf 64874167)) (lf 17068651507770))) (node (node (node (lf 10235399) (lf 17067426214928) (lf 10235399) (lf 10235399)) (node (lf 21456597831704) (lf 16517131452470) (lf 21456597831704) (lf 21456597831704)) (node (lf 100003) (lf 8385581150655496) (lf 100003) (lf 100003)) (lf 213279)) (node (node (lf 47001235) (lf 17342305170456) (lf 47001235) (lf 47001235)) (node (lf 8036632797480068) (lf 8742245438120020) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65920747) (lf 8388193296097294) (lf 65920747) (lf 65920747)) (lf 215393)) (node (node (lf 14105727525) (lf 33855422494) (lf 14105727525) (lf 14105727525)) (node (lf 32132931215) (lf 14525353983012) (lf 32132931215) (lf 32132931215)) (node (lf 32409246441) (lf 12117460672554) (lf 32409246441) (lf 32409246441)) (lf 33337176088)) (node (node (lf 5444222897855679502) (lf 8879266707043372) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 126681) (lf 16247775352888) (lf 126681) (lf 126681)) (node (lf 17144228196536) (lf 16799258171452) (lf 17144228196536) (lf 17144228196536)) (lf 17344999782478))) (node (node (node (lf 4758336132710927364) (lf 17070110579728) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 33738815147) (lf 8458842824288314) (lf 33738815147) (lf 33738815147)) (node (lf 61196965) (lf 14311925774344) (lf 61196965) (lf 61196965)) (lf 197931)) (node (node (lf 15482395) (lf 33317503000) (lf 15482395) (lf 15482395)) (node (lf 31325523653) (lf 15348369744904) (lf 31325523653) (lf 31325523653)) (node (lf 32408721101) (lf 6485628801799204) (lf 32408721101) (lf 32408721101)) (lf 197999)) (node (node (lf 12804953031818) (lf 25189416) (lf 12804953031818) (lf 12804953031818)) (node (lf 15192072783) (lf 15350793537574) (lf 15192072783) (lf 15192072783)) (node (lf 30729779) (lf 15965762910250) (lf 30729779) (lf 30729779)) (lf 26894700584)) (node (node (lf 91699) (lf 16515789275180) (lf 91699) (lf 91699)) (node (lf 23374361) (lf 14527776727102) (lf 23374361) (lf 23374361)) (lf 16807942717) (lf 17350636927096)))) (node (node (node (node (lf 83589) (lf 24979722256) (lf 83589) (lf 83589)) (node (lf 93751) (lf 14183613110318) (lf 93751) (lf 93751)) (node (lf 128715) (lf 8383657005292552) (lf 128715) (lf 128715)) (lf 26404953579616)) (node (node (lf 88709) (lf 24441802776) (lf 88709) (lf 88709)) (node (lf 16543279) (lf 16519547371592) (lf 16543279) (lf 16543279)) (node (lf 119401) (lf 6696319766251534) (lf 119401) (lf 119401)) (lf 199997)) (node (node (lf 45435525) (lf 17340426115102) (lf 45435525) (lf 45435525)) (node (lf 104011) (lf 15349981936654) (lf 104011) (lf 104011)) (node (lf 29138479) (lf 14315683870756) (lf 29138479) (lf 29138479)) (lf 209281)) (node (node (lf 31855040165) (lf 17344721098792) (lf 31855040165) (lf 31855040165)) (node (lf 16520780028104) (lf 15972893773866) (lf 16520780028104) (lf 16520780028104)) (node (lf 65399525) (lf 8319478382252080) (lf 65399525) (lf 65399525)) (lf 33337176110))) (node (node (node (lf 18098693) (lf 26862443536) (lf 18098693) (lf 18098693)) (node (lf 6697699689188502) (lf 17350626701358) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 124645) (lf 11425702497288) (lf 124645) (lf 124645)) (lf 216337)) (node (node (lf 27686409350) (lf 26862443544) (lf 27686409350) (lf 27686409350)) (node (lf 5840188786643076100) (lf 8882981853782092) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 17073763371208) (lf 12251141530638) (lf 17073763371208) (lf 17073763371208)) (lf 215375)) (node (node (lf 6587436581) (lf 16519547359262) (lf 6587436581) (lf 6587436581)) (node (lf 62233285) (lf 31730751508) (lf 62233285) (lf 62233285)) (node (lf 15195755057) (lf 12666679619622) (lf 15195755057) (lf 15195755057)) (lf 33328787472)) (node (node (lf 14911036943) (lf 12804923350060) (lf 14911036943) (lf 14911036943)) (node (lf 32805858002) (lf 16246162642992) (lf 32805858002) (lf 32805858002)) (node (lf 31779385) (lf 16380765699132) (lf 31779385) (lf 31779385)) (lf 17069324955720))) (node (node (node (lf 52236935) (lf 14595394670608) (lf 52236935) (lf 52236935)) (node (lf 127673) (lf 8882978900992054) (lf 127673) (lf 127673)) (node (lf 30724709) (lf 7330462296989704) (lf 30724709) (lf 30724709)) (lf 220447)) (node (node (lf 18977855382532) (lf 17344184225816) (lf 18977855382532) (lf 18977855382532)) (node (lf 60658375) (lf 17349552955488) (lf 60658375) (lf 60658375)) (node (lf 61707947) (lf 26324531220) (lf 61707947) (lf 61707947)) (lf 221537)) (node (node (lf 7663276553) (lf 23097530408) (lf 7663276553) (lf 7663276553)) (node (lf 7825252091006094) (lf 15972892200996) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32409244337) (lf 8315629286219818) (lf 32409244337) (lf 32409244337)) (lf 26894700574)) (node (node (lf 6589010449) (lf 8739491290320940) (lf 6589010449) (lf 6589010449)) (node (lf 108183) (lf 28371355708) (lf 108183) (lf 108183)) (lf 63035) (lf 17070927179860))) (node (node (node (lf 26879528068) (lf 17070915889168) (lf 26879528068) (lf 26879528068)) (node (lf 33604335274) (lf 17067426234426) (lf 33604335274) (lf 33604335274)) (node (lf 64342725) (lf 16785836374024) (lf 64342725) (lf 64342725)) (lf 208171)) (node (node (lf 19662099983374) (lf 17350626701336) (lf 19662099983374) (lf 19662099983374)) (node (lf 31325523593) (lf 15349980363784) (lf 31325523593) (lf 31325523593)) (node (lf 34020383461) (lf 8174478674646052) (lf 34020383461) (lf 34020383461)) (lf 199029)) (node (node (lf 16105366963338) (lf 14043220831272) (lf 16105366963338) (lf 16105366963338)) (node (lf 15187876425) (lf 16385209588774) (lf 15187876425) (lf 15187876425)) (node (lf 64874163) (lf 8316591358901290) (lf 64874163) (lf 64874163)) (lf 32263430184)) (node (node (lf 10774259677545490) (lf 8882977558814764) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 31765017) (lf 16385215880254) (lf 31765017) (lf 31765017)) (lf 66450668) (lf 27400351760)))) (node (node (node (node (lf 83591) (lf 28476198928) (lf 83591) (lf 83591)) (node (lf 5588619561984085014) (lf 27674057774) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32817757) (lf 5992631513925640) (lf 32817757) (lf 32817757)) (lf 201987)) (node (node (lf 73231) (lf 25186328) (lf 73231) (lf 73231)) (node (lf 50164918) (lf 8883531072729160) (lf 50164918) (lf 50164918)) (node (lf 6489412817325690920) (lf 6485350971100174) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 209815)) (node (node (lf 7394316839) (lf 25189406) (lf 7394316839) (lf 7394316839)) (node (lf 61710027) (lf 16247764342798) (lf 61710027) (lf 61710027)) (node (lf 16524813913294) (lf 8175853064191012) (lf 16524813913294) (lf 16524813913294)) (lf 26217568272)) (node (node (lf 62218925) (lf 17070110579752) (lf 62218925) (lf 62218925)) (node (lf 43603) (lf 16385210637354) (lf 43603) (lf 43603)) (node (lf 8883537143515348) (lf 16241715607602) (lf 8883537143515348) (lf 8883537143515348)) (lf 26220216374))) (node (node (node (lf 51712645) (lf 32241638416) (lf 51712645) (lf 51712645)) (node (lf 8668436978551958) (lf 13768348176438) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 124647) (lf 8314937528044552) (lf 124647) (lf 124647)) (lf 205077)) (node (node (lf 10884489737) (lf 24452819992) (lf 10884489737) (lf 10884489737)) (node (lf 30789702341) (lf 16520352677966) (lf 30789702341) (lf 30789702341)) (node (lf 29153899) (lf 13488094214158) (lf 29153899) (lf 29153899)) (lf 212309)) (node (node (lf 7663276583) (lf 17344721098782) (lf 7663276583) (lf 7663276583)) (node (lf 14919441935) (lf 15347303339044) (lf 14919441935) (lf 14919441935)) (node (lf 29678185) (lf 13491315439654) (lf 29678185) (lf 29678185)) (lf 51133464)) (node (node (lf 8468059663) (lf 17340426116140) (lf 8468059663) (lf 8468059663)) (node (lf 42567) (lf 15349186064434) (lf 42567) (lf 42567)) (node (lf 33485083321) (lf 16381571008572) (lf 33485083321) (lf 33485083321)) (lf 14595952257100))) (node (node (node (lf 43855495) (lf 17344184225808) (lf 43855495) (lf 43855495)) (node (lf 8202774059) (lf 8739493169369146) (lf 8202774059) (lf 8202774059)) (node (lf 28625477) (lf 12250336224264) (lf 28625477) (lf 28625477)) (lf 204069)) (node (node (lf 14430743) (lf 17344721098776) (lf 14430743) (lf 14430743)) (node (lf 8106588688450694) (lf 29966215176) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16805829165) (lf 6203878945082404) (lf 16805829165) (lf 16805829165)) (lf 204137)) (node (node (lf 87595) (lf 17065547159592) (lf 87595) (lf 87595)) (node (lf 107089) (lf 16385209064484) (lf 107089) (lf 107089)) (node (lf 32408707761) (lf 6697697913892906) (lf 32408707761) (lf 32408707761)) (lf 51167262)) (node (node (lf 10699422554935312) (lf 14179322862636) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 126663) (lf 31193878588) (lf 126663) (lf 126663)) (lf 65922747) (lf 32255041632))) (node (node (node (lf 71179) (lf 33855422480) (lf 71179) (lf 71179)) (node (lf 21732013667372) (lf 8883529193680954) (lf 21732013667372) (lf 21732013667372)) (node (lf 29151847) (lf 8386955540200456) (lf 29151847) (lf 29151847)) (lf 203057)) (node (node (lf 22051) (lf 26862440478) (lf 22051) (lf 22051)) (node (lf 29178038921) (lf 15972884860936) (lf 29178038921) (lf 29178038921)) (node (lf 34020383405) (lf 6697147352768548) (lf 34020383405) (lf 34020383405)) (lf 207221)) (node (node (lf 14642600491) (lf 24989692968) (lf 14642600491) (lf 14642600491)) (node (lf 15187876369) (lf 14523744937002) (lf 15187876369) (lf 15187876369)) (node (lf 13097123769017444) (lf 12255704933424) (lf 13097123769017444) (lf 13097123769017444)) (lf 14591657289772)) (node (node (lf 63796915) (lf 24452820014) (lf 63796915) (lf 63796915)) (node (lf 33342990536) (lf 16247781644368) (lf 33342990536) (lf 33342990536)) (lf 56895) (lf 33317466128))))) (node (node (node (node (node (lf 5639) (lf 24979717136) (lf 5639) (lf 5639)) (node (lf 64317093) (lf 16517668303918) (lf 64317093) (lf 64317093)) (node (lf 38427) (lf 16799283079276) (lf 38427) (lf 38427)) (lf 62065)) (node (node (lf 87691) (lf 23096998936) (lf 87691) (lf 87691)) (node (lf 8471211567) (lf 8880507415730248) (lf 8471211567) (lf 8471211567)) (node (lf 61198023) (lf 8599298724896776) (lf 61198023) (lf 61198023)) (lf 214327)) (node (node (lf 91811) (lf 33855393822) (lf 91811) (lf 91811)) (node (lf 31329718921) (lf 15346760698894) (lf 31329718921) (lf 31329718921)) (node (lf 8460567284127916) (lf 12666411184164) (lf 8460567284127916) (lf 8460567284127916)) (lf 213919)) (node (node (lf 14642600485) (lf 26868748328) (lf 14642600485) (lf 14642600485)) (node (lf 6056784125626454032) (lf 14525355555882) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 65399539) (lf 13492657616944) (lf 65399539) (lf 65399539)) (lf 17068647837740))) (node (node (node (lf 99987) (lf 23097530384) (lf 99987) (lf 99987)) (node (lf 33200369319) (lf 16521157978158) (lf 33200369319) (lf 33200369319)) (node (lf 52837) (lf 7329637663262728) (lf 52837) (lf 52837)) (lf 213919)) (node (node (lf 10615537167) (lf 12804923349016) (lf 10615537167) (lf 10615537167)) (node (lf 49901744) (lf 8458845240207436) (lf 49901744) (lf 49901744)) (node (lf 33481412297) (lf 8174475721856014) (lf 33481412297) (lf 33481412297)) (lf 206149)) (node (node (lf 5299825684776764422) (lf 24452819998) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 11688645606021706) (lf 29975139348) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32139496654) (lf 6204154091426854) (lf 32139496654) (lf 32139496654)) (lf 27431573520)) (node (node (lf 6589011471) (lf 32241664040) (lf 6589011471) (lf 6589011471)) (node (lf 109141) (lf 28366108720) (lf 109141) (lf 109141)) (node (lf 65400563) (lf 16242520913976) (lf 65400563) (lf 65400563)) (lf 25007276090))) (node (node (node (lf 3936775) (lf 17066889341968) (lf 3936775) (lf 3936775)) (node (lf 21448141328408) (lf 8880504999811126) (lf 21448141328408) (lf 21448141328408)) (node (lf 120483) (lf 6696731277808648) (lf 120483) (lf 120483)) (lf 214297)) (node (node (lf 18702447682056) (lf 24989692952) (lf 18702447682056) (lf 18702447682056)) (node (lf 7473132551373956) (lf 16521157984340) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 65919723) (lf 16786641680398) (lf 65919723) (lf 65919723)) (lf 207763)) (node (node (lf 14103629321) (lf 17345794844702) (lf 14103629321) (lf 14103629321)) (node (lf 11759150042745870) (lf 15349182394404) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 29676113) (lf 16789862905894) (lf 29676113) (lf 29676113)) (lf 51167256)) (node (node (lf 14910508559) (lf 12804933317676) (lf 14910508559) (lf 14910508559)) (node (lf 111315) (lf 14525359225912) (lf 111315) (lf 111315)) (node (lf 17144231350456) (lf 16386402865212) (lf 17144231350456) (lf 17144231350456)) (lf 14596229081166))) (node (node (node (lf 9804456457) (lf 17344721098768) (lf 9804456457) (lf 9804456457)) (node (lf 5660817893911712794) (lf 8739905486232634) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 62247653) (lf 8316174478635016) (lf 62247653) (lf 62247653)) (lf 202023)) (node (node (lf 7656974857) (lf 17070915889176) (lf 7656974857) (lf 7656974857)) (node (lf 14114132489) (lf 15347295998984) (lf 14114132489) (lf 14114132489)) (node (lf 6561611424266754092) (lf 8314941286140964) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 203117)) (node (node (lf 5372024290913567754) (lf 27400363048) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 13040393801) (lf 28363487270) (lf 13040393801) (lf 13040393801)) (node (lf 16593398636720) (lf 13079533877290) (lf 16593398636720) (lf 16593398636720)) (lf 23128201256)) (node (node (lf 10703752284622864) (lf 8458840945240108) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 25473621) (lf 32002333756) (lf 25473621) (lf 25473621)) (lf 32828013) (lf 17074693664880)))) (node (node (node (node (lf 69253) (lf 33855388688) (lf 69253) (lf 69253)) (node (lf 64057522) (lf 26868748334) (lf 64057522) (lf 64057522)) (node (lf 128735) (lf 9776435043336) (lf 128735) (lf 128735)) (lf 32830049)) (node (node (lf 53302923) (lf 33317469208) (lf 53302923) (lf 53302923)) (node (lf 16545327) (lf 8880644854684744) (lf 16545327) (lf 16545327)) (node (lf 64868007) (lf 19074656270) (lf 64868007) (lf 64868007)) (lf 205113)) (node (node (lf 5263725831013024772) (lf 23110637598) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8177644761352328) (lf 15349176627214) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 122479) (lf 8386546981433380) (lf 122479) (lf 122479)) (lf 219519)) (node (node (lf 46488235) (lf 27405621288) (lf 46488235) (lf 46488235)) (node (lf 32401365705) (lf 14527771484202) (lf 32401365705) (lf 32401365705)) (node (lf 34022484693) (lf 16378886649904) (lf 34022484693) (lf 34022484693)) (lf 42778670))) (node (node (node (lf 9703941) (lf 17340426115088) (lf 9703941) (lf 9703941)) (node (lf 24608853655) (lf 33855422510) (lf 24608853655) (lf 24608853655)) (node (lf 58987) (lf 5992768952880136) (lf 58987) (lf 58987)) (lf 208137)) (node (node (lf 27686409350) (lf 16515789248536) (lf 27686409350) (lf 27686409350)) (node (lf 104131) (lf 17069842153548) (lf 104131) (lf 104131)) (node (lf 33483510473) (lf 6908250634084366) (lf 33483510473) (lf 33483510473)) (lf 212301)) (node (node (lf 30913938566) (lf 17342305170462) (lf 30913938566) (lf 30913938566)) (node (lf 62233291) (lf 29981968404) (lf 62233291) (lf 62233291)) (node (lf 15195757137) (lf 6697147621204006) (lf 15195757137) (lf 15195757137)) (lf 42778640)) (node (node (lf 14911036967) (lf 17349552955432) (lf 14911036967) (lf 14911036967)) (node (lf 6128983214411523092) (lf 14527773057072) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64868023) (lf 8601229312710712) (lf 64868023) (lf 64868023)) (lf 14045667956808))) (node (node (node (lf 37556871) (lf 17342305170448) (lf 37556871) (lf 37556871)) (node (lf 94903) (lf 17066889363510) (lf 94903) (lf 94903)) (node (lf 8530729332999330) (lf 6486037360566280) (lf 8530729332999330) (lf 8530729332999330)) (lf 215327)) (node (node (lf 28232461459) (lf 14595394670616) (lf 28232461459) (lf 28232461459)) (node (lf 101959) (lf 8882982927523924) (lf 101959) (lf 101959)) (node (lf 62772939) (lf 22027454484) (lf 62772939) (lf 62772939)) (lf 217441)) (node (node (lf 7661177353) (lf 17074673999902) (lf 7661177353) (lf 7661177353)) (node (lf 32132404879) (lf 15349987703844) (lf 32132404879) (lf 32132404879)) (node (lf 32409246417) (lf 6697148158074922) (lf 32409246417) (lf 32409246417)) (lf 33865660440)) (node (node (lf 90673) (lf 7191378906877996) (lf 90673) (lf 90673)) (node (lf 111255) (lf 16385214307384) (lf 111255) (lf 111255)) (node (lf 17143959761080) (lf 8317006360119358) (lf 17143959761080) (lf 17143959761080)) (lf 17345008171086))) (node (node (node (lf 4758337232222555140) (lf 17344989535248) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 33737762475) (lf 8740317803096122) (lf 33737762475) (lf 33737762475)) (node (lf 64346853) (lf 15961199507464) (lf 64346853) (lf 64346853)) (lf 199979)) (node (node (lf 19657937923086) (lf 33855422488) (lf 19657937923086) (lf 19657937923086)) (node (lf 27030030985) (lf 15349175054344) (lf 27030030985) (lf 27030030985)) (node (lf 32408721069) (lf 11704338502692) (lf 32408721069) (lf 32408721069)) (lf 205711)) (node (node (lf 16105367230114) (lf 32241638440) (lf 16105367230114) (lf 16105367230114)) (node (lf 13040393745) (lf 15352404156454) (lf 13040393745) (lf 13040393745)) (node (lf 64875251) (lf 16240641865770) (lf 64875251) (lf 64875251)) (lf 42778664)) (node (node (lf 10770410849977362) (lf 17065547186220) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 25473609) (lf 15972899016766) (lf 25473609) (lf 25473609)) (lf 34023009005) (lf 17350645315704)))) (node (node (node (node (lf 99973) (lf 26862440464) (lf 99973) (lf 99973)) (node (lf 7664854567) (lf 27405621294) (lf 7664854567) (lf 7664854567)) (node (lf 33612735690) (lf 18269349896) (lf 33612735690) (lf 33612735690)) (lf 197891)) (node (node (lf 105093) (lf 26862440472) (lf 105093) (lf 105093)) (node (lf 16543263) (lf 17344184238152) (lf 16543263) (lf 16543263)) (node (lf 6489413298765219912) (lf 7329638468569102) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 203069)) (node (node (lf 60119717) (lf 24441805854) (lf 60119717) (lf 60119717)) (node (lf 20748875) (lf 15350787246094) (lf 20748875) (lf 20748875)) (node (lf 6597218146260130862) (lf 15964957603876) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 51130384)) (node (node (lf 62216875) (lf 14596199980072) (lf 62216875) (lf 62216875)) (node (lf 32267148492) (lf 16246161070122) (lf 32267148492) (lf 32267148492)) (node (lf 65399509) (lf 8389847126954032) (lf 65399509) (lf 65399509)) (lf 33865660462))) (node (node (node (lf 18106885) (lf 27400363024) (lf 18106885) (lf 18106885)) (node (lf 8668436978558118) (lf 12806275494966) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 117443) (lf 6696456399899656) (lf 117443) (lf 117443)) (lf 220433)) (node (node (lf 6581132809) (lf 25189400) (lf 6581132809) (lf 6581132809)) (node (lf 5840189336398889988) (lf 8883531609600076) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 17074703682760) (lf 12663458394126) (lf 17074703682760) (lf 17074703682760)) (lf 216399)) (node (node (lf 7661178405) (lf 17344184225822) (lf 7661178405) (lf 7661178405)) (node (lf 16245767640260) (lf 31733897236) (lf 16245767640260) (lf 16245767640260)) (node (lf 29679185) (lf 8175441015762982) (lf 29679185) (lf 29679185)) (lf 33337176080)) (node (node (lf 8468059687) (lf 14179318127660) (lf 8468059687) (lf 8468059687)) (node (lf 32805070020) (lf 16247773255728) (lf 32805070020) (lf 32805070020)) (node (lf 16271069753) (lf 14319978842172) (lf 16271069753) (lf 16271069753)) (lf 17344194476104))) (node (node (node (lf 39657095) (lf 26868748304) (lf 39657095) (lf 39657095)) (node (lf 95803) (lf 8883528656810038) (lf 95803) (lf 95803)) (node (lf 27576901) (lf 8174887233413128) (lf 27576901) (lf 27576901)) (lf 198949)) (node (node (lf 18977856170500) (lf 14595931543576) (lf 18977856170500) (lf 18977856170500)) (node (lf 52792967) (lf 17350626701408) (lf 52792967) (lf 52792967)) (node (lf 8812479994762410) (lf 27938289684) (lf 8812479994762410) (lf 8812479994762410)) (lf 199017)) (node (node (lf 14107828777) (lf 12804923349032) (lf 14107828777) (lf 14107828777)) (node (lf 8389164252632206) (lf 16246159497252) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409232049) (lf 8597104265027626) (lf 32409232049) (lf 32409232049)) (lf 27431573534)) (node (node (lf 15179472401) (lf 8880228779724844) (lf 15179472401) (lf 15179472401)) (node (lf 114375) (lf 29981968444) (lf 114375) (lf 114375)) (lf 66451187) (lf 17070935568468))) (node (node (node (lf 26879528068) (lf 17345794844688) (lf 26879528068) (lf 26879528068)) (node (lf 33603544234) (lf 17342305189946) (lf 33603544234) (lf 33603544234)) (node (lf 64342693) (lf 7331424369671176) (lf 64342693) (lf 64342693)) (lf 216367)) (node (node (lf 10066995192540174) (lf 12079134) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 31327621829) (lf 14311926571016) (lf 31327621829) (lf 31327621829)) (node (lf 32408718029) (lf 8315216164049956) (lf 32408718029) (lf 32408718029)) (lf 200053)) (node (node (lf 88621) (lf 24452820008) (lf 88621) (lf 88621)) (node (lf 10891858449) (lf 16797526452262) (lf 10891858449) (lf 10891858449)) (node (lf 65922739) (lf 8319477576945706) (lf 65922739) (lf 65922739)) (lf 33865660456)) (node (node (lf 49114803) (lf 8883527314632748) (lf 49114803) (lf 49114803)) (node (lf 56994505) (lf 16797532743742) (lf 56994505) (lf 56994505)) (lf 34022746348) (lf 28476190736)))) (node (node (node (node (lf 99975) (lf 25186320) (lf 99975) (lf 99975)) (node (lf 25684176563) (lf 16520352668718) (lf 25684176563) (lf 25684176563)) (node (lf 24422989) (lf 6203737748031496) (lf 24422989) (lf 24422989)) (lf 203659)) (node (node (lf 10607664647) (lf 32241635352) (lf 10607664647) (lf 10607664647)) (node (lf 50164401) (lf 14183617829964) (lf 50164401) (lf 50164401)) (node (lf 6489413298765205544) (lf 11426507803662) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 222127)) (node (node (lf 5298136284355380230) (lf 32241638430) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 54367883) (lf 16385203297294) (lf 54367883) (lf 54367883)) (node (lf 32275027174) (lf 8316590553594916) (lf 32275027174) (lf 32275027174)) (lf 42753040)) (node (node (lf 62216869) (lf 17344989535272) (lf 62216869) (lf 62216869)) (node (lf 109267) (lf 16795916888106) (lf 109267) (lf 109267)) (node (lf 126583) (lf 8316592432643122) (lf 126583) (lf 126583)) (lf 13770116599866))) (node (node (node (lf 84613) (lf 33317477392) (lf 84613) (lf 84613)) (node (lf 94777) (lf 8880230121902134) (lf 94777) (lf 94777)) (node (lf 118467) (lf 8385306272746504) (lf 118467) (lf 118467)) (lf 206101)) (node (node (lf 18698144586760) (lf 16517131430936) (lf 18698144586760) (lf 18698144586760)) (node (lf 27567426181) (lf 17344989544526) (lf 27567426181) (lf 27567426181)) (node (lf 28628523) (lf 14312731080718) (lf 28628523) (lf 28628523)) (lf 214359)) (node (node (lf 6587436553) (lf 27674057758) (lf 6587436553) (lf 6587436553)) (node (lf 14918915655) (lf 14523474927652) (lf 14918915655) (lf 14918915655)) (node (lf 15195230769) (lf 14315952306214) (lf 15195230769) (lf 15195230769)) (lf 25007256600)) (node (node (lf 14914706987) (lf 12530055408684) (lf 14914706987) (lf 14914706987)) (node (lf 60999) (lf 15349991373874) (lf 60999) (lf 60999)) (node (lf 33484559065) (lf 15970863194172) (lf 33484559065) (lf 33484559065)) (lf 14595960645708))) (node (node (node (lf 52252295) (lf 14183613110288) (lf 52252295) (lf 52252295)) (node (lf 8202769947) (lf 8880230658773050) (lf 8202769947) (lf 8202769947)) (node (lf 28625445) (lf 7330599735944200) (lf 28625445) (lf 28625445)) (lf 207141)) (node (node (lf 14433815) (lf 27674057752) (lf 14433815) (lf 14433815)) (node (lf 102985) (lf 14521856968712) (lf 102985) (lf 102985)) (node (lf 6561611630829422668) (lf 6485353923890212) (lf 6561611630829422668) (lf 6561611630829422668)) (lf 207209)) (node (node (lf 7931189803) (lf 17340426115112) (lf 7931189803) (lf 7931189803)) (node (lf 10892384841) (lf 14522670142502) (lf 10892384841) (lf 10892384841)) (node (lf 32407659185) (lf 8175441552633898) (lf 32407659185) (lf 32407659185)) (lf 32263430174)) (node (node (lf 10703752285149224) (lf 8458428628376620) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 102039) (lf 31197024316) (lf 102039) (lf 102039)) (lf 65918651) (lf 32263430240))) (node (node (node (lf 11279883) (lf 17074673999888) (lf 11279883) (lf 11279883)) (node (lf 42445339194) (lf 7262026287585352) (lf 42445339194) (lf 42445339194)) (node (lf 27577895) (lf 7331836686534664) (lf 27577895) (lf 27577895)) (lf 197939)) (node (node (lf 26147) (lf 27669319710) (lf 26147) (lf 26147)) (node (lf 31325522569) (lf 16246152157192) (lf 31325522569) (lf 31325522569)) (node (lf 32408705709) (lf 7330466055086116) (lf 32408705709) (lf 32408705709)) (lf 203659)) (node (node (lf 8199099941) (lf 17342305170472) (lf 8199099941) (lf 8199099941)) (node (lf 15192072777) (lf 14524550246442) (lf 15192072777) (lf 15192072777)) (node (lf 13096848487663700) (lf 12668021796912) (lf 13096848487663700) (lf 13096848487663700)) (lf 14594746656812)) (node (node (lf 32664022707) (lf 16517131430958) (lf 32664022707) (lf 32664022707)) (node (lf 47699) (lf 16385220598864) (lf 47699) (lf 47699)) (lf 26267245665342) (lf 33855385616))))) (node (node (node (node (node (lf 9735) (lf 26862435344) (lf 9735) (lf 9735)) (node (lf 64320165) (lf 17342305170478) (lf 64320165) (lf 64320165)) (node (lf 63003) (lf 16799286225004) (lf 63003) (lf 63003)) (lf 62049)) (node (node (lf 104075) (lf 26862435352) (lf 104075) (lf 104075)) (node (lf 8471211551) (lf 14183080959048) (lf 8471211551) (lf 8471211551)) (node (lf 61197991) (lf 8389841758244872) (lf 61197991) (lf 61197991)) (lf 219447)) (node (node (lf 84517) (lf 23097530398) (lf 84517) (lf 84517)) (node (lf 8177645701663940) (lf 14522663851022) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8882986311850156) (lf 6697697108586532) (lf 8882986311850156) (lf 8882986311850156)) (lf 210303)) (node (node (lf 14645748269) (lf 17069305270312) (lf 14645748269) (lf 14645748269)) (node (lf 28105874121) (lf 15349989276714) (lf 28105874121) (lf 28105874121)) (node (lf 66448115) (lf 14317294483504) (lf 66448115) (lf 66448115)) (lf 26894700590))) (node (node (node (lf 6836920372497540) (lf 23110637584) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 25683650215) (lf 17345794844718) (lf 25683650215) (lf 25683650215)) (node (lf 54885) (lf 8174062599686152) (lf 54885) (lf 54885)) (lf 211867)) (node (node (lf 4866635141830415366) (lf 13766999693336) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 35395) (lf 8740320219015244) (lf 35395) (lf 35395)) (node (lf 33483510501) (lf 8315213211259918) (lf 33483510501) (lf 33483510501)) (lf 209221)) (node (node (lf 31052353159) (lf 16517131430942) (lf 31052353159) (lf 31052353159)) (node (lf 11688645606021700) (lf 29976715284) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 123505) (lf 11704606938150) (lf 123505) (lf 123505)) (lf 27700010000)) (node (node (lf 14911036971) (lf 33317503016) (lf 14911036971) (lf 14911036971)) (node (lf 15727897109) (lf 29976721456) (lf 15727897109) (lf 15727897109)) (node (lf 65400551) (lf 16379960391736) (lf 65400551) (lf 65400551)) (lf 26221264954))) (node (node (node (lf 10228231) (lf 17341768297488) (lf 10228231) (lf 10228231)) (node (lf 21456597838888) (lf 8880642438765622) (lf 21456597838888) (lf 21456597838888)) (node (lf 124611) (lf 7330049980126216) (lf 124611) (lf 124611)) (lf 218393)) (node (node (lf 75283) (lf 16517668303896) (lf 75283) (lf 75283)) (node (lf 8036082504795268) (lf 17070915895380) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62248651) (lf 8386956345506830) (lf 62248651) (lf 62248651)) (lf 211297)) (node (node (lf 7663276581) (lf 32241664030) (lf 7663276581) (lf 7663276581)) (node (lf 32132931275) (lf 28362962980) (lf 32132931275) (lf 32132931275)) (node (lf 29676081) (lf 8389845784776742) (lf 29676081) (lf 29676081)) (lf 32263430168)) (node (node (lf 14914706959) (lf 8457054238831660) (lf 14914706959) (lf 14914706959)) (node (lf 114393) (lf 15349992946744) (lf 114393) (lf 114393)) (node (lf 17144231342264) (lf 16798721298492) (lf 17144231342264) (lf 17144231342264)) (lf 27700019278))) (node (node (node (lf 9808650761) (lf 27674057744) (lf 9808650761) (lf 9808650761)) (node (lf 25684698795) (lf 8880642975636538) (lf 25684698795) (lf 25684698795)) (node (lf 64344805) (lf 13074970474504) (lf 64344805) (lf 64344805)) (lf 207143)) (node (node (lf 9857674860046344) (lf 17345794844696) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5911824443228325896) (lf 14523467587592) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6561611630827837484) (lf 8385310030842916) (lf 6561611630827837484) (lf 6561611630827837484)) (lf 204141)) (node (node (lf 25144153739) (lf 27669322792) (lf 25144153739) (lf 25144153739)) (node (lf 15187877449) (lf 29974100006) (lf 15187877449) (lf 15187877449)) (node (lf 16593130201264) (lf 13491852310570) (lf 16593130201264) (lf 16593130201264)) (lf 26217568296)) (node (node (lf 63267501) (lf 8740315924047916) (lf 63267501) (lf 63267501)) (node (lf 23374409) (lf 32804497468) (lf 23374409) (lf 23374409)) (lf 32827965) (lf 17349563185264)))) (node (node (node (node (lf 71301) (lf 12079120) (lf 71301) (lf 71301)) (node (lf 64054436) (lf 16519547359278) (lf 64054436) (lf 64054436)) (node (lf 108235) (lf 6694807132445704) (lf 108235) (lf 108235)) (lf 32825953)) (node (node (lf 88715) (lf 33855388696) (lf 88715) (lf 88715)) (node (lf 16545311) (lf 8740319682144328) (lf 16545311) (lf 16545311)) (node (lf 60657319) (lf 5992632319232014) (lf 60657319) (lf 60657319)) (lf 212283)) (node (node (lf 10280713976038404) (lf 16515789248542) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8177645701663880) (lf 28357195790) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29679183) (lf 13078728570916) (lf 29679183) (lf 29679183)) (lf 221567)) (node (node (lf 31856089771) (lf 16520084232232) (lf 31856089771) (lf 31856089771)) (node (lf 16520780028104) (lf 15352405205034) (lf 16520780028104) (lf 16520780028104)) (node (lf 66450165) (lf 16791205083184) (lf 66450165) (lf 66450165)) (lf 51167278))) (node (node (node (lf 18092549) (lf 24441805840) (lf 18092549) (lf 18092549)) (node (lf 33199842983) (lf 17074673999918) (lf 33199842983) (lf 33199842983)) (node (lf 118501) (lf 6203875186985992) (lf 118501) (lf 118501)) (lf 197903)) (node (node (lf 54075018) (lf 17065547159576) (lf 54075018) (lf 54075018)) (node (lf 100933) (lf 17344721109068) (lf 100933) (lf 100933)) (node (lf 17074703682788) (lf 8315625528123406) (lf 17074703682788) (lf 17074703682788)) (lf 216397)) (node (node (lf 15829951136902) (lf 14045636759582) (lf 15829951136902) (lf 15829951136902)) (node (lf 54893253) (lf 29985120276) (lf 54893253) (lf 54893253)) (node (lf 15195757105) (lf 8174891259944998) (lf 15195757105) (lf 15195757105)) (lf 51167248)) (node (node (lf 8468585999) (lf 17350626701352) (lf 8468585999) (lf 8468585999)) (node (lf 16796599297220) (lf 15352406777904) (lf 16796599297220) (lf 16796599297220)) (node (lf 127609) (lf 15968447265852) (lf 127609) (lf 127609)) (lf 14183106911304))) (node (node (node (lf 39654023) (lf 14045636759568) (lf 39654023) (lf 39654023)) (node (lf 65368759) (lf 17341768319030) (lf 65368759) (lf 65368759)) (node (lf 117349) (lf 12112897269768) (lf 117349) (lf 117349)) (lf 217375)) (node (node (lf 18969802318852) (lf 26868748312) (lf 18969802318852) (lf 18969802318852)) (node (lf 20746823) (lf 8883532683341908) (lf 20746823) (lf 20746823)) (node (lf 62772907) (lf 22295890964) (lf 62772907) (lf 62772907)) (lf 218465)) (node (node (lf 14107824677) (lf 17349552955422) (lf 14107824677) (lf 14107824677)) (node (lf 32132402831) (lf 14527769911332) (lf 32132402831) (lf 32132402831)) (node (lf 32409246385) (lf 7330466860392490) (lf 32409246385) (lf 32409246385)) (lf 33874049048)) (node (node (lf 6589012521) (lf 13767005999148) (lf 6589012521) (lf 6589012521)) (node (lf 108231) (lf 28369779772) (lf 108231) (lf 108231)) (node (lf 128635) (lf 8601235755161704) (lf 128635) (lf 128635)) (lf 28505325652))) (node (node (node (lf 4758337233296296964) (lf 28479367184) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 25550480554) (lf 8881055292500026) (lf 25550480554) (lf 25550480554)) (node (lf 62245573) (lf 16236078462984) (lf 62245573) (lf 62245573)) (lf 203051)) (node (node (lf 19662099985430) (lf 17074673999896) (lf 19662099985430) (lf 19662099985430)) (node (lf 31327621831) (lf 28355622920) (lf 31327621831) (lf 31327621831)) (node (lf 34019333837) (lf 6696735035905060) (lf 34019333837) (lf 34019333837)) (lf 209263)) (node (node (lf 16103487915146) (lf 33317477416) (lf 16103487915146) (lf 16103487915146)) (node (lf 15187877393) (lf 15972892725286) (lf 15187877393) (lf 15187877393)) (node (lf 65923827) (lf 16378081343530) (lf 65923827) (lf 65923827)) (lf 51167272)) (node (node (lf 10774259678340642) (lf 17340426141740) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 31769177) (lf 16246166313022) (lf 31769177) (lf 31769177)) (lf 34022746348) (lf 23096995856)))) (node (node (node (node (lf 71303) (lf 27400359952) (lf 71303) (lf 71303)) (node (lf 8470687271) (lf 16520084232238) (lf 8470687271) (lf 8470687271)) (node (lf 25475669) (lf 14311925753864) (lf 25475669) (lf 25475669)) (lf 199555)) (node (node (lf 105133) (lf 27400359960) (lf 105133) (lf 105133)) (node (lf 16539167) (lf 8742243827507272) (lf 16539167) (lf 16539167)) (node (lf 6489413298765219880) (lf 8314800894396430) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 205117)) (node (node (lf 15691169481860) (lf 24979725342) (lf 15691169481860) (lf 15691169481860)) (node (lf 54368971) (lf 15352397864974) (lf 54368971) (lf 54368971)) (node (lf 32409245391) (lf 16239836559396) (lf 32409245391) (lf 32409245391)) (lf 51133456)) (node (node (lf 46488229) (lf 27674057768) (lf 46488229) (lf 46488229)) (node (lf 32267148488) (lf 16247771682858) (lf 32267148488) (lf 32267148488)) (node (lf 66448101) (lf 8390122004863024) (lf 66448101) (lf 66448101)) (lf 33874049070))) (node (node (node (lf 70277) (lf 27669322768) (lf 70277) (lf 70277)) (node (lf 8668436978558102) (lf 8457055581008950) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 117411) (lf 7329775102217224) (lf 117411) (lf 117411)) (lf 198933)) (node (node (lf 10876100105) (lf 32241638424) (lf 10876100105) (lf 10876100105)) (node (lf 5840189336935760900) (lf 8740320487450702) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 17074703681736) (lf 7331012858114062) (lf 17074703681736) (lf 17074703681736)) (lf 203089)) (node (node (lf 5513169417) (lf 14595931543582) (lf 5513169417) (lf 5513169417)) (node (lf 106063) (lf 15346766466084) (lf 106063) (lf 106063)) (node (lf 29679153) (lf 8316178505166886) (lf 29679153) (lf 29679153)) (lf 33865660432)) (node (node (lf 6319525391) (lf 23110638636) (lf 6319525391) (lf 6319525391)) (node (lf 45639) (lf 16385212210224) (lf 45639) (lf 45639)) (node (lf 31773241) (lf 15969252575292) (lf 31773241) (lf 31773241)) (lf 17344202864712))) (node (node (node (lf 43851399) (lf 16519547359248) (lf 43851399) (lf 43851399)) (node (lf 8471737907) (lf 13768885047354) (lf 8471737907) (lf 8471737907)) (node (lf 27576869) (lf 8315624722817032) (lf 27576869) (lf 27576869)) (lf 199973)) (node (node (lf 77335) (lf 27405621272) (lf 77335) (lf 77335)) (node (lf 60661447) (lf 8883536441438320) (lf 60661447) (lf 60661447)) (node (lf 121453) (lf 31703726100) (lf 121453) (lf 121453)) (lf 201065)) (node (node (lf 14105727497) (lf 23110637608) (lf 14105727497) (lf 14105727497)) (node (lf 8389164252630158) (lf 16247770109988) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408720081) (lf 8315766725174314) (lf 32408720081) (lf 32408720081)) (lf 27700010014)) (node (node (lf 6588486161) (lf 14041883908140) (lf 6588486161) (lf 6588486161)) (node (lf 126687) (lf 28374507580) (lf 126687) (lf 126687)) (lf 66451179) (lf 17345805088852))) (node (node (node (lf 52499078) (lf 32241664016) (lf 52499078) (lf 52499078)) (node (lf 16793237037) (lf 8742241948459066) (lf 16793237037) (lf 16793237037)) (node (lf 60132005) (lf 8175849306094600) (lf 60132005) (lf 60132005)) (lf 198961)) (node (node (lf 18979) (lf 24441802782) (lf 18979) (lf 18979)) (node (lf 28104297097) (lf 14527762571272) (lf 28104297097) (lf 28104297097)) (node (lf 32408717997) (lf 6486041118662692) (lf 32408717997) (lf 32408717997)) (lf 202101)) (node (node (lf 6588487205) (lf 17341768297512) (lf 6588487205) (lf 6588487205)) (node (lf 15192072781) (lf 14523476500522) (lf 15192072781) (lf 15192072781)) (node (lf 8813030826419378) (lf 8600952555753514) (lf 8813030826419378) (lf 8813030826419378)) (lf 33874049064)) (node (node (lf 48064147) (lf 12806265531438) (lf 48064147) (lf 48064147)) (node (lf 65385173) (lf 15352412020804) (lf 65385173) (lf 65385173)) (lf 66447596) (lf 25178128)))) (node (node (node (node (lf 75403) (lf 32241635344) (lf 75403) (lf 75403)) (node (lf 24878343847) (lf 17070110579758) (lf 24878343847) (lf 24878343847)) (node (lf 32815701) (lf 6485212726839304) (lf 32815701) (lf 32815701)) (lf 205711)) (node (node (lf 6316368399) (lf 33317474328) (lf 6316368399) (lf 6316368399)) (node (lf 97977) (lf 8458432923343948) (lf 97977) (lf 97977)) (node (lf 6489413298764681256) (lf 6204150870201358) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 200005)) (node (node (lf 5299825684777029154) (lf 33317477406) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8247326714725514) (lf 28362950676) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524813913294) (lf 8386959298296868) (lf 16524813913294) (lf 16524813913294)) (lf 51141648)) (node (node (lf 16241464267940) (lf 28479367208) (lf 16241464267940) (lf 16241464267940)) (node (lf 108227) (lf 15348380230704) (lf 108227) (lf 108227)) (node (lf 62071) (lf 13081412925496) (lf 62071) (lf 62071)) (lf 14044994508858))) (node (node (node (lf 100997) (lf 33855396880) (lf 100997) (lf 100997)) (node (lf 7664849433) (lf 7473130105772086) (lf 7664849433) (lf 7664849433)) (node (lf 118435) (lf 6204150064894984) (lf 118435) (lf 118435)) (lf 208149)) (node (node (lf 18702439554056) (lf 17341768297496) (lf 18702439554056) (lf 18702439554056)) (node (lf 28641168005) (lf 8742244632813646) (lf 28641168005) (lf 28641168005)) (node (lf 29152811) (lf 15962004813838) (lf 29152811) (lf 29152811)) (lf 221527)) (node (node (lf 14105727527) (lf 17070110579742) (lf 14105727527) (lf 14105727527)) (node (lf 11757088458443790) (lf 15348108648484) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 29678161) (lf 15965226039334) (lf 29678161) (lf 29678161)) (lf 26221245464)) (node (node (lf 14910510607) (lf 8456779360922668) (lf 14910510607) (lf 14910510607)) (node (lf 36375) (lf 15972895871026) (lf 36375) (lf 36375)) (node (lf 33484559033) (lf 16245742149692) (lf 33484559033) (lf 33484559033)) (lf 27423195212))) (node (node (node (lf 6977933276680327) (lf 27405621264) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 16524801579) (lf 7473130642643002) (lf 16524801579) (lf 16524801579)) (node (lf 30722629) (lf 12662653087752) (lf 30722629) (lf 30722629)) (lf 208165)) (node (node (lf 48049811) (lf 17070110579736) (lf 48049811) (lf 48049811)) (node (lf 14114132549) (lf 15346490689544) (lf 14114132549) (lf 14114132549)) (node (lf 6561611630829422636) (lf 11429460593700) (lf 6561611630829422636) (lf 6561611630829422636)) (lf 209257)) (node (node (lf 5370334616419582986) (lf 24441805864) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 13040393805) (lf 15347303863334) (lf 13040393805) (lf 13040393805)) (node (lf 16593399697616) (lf 8316179042037802) (lf 16593399697616) (lf 16593399697616)) (lf 33337176094)) (node (node (lf 5480321169996402704) (lf 8739903607184428) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 126615) (lf 31730751548) (lf 126615) (lf 126615)) (lf 17351060346042) (lf 33337176160))) (node (node (node (lf 11286027) (lf 17349552955408) (lf 11286027) (lf 11286027)) (node (lf 21732013667372) (lf 14045642004552) (lf 21732013667372) (lf 21732013667372)) (node (lf 29150759) (lf 8177086256685064) (lf 29150759) (lf 29150759)) (lf 202035)) (node (node (lf 84643) (lf 25186334) (lf 84643) (lf 84643)) (node (lf 31329723081) (lf 16247762769928) (lf 31329723081) (lf 31329723081)) (node (lf 34019330733) (lf 8174890991509540) (lf 34019330733) (lf 34019330733)) (lf 215971)) (node (node (lf 14641550885) (lf 14045636759592) (lf 14641550885) (lf 14641550885)) (node (lf 13040390673) (lf 15349183967274) (lf 13040390673) (lf 13040390673)) (node (lf 13097123365570644) (lf 8175442357940272) (lf 13097123365570644) (lf 13097123365570644)) (lf 23128227884)) (node (node (lf 8527424342803602) (lf 17341768297518) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 47691) (lf 16248993536104) (lf 47691) (lf 47691)) (lf 64121) (lf 10501136))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1998595068c1fe06882ea70681a20f898a623899020c398d5068d8d670c990a068822e014808263e982e2f383e530ace0233e43e71d488be6308c2a31081920f94c2b2b583e710098b908bc1a263098d670c990a0f898a607f982e30a99022f58bee2a0840262e81fa2b581923748c2e33e83e612d988e379832208b4de7235822a2b393e5310cafe0698c4237d4dd370c990a6358c2a6408bd622c982e3708de62bf874a1d498fa15488ee165864270d4c2b60b81a263098d670c990a07f88e208b8326100988e37498ba07d84b62b581920f98c2a33f8dfa3375c5f154859570ddc3264298d66408bd622c83e262989ca27389722938a7a6eb98fe37bc90228e4d472408961313c9022574c4b3518c3b3768df1068d82e635807a70d833a70c990a6408bd608a88b20c8988e25e81f637495ea068874a1d4874e63e855216586422728dc230b8cd630a82c612c84ba12f810203e88123608d863138c4a3188c9605f81e240041a30f898a6635807a70d833a70c990a6408bd608a88b20c8988e25e81f63749c5e0aa827663f986e71889be3708dca30b8c3a3358c7237b82c62c0800600484860685c632439c3264298d66408bd622c897a07d81fe293895e2d78b023798c2e33582c603e9bfa6085c5f70c990a63599022f588b225e83e26299c5e2938a7a6eb98fe240895e2d78b0237b8c3a34a8501717c9be0ee9c5a3715c370f898a607f822e23588e263f990229e82aa2b392b170cd8d670c832270d5c5b3818cf1715d90660881122915c530959c4f24398fd70ddc3223a81fe08b840e102801e60b98c262e81fa71384f23488c2e7128cfa61b842a70d5c4f07f84aa0b55c3323a81fe7068dd262381f66359c3230a9c473358c2e34884f170cd88e12d9c31374d88e0f898a625b834a37480ae6084dd362383e262981fe25b834e09689166414c473118dd1710ce023304ccb30e8cc970fc98a263882930ac2ea30a4c6f3308e0233b4c33226804e093889a0138b5a070847530ac2c225e833a6404afb3818cd90f8c32e07f9c1a60b88ea642832e0f89c06235861630c8c6e63098fe2da889e2179c0e6239c4e63e806615381fe095825a02180ae60880fa70f9c4663a844e62e81922b580162be9c4230a5c0f07f9c4a08b885e2189c0d713c32e07f81f607e988e62e9c4a08b885e21882560fa82d9712c01a007825a21c82dd711c4b26355c3f0cb9c0663e8dea6428c6e63081fe01e822e23588e263f99022da9c3e6355c433808de570fd82e1d488be2f58b0237b8c3a34a84f970ec9920b75c3706483d970cc40a62e5c2f23a8c3d707dc163485bbb07f822d0f8c3e26428deb23a8c7b0cb8c3f07f9c1915bc1fe2649bb90f8d86e0cb81fe31e83e270798fd0f8d8d62f3832e31b98c22da88a660b828623e83e224d85ba30c8b0237c8c3e351892e15b8de970ac55202088ee1634deb0cb8dea29d990137aca4e2388a0a2618a62641456f60b864237a98fa153806615b4deb29d86666404c331d2875263e89bb154808223b85910f8c32e31b98c22da88a610b98ea0f898ba60b81fe36b8c323718dea2c08af61d2875221698fa154808223b859619098d6199990227289ba0c08a5262399060428db71338a4531ed86e0cb8c6e6309c0663e88be70998fe2da98c20a188fa0f48a4e24b8db630f8d1a1234c433108c79709c32e708c1fe707c8d6706c07a08b5c173808cd50f8c1f260b832e31b98c20648ad610a83e233e8c2e3799c0663e88be1d48b662be5c1307e800e02183e2109825d703c25a00b82dd702c7ea1d94d4337e8d4131bc1fe70198fa702801e014982e100840e62e990a63581fa0648ad61d481a631b8c2e33e83e612a84b60b5988d702dc0663e81fe08b8402103886222788e260b98ba64298d664081921d481fa2b58bd62bf8de630b8cfa0f984aa12d82da6235c0707f808223b822d700cdca6ffcdfa32c5bfb02b8259544c8ba018822153ec9a604682e1285c99e0b74a0f283886228546cf07d80920db8241058ce12324415f057802e05846bb53e9bfa1b386e61ae90d153ed4fa1b390ae1b090a153ed4fa54086c654454fb1bd86de53e5bfb1c086ea1b4953d1b3d0ba43086ce42758f702388fa09058971e3878a0468829622c89a28c8a09609c11226482e5607d81e62298260dd9895622c38e0de9815607d88a607837e63d5bf72458986292496f61b98a60d0988d25ac96e21789696f6c27e099984d17cc8426f645d717c85d61f05bf326882dd188cbba2ed8899185c6221e486156fbc99a26588296fac63620a89961ac5be7364893f3828d7524ec93e21289396f8c63a1ac5bdf21085a218b870e1a95bdb16886ad6f5c62e19a5bd3617989a0a198a9291c99e0b94a4329188722905bcf0749bcb3248e123205bc73288da23865bc30b789a226988296efc97a26f5bbb08b801e0b75bb727889fe2265bb306e81dd6ebd9066408a5e6295bab04388296e9c1f60de84b20b05ba307b8219) (ReplayFast.packedGroup 6 0x12a98d60c19c6612e4cfb2439c6112ec03263081a2612818e629828e12e423f2458a39063c54208f81a261298d60be988e08f818e08281a2612810a6358312379423f08f83ea08f84aa33e98d671984b933ec032630820a068984a09a829e714986d260c98a10f459726482d908fd8ea0638032630820a068984a165826a0a7898261b98fe6238cb26088376635823e12c9365165d8ea063820a165988e635823e12c92a9165c18e0828595260c18e00c98c208281a2612826a0b6986e21c898108fc1a208f9849336cab2232890e25749830b5802e09642cb082844e2438255097c97e0b2422325f837e03e82c5063c18e61b822202b831a62382ea635825e12e8caa3808cd6082825a0948916113898132cc90e6fe425f00c98c208281a2612829e7138259088c18e61b831a623982208883760df8cb263a42230c6988e03e818e61b82ea068984a07b98d6088825e12e8caa3808cd60b1897e32cd906245982d12ec1a261281ee12e425f0ba81a261281ee63a84b20af8cde37e8cb208588ba0cd9901088c03263081a261298d6063986e088831a62382ea08281ee0a798fe243982e63a84b20af8cde3358dfa3808cb2348825e13d806a0cd98fa64085522348bd633e8899063c31a623803263085420634853024836e07b8cda090884a21482161368df1336c1ee3308cc63808e0632a8cda085884e37c418f068984a09a82ea07b98ea10b98d60638e0232a84bb12e821157bc15202a87c134bcdda34b4d131238cae3818d11088c31a62382ea00c98c2068984a07b89720cd990222e822261b826a0858caa38082ca64195ee57c9bed37cc0fa0db82c50b2c37223f9c31088c1a261298d60cd990222e897221c831a62382ea07b8df2088800660b98ea12c9c460b2582f082844e0954df363589720ba81a261281ee32a8e02335982e0b284aa37c582f32c8dfa34a98d60cd990221c82ea08280fa60880ae098844e63a84b257acbd213d4df325c81a261281ee0b284b263a844e2bf425f0ba803263081a261281ee088821222b826a63f825e61b44ff04482dd0f8c8da2f8418f3308cd60f84033068984a00c99020638312635418f00c9902068984a101990a230818e12a81ee6358bd612e84fd136dc1632a403300c818e12a81a261281ee13698d662384060be982e64280622309c660884d4b3628d4900cc0320cd820a37c899204282dd37ddc4232a4df3063803214e84e5272c1ee08844ff0888cb237e8d2a13f443f196882910ec65620a418f00c820a068984a635818e08fc2fa0c4988e640810a2648d05063c1a2612840664288c260b8062635803208281ee0888caa3808cc2335823e06383fe109843a10f98ea61b83e2623831a165c10a0b543e30da84b20b082be214800a092418f068984a07b88c2018822232d8dda31d820a06381a600f95ee57c85960f8988d165c31a34194fa0f943e31d498fa068984a07b88c2018822232c8dfa37283e223488de63f99022f58a766ef43e31d498fa1d2804a00881a261288c216583e219099022f5897a2724db72418899341c31a0b84ad32949c7508fc03260b98d6101990a2b481a261281ee23080620888cb63768df232c8dfa372823e2d898fd2d0c5aa0134ad32b481a261281ee23080620888cb63768df22d0423f2b4887621981a261288c208f895e2d78b432f38af508fc1a261288c22938aa62ac99066408bd671d4097153875215a403362981a26128032099986e10f820a0a59c5100cd8a600c98d608f8cb237e8d2a068984a0c19c6900cc09610f820a00c88760954033082843e0ff80320944aff0828872220826200c83fd260d90663a897e6e9485b32b9c5a0ee474f082802e00f826221d83fd025d8a6082986e025835625b835a0d4982264198ea0448db5025d8a60258e0232a98d608fc1a2612830608f840664244bb068984a018982d08fc1ee2308215025d86e629847a0f5820a068984a07b8cc2335840660b98d664280620c1821232c8dfa3729c7237d988e71b84be12c84ba71e8bce068984a07b80620848cb63768df223095ea71f82c6214885a260823e0908af62bf80962d0874e10c88123418e0a3615c7f068984a23081ee002824221588fa2bf98fe1d488ca63e807e0f85c7b068984a23098a60c199022f58a826ef4df7068984a07b98a66358306018821232c8dfa37288c271f899e2648df671e5c7f04282e571ed9026419bae71dc97626f5c73068984a07b98a60c1982e018821232c8dfa34a9c6971bccd633082c20af8852002824171ac4aa13c5c6732c8dfa34a84f1175c7ea1f0425f2438202068984a07b95ee57c822222788ba23088c6640990a63e8ae2154889a276895e2588b72175845a02d825d2e6c0ba0974b8b2e287962e64db337e8db1718c0ae0985c3724089862a58a3970cc1f63308cd6090800a0b158bb2a0990137dcbd66404de770e9901374c3620ee4cfb2b8990930bca6624b43e726888290f8c74a1d498fa08bc552)) (q (ReplayFast.packedGroup 6 0x1479c95359c07e16341cf06c81420738c8a3595d03041813173fc7167345cfb2c78b8973dcd6a3275cf3723882973bd88a1865ceb2398bed739cb560fc8aed72cdbaa04c5c4b18d8a2e1a841bf06f9c49359cc9a3599cb1738cb1a2fb5cdf01b813200b80e5736c7ea7205cd76fb869a18f5cd316886a5733c1466655ccb7029cc77238be1730c8da2815cab18c8829380c1c23805c633868ca20795c4b0fb8199704c8e61635beb18b86a16f6dba24aa83c900cc03206884156f0c8d216358f70fa8465622c7b62e555132348585389c5a21834e1311f9ca9382c1c202987c1381c5821d74e0306f804d37fc9866224dfb0809c1137cc2066f04de32d19c61377c8426fa421b23182192b4c8a22b445970818595341c2063414ddb07c8df1375c27a6f64dc70a298f536fc20671243df07b951108ec1f208e41fb07e83dd0f6c1fa0f6424307c8241092c1f209242c707d82c50afc1f60af42c307d82c1159c54e159456b1538569085c1ee085475b1cd87591d5c7361d5421f07b821d084c1ee084401737e801531ccdfa31c4c5337e8c51345cdfa3454d3f3818d3d349ce063494caf3818cad362ce063714d5f3788d5d319cde23194c3737f8c3535ece0a35e4d5b3828d59204ce122044d3734d8e25361cd363774d8334d8dbd353cd363534c573628c55346cdda3464c773768c7535fce023754c5f3808c5d204cd822044d7b36188111e1cd7e1e14c3735e8785005cc360055cbf23e824707c8245379c73a3794cfb0808cf9088c1f608844ff08184fd6fec2026fe4a170818a156fcc2066fc5be32109be1291c20629145871548585164c5521644aef1d08aed066c746066426308082610b5c2060b5425b0808259095c202095425308082511dac73a1da47631ce876118fc55a18f458b1548589163c55216346a721086a516dc55616d42e708182e50b6c2060b642e308182e10b7c2060b746ab21086a91a8c8421a846af21086ad1acc8421ac43ff08283fd60bc20660b4cb30808cb153ec20653e5c0f0c59c0d72ec0760384bdf2c78bde2e247671fb876572dc7f22c78b8e2e28be22d3895672347671ce876572cc1da72bc80a19f47672ca876572ac1b6713c7e20749c4e6095ca701b80e1728c9062595c9f2798b2e2fb5c9b21085a21f045e717987c1725c1b20775c93721937d723cbae2ea8899354cdfe3545c8b27989d22264cff37e8cfd721cb522c7849e2e345d316785d1720cb323675c7f232889971ec0c60745c771489bb134ec18a31acd3a31a587b643985609c9879358ce123585c732ec9c6f2c78be171acbb26eb5c6703180ce4535c3b0819c39718c52610d4d231ce8d21702cb4e2508b856f4da5e0ac9bd110dc23610d590b1c585f133acde233a52af18b882911ad90a10688ea104446711987be11a4ecb3b292ad612c69605752bb1ce9c09347ce0a34752b71cd85621d54d033848d013b2ceca30392b5385ce1635acde235a52b32cc8be13b3c74220a4ecb4ab984a1298b8a3b28ece3018c124ae92b22f7c9422f78baa2f85c5b2d48b8d2f7c94e22689d22eb8bdd715c7da1bf8845714c09a03a4ca734e8ca5342cdfe3425c4f3658c8b37f8c89711cb4e2d288996e9cbb22f84c936e98c91368c37e6c64d9f1ce87651d7c73a1d740f33688d9d03bc0ee00680f170ccb0a2c98899706c3ea1375baf0fa84e16e9ce12363590b7068411640cb5263fc7f22568b95612d84a4ab4e0f3848e0d63ec95a2b358eb0fa846d630cbb262ec9f22f958a70fa849e11b588f10184e161bc5a2187584b2c78c064ae4d7735d8e0a3254b072c18b162264ca33688ca1609c7e2211421b01a8219379c7ea1d84d2315c8761285c10a285491b247891a1f04cd72678a39330c8a62d8892d2e6c2022478b99323c88a21c80a2096496f3688c8d12ec8ca257425f2df818f233895d00cccd661b98ba12e8caa380803263081a2612818e629828e348988e097990625b92a632b8e0633c8cc207b83ba293833e2618de609088f228e4de7379982204180860544d233799822335986e348818e629820a0448a46641835a6094de7335986e34898ba12e8caa3808cc200c98c2068984a06398a60a3820a07b83562148092623824223f99060428a45335cd2262e84ba32a8e02335820a068984a07b8de663a844e2bf874e63e82e6608988e0889906245825563ec0ae09458bb06398a6068984a0c198d560bc992042832a0b84de700c98c206398a6068984a0a38de662382ee0d184ba32b8e0633c83ba60b8a6e641582f00c98c2068984a06398a60a38de662383460bb84ba32b8e0633c83ba62e891606398a6379988e0d1803263081a261282ee0a384ba32b8e0633c83ba293898628e4de7379810a348803263081a2612818e629828e08282d629182e60ba899260b5827348803263081a2612818e629828e082811260982d629182ea60bdbae21684b94aadc5a32b4de7348818e629820a0d8835e7154d23068984a06398a6) (ReplayFast.packedGroup 6 0x3158db94e8c6961ca539b30291d14e5cc0a43b538f27d8be54e2c88228253833288d0d195c65607a537b2ff8c0e53a536f0bb830a0c19ad9491c2fa0bf9b1548ad36e48a852e146924548ad22a14793ed4dbc526144852a48b47df30294e11f4c7de1f453630329c4d1f4c7d21f991c5177c5fe17787c1487c90a24187c11d6c82e1d6521b47287e25634d5b3568649457cc0a5254e332338e31456c9f227d8131455c9b61589b99454cc0e43d514f1389bf2137514b2ec8be613a91470ca9c392becafa33c510b1688716187457f15f8de5415c9f26f5505314a852e4d8504f12899013f7cc927554f0b27c86693c1c7f2256860d3c0c4a62e24eff1289c593bec0c60614ef714c854938cc8ca2fb4e1b1a5872d365c99e0b7465773d86850ecc3b21959d463658e323869156413921a4f681b271a8f01386d15e38690564e69c6a20b9c9e3bd81623639d564ec9c561ad86da30398ba4e993be3c28f062099c8e1688a321a84ef73039d6938ccefe3658b521288e324548fde456910a20b98fe487914e4529c56075851e3638162078813e4514e333658e323be8ef64dc93c938cce32414521f2d484a22ec85322f984e615289d22ac82de6258b95414c82e10990524879c724e39d060588d8e71593a21fc9c91365dd463659156413937a3bf936e4f64f034e28f02741536f48681b24db9d763c0cc9a32293b93bfcefe4f58f024dcc4a62f74d97365915a38c915f303915d365cd964f28e32386cc0e4f34d974e590564ea93723868d9620b9d564ec86b662e89f22098bee19a8af2157875635c81623039381365c1b23638d960588c8a4e093bb3b293b71219c794dcd3724eacc0e48853732ec939a62e8be627493b236381624ea85064dc53b375586f230393b14dcc1b2079813e30393714eac4e64e7c10a0b7505730390554e6cc0e4f853974e58e324874d033408c814e5dc7238c8e194dfc7121aa4e370289ca538ccb1e1298b8a2fb895a2ab89f23b280ee38c9c6600c86f21bf939938cce3238d8bdd386c1b220b8736414937e4e38b462e9852a74181d63258c9a0588ca235e8c363638e1a189859a7558bfa1ad86da28686a24ee4ef33bc9395458c8ea2cd465719591624e5d3de4a9cbfe4f651631958ef33018c0e4fa465719591563019161195d3964a99d4619593b63bc8efe413939e032846a4e29d063278c664db813e3b2905b0e981793bcc4a220b8ef241693aa1bf80ca7158d8e369816231a9d7e741854a0e69d7a0614ef31288532152839a3b2905a03193aa1bf9c563698c6a061813e3bc84694edd3964a99d8a4ed937a4e781b2032936e7619d754edc82e4ea86fe0329c567538d8e369816231a81b24ed93c6152850675953c70e69d6206153b706c9d763019375195c3b219584a22d498fe4f58b5212898fe4f953af14b9d71195c6564e5d21a3019225195c6564a9d3d230193c5195c1b21fc9d460ec873676292a64f593de4de895a20f8ba22d1852a19584a64e298fe2e29d0607587b62bc8c963268ca224f8d7a30d8e1a1d58bfa157867a18387164ed465706c86561ad87161c693b64eb814218a81e63278d6a1a08a264db52a71fc83b220b93e625692a61ad865612998fe2e287b62bc860e157875635c81627419395195c95a1fc84a663f8b8a1e887ae1ed8b4e183861e15488e601d9c5e195882a188938700d80e14a9c95a20b87f27539d5663f8b8a3638d921ed8af2058893e1d5855e18680c24a993854e5cc064e5538730193854a9c1b23849d764a953e730193e5762d04e416cc064165d6f2c98b89755c82e211495720b9c55131c1623639c550ecdd462559d563049156413939e4869d8a75b937a06c87020328bc22d784a271a938a74181d61478ba63258c9a3278d1e3228c660748b1e10683d613183b21405d8b0329d6e48681b271c938a7419d873268c8a074847e3b25d830ea813e0615d7f06c850672581e60759d7b04f93654eacc064ea446b12883ea11a43b334a8d160ec848d75dc52275cc13e0795d4f11e9d4e3b2495725587f23049d6f30293d963ac79a1e5853263a539314581e14e0d2224e09392075850e72549577519d5630491564f1904e4868c0a4f689567219379255cc0a4f681b21cd8a4e2d1852a71c938a7418ba63268c9e3288c363198e1a1668bfa2868a6a29b8a1e4ed8b1e2f88bee2098bae1ac86a204d870e0618a0a0308956237861971ac53271a5d6b4889d064e45d670799d6304f9361757c8da756c9862265d573008c124f75d5370384dd0ecc3b20318189744c1427448681753c0c67138e1206c9211752c14205f5d070759d05260c6322608669751dd4645487e24f15d471f587ca4555d430318e1174fcd4e32f5d3b237858d74dc8e61615d33363884574bc5a21a8458b01f858974ac8e61645d2705081e16f5c7126f55d233248845747c3fa2bb48ef23b9c5d746c1220545d172868abd6ecc50e0759bb1744c80a0765d0f2618a09742cbb22f95d07))) (q (q (ReplayFast.packedGroup 6 0x59d2f231482ea2109de60cf96f25938caa7109c1677b976e0889616041816602b80865b083727525def2109bf65b088524cc5de74bc82ea0ca9de577ac0a20135de75da88ba0858cb634b810a5d392c25da88ba0858cbe311974e71e8a4625c976e778ca562f489bd4b0c4aa57a52bf206850647c84e20fa91ef4af852e14991ed4afd2be14a91e947cd1f214b92c147cd1f214692c1593c212018964d4b0d2c214791e9771c2ea084821601888ba0cd9669753c0920905c1f2108a9e29052f331492f270796762109d4e0f3815e29096065ad837e7715d4f59d82ea210967e0cf9c3a5ad897e0d3815e58180fa75381725a89ddf1988aae1ca5d4b23f824170ec8422a58a41707cc524bc969259d82ea210815e58180fa70e8412777967e752834a12a82bf13c9c1e0af5ddf5a987ae1e383360f396ae2e59dde29d9355752c84205796065a9967e0d2906212c969a14d844e2a39d49418c84248b9402050906170ed69259d881a151853e59f84e65a6834a70e52ff4c293021af92fd4bccc524bc5ddf5ab96922068be62f49dcf303935176dcc0e56952f30c6967e0ca96ae0ba884276d97725ad8a5e773966e0d688fe4bc80920909ddb7108cee0ee5dcf5dc96b60c6967e7619dce5815dd3303907976dddb6761960676e831a59f96b6773c366771ddbe4075dbb2109d9576dc32a5ab831a59f96a629e82ea21092f2752d66e5a9967e0d59dbe7525d972679db95dcc842267890229252f3057960540cc49a11d4c530c88c51409c8424cb86c64c65023210903240e9d961b589fa40f4c530ce832e408976a5d38c52210881a76d90261028bea5dc8bd648290460509339409d74e20684ea5cf84b64bc902576dc32e40888424ccc15e585532b07291414becd8e7555023314833a76d92fa4ca8ffe4cc90227718b3e7739026772c81a7725dc74cc902204b88421eb9042765849e771872263f8729771c842770c15e58b53333ff884206e852a0798c9e0588d6a363812e40c902e765883218a88461db867d4cad03a4beddb6314832e0ce81fe77092fa075851e0788ca6387932a4cc92ea7718b3e4d3849e7745dd71eb878e4cdd3362e55dd32cf934e1de8782210932e1eb8bf219586de1b4934a63f9309771c1d614781e23298e1e2e98bfa0d392d54ccc8424cb8ba62068b462fe8a1a2878be64d293522b08ac62ff934e04b895a1c8532b075851e0788ca63878ba620688161eb878e4ca93322d18c0e3018bfa3048a1a2f9935a26a8eee4d784a62b093372e3894270c53332068c062f992ed4cac1d614781e20588d8e3278d6a21087ae7738b3e7719336127932a1c186fe4cc98fe4c0532b21087ae1e39d564ca8b2a2e35dcf075851e0788ca63878ba62068bfa301834e2f992e1755c7ca75552fb0ce881a1eb878e4be92f613a840a1008bea4d48bfe2e3934d4bec33a20692fa141834613992c1772c3ea13a5dc71de86da2fc86854beddc67728c064be5dcb2068be5771c842206878e13a83ea1028bea3678c064ce92ee4d186da06e87ca7558c920795dc30ce9dc576dcc520ce9db67709dc747f881a3018be64825dc3210881a050932e3018be64ce5dbf21091ea05092cd4bcc84247c81424bc5dbb2458a4976dc34a4075db340e8c064114c533149d91767c42a4bb5d63102846d314c33a5cb82260ba8842592812e0479d9e5c7872a1c88a4e16e9d62572805676b961205a808a0f280da3148cf576bc8420575d63210872216e872a29380e2758860602180a202697165c996be58488b623e835676ac242769c932768cd823345d9f2109d9605c817658495ca766c09a0555d97210903a40c86be40b5d930c8832e5bc5d4f75383b5763c9166fe5d872109d85762c8420d1835e5cd963a761c11275fc0ae0595d7b75e97925d182965a25d7b75e97620a7967d75ec28e0aa96a568dda360a7829a63b5217146852e4855a3768d82b26115d730169ba175ac0ba02b86a5759dc022705d6317b9c29753cafa0b15d4b02488fa31bc3560ef8c6e090475f1fb8b1a1d75d4728c85ae1a8458318b871227a858219a5d3f17e88d201d859173ac6c67525c931db877e2118c920775c7b04282e5719c07623485fa163584f7199a1267182826135c67719826a0a69871719d8c609b9a69617c8de73a4ff33fc829609f82ae60c4ff33fc82a209c985d3fccff260e5c5b7169ad668a82ee6c45c5b71682f20c199e5716d9fe0be9aa170ec4b24b05b9b09c827e67c59f72a584b9640c6621ca58976a699f60be9b054fbc8e26ee418b06293e731a8da53f7c7ca3f753db38c895d46cc99e0b64ff30a299b53f9cfe61bc870646c4fe73fc86ee3f946831a087ff1ff88454f5c7222b386962b04d5b3568d91201cc9e35a8c9a050859e30d880619f4d236ed8be518ec63a01347eb1fa8d214f4c7ea187419b066804d4f3c2de26789922b153cb04181594d8c6fe4d853c724c93bb3608cbd4ecdd3e15953ab30491dd4e9c9320368dbb) (ReplayFast.packedGroup 6 0x288259596d6922f496ad593c256094890e02895f557fc0a209452f320695ea4bc849a10084ea14d52f300492f25e185425d3964a56dc2765b352f30ce95ea004881a1eb87b2543840a13a853611c95b657f85424bc55eb00483260c595ea4b0950e103964a4bc95b657fc2a60aa95fe028825a2438bd25ff55ff2f495fd592d74e5e182a60aa95e25ee962b02895f32438259543d50e5f48bca5f055eb57a974e5f082762f2978610397d157ad2f209d950e10395b72f49795543cbd22f3980d4bccbd25da52c35b38bd25b852bf4b0833e5dc9dba4af52c32109c3a6fd92bf4af92c259b82965b752c309f82665a952bf59f976209c96c147ec81a4e350234088c06409cbfe4d35023773935d291ca4676f4d5759b835a5ad4c534b58c064b84a7b4b58a6730392dd291c842204485321496120e39735214c37a0dd96391d2c78e1028d9d0fbc7ae1ec846e0fb83f230c42c337d9dc5059c74a05983620b0416705997551d2d63a5f9835e5db471f2308ad62bd464b096803a226432b0239d490b0c38e0e1961676196c1059c3660d6962676196d103fc0a203dc916096401331492f2059801203d82ea016821232a9c4232b8cf203f8cb634b88420ca810a0b0816a057963658e96224b08a450b0c2ea05980f64bc805a0848cae33c88420b08a4229383c9136c08e09142c30ba816600480f64bc805a0848caa7108cae33c8c5203f832a6018a820f240ff0e681ee0ba833e13682c21929c3a76b80fe05a9632371960903fc98670e88420ef8a4e28d88f203f8dc62a499025b6464b21083b60ee817629386490b0c84259782c258e816a0ed42c321089862458a362938a9a0ef816a05d962d03dc012059839a4bc8c5203d833e0b084db76b88421369bf61c796120d096091c7c34a0d596bd136d7360d296390b0c2ea0b0973658082ea76b963a21496e601b8842136980222b821632b8cf20ee8a4e2a4864b64097f9136c0a203a86065fe817240842c32109c3a0b09726136815e58c44db70e88422149bf65b742c321082c2192815e22b821632b8cf213683b9192c8421988a9a1ca44db2a4971e58b88525b642c32109bf503dc32a00481664bc82ea210810a03d8cb632f8cae34b8d8233c82c2192874a58098061c7963a2998a4e1364a6721083ca204c13e05191f91d2c10a2109dba1d295c20d5815e56c474b29184aa267884229288f22908a4e76e97721c7874a57a96e11d2c35658d963222e893216e80ed1c7c842766464b21097ca5789dba5b3835676696210b0c2ea21083ba29382c25809806136ca7a2a198025fe86061cb42c329381032108a4103fd6de7539631004c842057801103dc212085806222e9669004c2ea05992f24af80120ca80f604080fe56c95fe2979dbe0ef40ff0ba92f205992be004832a04083ba2108a4e2978a6603f872e18197fd069c4ce10441030d99dae58d962222e89760858cbe3119de103dc32a0ba884203d8366057805a0848cbe3119636593962103dc32a4af82ea21080f603f83be05a817677040ff29c8a5e5fd40f70ba92be04b88421ca8a4e0ee40134bc81664af839a31482ea0cf96621368caa32e9c427058d4a3158012069806a03f81020b085c21c788425c7897e08882c658b80f60029d4a75f96d90b0d662210871e0b0816a05d962e041815602180ae75296d90b0c3be0368a72002971e25f82c5040c0c221087aa1e38612777861903fc2ea069806a23189ae4af810216e93c603f410359882ea19285661d28a720b08662040474b0ba864a59888420ef871e04086d21bf957627e95391c7c8421988721040c842040464b598884219082c20ef8722040884212fc6f21b186ea54342c359888422938a721c781035c795f225f82220b1962e03d9d9903fc1a616e856a159873620e86425988842409897e08882c20b180f604080fe1d28a721928d5620484be5889d9a578474b0ef874a1928d562e98811409d5ca5c986065c78a720ef874b1bc9025069d62a25f9715004c4da01f8666237822e16385ba00493c606944db084964a08541a759888de01f866616381a625f8caa32d9c1631d82c6001965a56d401359885ba4f181a625f805a00484da08441a75c9874a06953c722b8a6623d93c6085401316e9662016821232d8cba32f8c763158d8200488ae77cca66779c8f624c5663210834e0d683665af9612597c0ae4f2401300497261d2c5ea5c78a7205d83bd004c5ba1d282c6004800a036817659885ea597562b21097160d382220b1962a03d800a7529d7e5b5565b01f866608b858e1d281a60d38011069d5ca17e9725004c2c600481a5592c8ae231889e014805a018965a199858e56dd5b617e96614afc2ea33d8cee6ff9c160848216001806221388ba59a832a592834e0b14167059831a4af5dc7024838a75252bf4bc81667718cbe3118caa70592be0ba8842150970e5e883365f888ba77997e60889def0579625779c8422908a4e2f49bbd593c8ba25d9de1)) (q (ReplayFast.packedGroup 6 0x4af81661748d560e6933257f95b20af82260ba95e657582a65bf897e03e82c63388d2e13d84b212d978e1139775579c0a203855d7572897e03e82c63388d2e13d84b212d95e611395d5174c49a0e695fe56c884220687ae2909dba6fd8916772825a0289bae2f99616510945a490917250398fe1f89d065088c9a03486ca35485d156cc3660d28d5676e89165bf825a0a980a25724d575e68d560a995b14afc49a0af81661eb87b211c840a4af963320687ae1e38b8e586cbe258552bf004824a12682be1ec87ae11c840a05991fb0e9881a1eb878e2e38be2454d1524404d5760082aa5e642bf092839a004966a126824a00482be35582660e697f659a81660ba91fa20696d248a84aa13884f61018d2a5ba96426ff88c201889c9355c01209282be0e692be59a81662068d5647e969a48a82ca57ac4e21018be147ec39a14f96690afc2be095825224380a247e96a64fcc2ae56f51fb0a5829259342bf0e6849a59a424b09285460af824a129849a0598012210976e29083ee5b091fa57a823658543ef24582550afc24a129849a059801228685460af91fa57a96160fb82365bc93f25b056175169603303946557ad4aa303949d4fcc256094890e02897622b095d20c982a259f43ef0df837257f96c10b2d24214a93fd0afc24a1298546210815e58582be0e3853e5d542bf21093f22879436303943d092c84276b824a588974e0f38a425f2831a5c1837e753424b76b816600482ea09282be585966a5d182ca5db95ea5d882b257480a209483ee5bc83265da8ad23738d2e14055eb0af82ca5db801259a9dae585824a05982ea243825676483ef0888ce234b84f612c84b65d5844e5cf42cb0af9dae585824a05988422909dba24596f20959dca47e854a113973e12d94ce503814a49642bf0929dae21083ce29095ea0af832e5ad42bf76b824a57a80120c683ce580890e0959dca0fb9676376837e0af90625a684b60b296810fbc90e096803a00b801a09588422908202206881608a833225789aa70c864a70e83ed580ddae09295ea004831a0f3832e59d8dda58096a557ac0120c688420f38a420838dda56d95ea586829e0a69726593837e77282be41897da12d97965df561b5bf9792580c37e29893f157ac01221083ce29095b624382560969dca02895ea0a696fe0df82be418978e12d82ca5dd55eb572837e0af906257984b60b295d556dd79a0a7829a60095b358a9601376d61a581829e0a6963258a95b1092ddae004884209283ce290964a376831656d9d6258695ea5824ddb00488420f38a4259281663769d62586960a09a832e5815d632109d4f4fc8a1e3049435376c2ea58e96e65cd95b60cc980625e8dda3388d2e13d84b215097e5592c31a584963a5b9836e5cd5613592838a0dc9611592d60a0df96bd57ac26a58155b75b9979a09a96b5092ddae00496165d196c20a19762092838a0db976e5dc96f1092d74600496c20a197620598842092976e2908aa247e975e510945a1b6907d092ddae58596c20249746004966a05982ea23f824a08883225bc424b3378ce23328d2e09284f6109842e12a85365d550331eb87b240c53335d3964a56d978548cc0ae094416748c8166004881a57f933276b960a09d82665869606126840257a9626138922957ac402126881a14d95ea13a5c3b20687ae7398aee0fd85354ccc84248c81664cc55ff210933276b95fe58c890e095825a12680a258682a656c55ff0aa82ae58695b212695fd595d5e60ab97d9570d5c25b095d209b967d570d5c2099827a56f55c3570829259b5233059884205796220cd8bd258d416705992320f392f14fcc84241d923a05094394bccc06300945148cd2f248c97a20598842595970e0df836e5f996d26fd93f1595d6565e857eb25d89c1595c31e4fccbd25f85233059884248c838e0dd83ce29097ca5cd831e2f4980548cd2f259597fa210923214a93f2050905d595d062147923330192350afc8420f39062290851e48c923a28797ca12c9735059d2f20ba816670e96565d5974e5bc84b203e82bd595d2f2059881a139965648a977b1268549595d2f200497a259596d209d82665e3969a1039779595d2f2059970e5e880120ba9d4e5f982223378cfe595977b2f397e9595dd6259a969a10182960a496565de964e06484b610983d9758c7ae1ec840e102846e6035d4f5e8801221087ae1ec92be6fd89165f882562f597ea1039d6170edc3a0d7834a5c35c3b5d583765bc5baf0aa82ae576580f5d5978e09d82a60aa964e5b441674bc813600495ea59a92be05984a65ffcc062ff94555fec81a6eb57f75a4974e09996cd5f4d7d20ac829a5a957d357d829e56f5797113964d5c5c90e192566b75e97165e5974609a829a59a571775e97d259f52f300492f214f97160e69d7a5e597d35a282760a9966e58a95bd5e5c2660a382925b1962a576571714f92f25e59716150967d5e5c5425d15717004826a0a6854259add7a5b0962a5745663) (ReplayFast.packedGroup 6 0x3c286be1b88f5d3c2cf721b28f59366c5521568f09356c8321af862a3569d55357cd5e366505327d8bed412cff262a99fe09b9a5d3c1c5521558f05376cc123764fdf1fb87613b2cfde0774ddb3768899389cbb220a4ddb3768c0a3ef85521d78b1e6e98be22fb8f4e2e784a63ad8e8a74181d61478c963478e260ec8f4e10683d613282ba3c74e272c7833a1084ddb3008fc5341c10a3414c8f18884e11ecc71638944eb2408996226424b004824a3b282ca21496820afc2be13a97060c1967513ac2f259342bf5d3967e0be96f1092c2ca0af824a12695c213a806e214881a14f87b2038922a00b914613944eb00482ca0af824a129881a13a8dda4ac83b113acc064a942bf0b28c8e0af890e13a90331268255376d3ea30393dd355cd565d34c8f0288c8e1268251323c2ca59a49ab006802e04c485359288520c183125da485359f830e5ab422f01f88de08b47b35a697a20c19755174c84264042cb174881a4858506139922a126903276b82021eb87b211b83f241491f20b28dda21496fe59d829a59b829e572972632388ca5c54853206850613991f20dd904a21480a2096890e26a84b241849ab5e197ba0a79691214d3f221482fa578829a5e1485321096925ad830212c96ae5008ab228794090b2c5d2206921614184e6004922a126903276b87ae1ec846e489840a214807a6ee88e22fa950e0b245d317485422109ded174d216004881a17489aa14e84e658697a126ac5d2485801226a91524da837e150970d454c9aa1749216004884220687ae1e38a427078aa659b8be62e593765c1972e2f496be45453770db93760c096ce48996914dddc1e5b892265ab536b5cd97ca0be83025ad93ee60149ab174881a26a920e2f88b1e4d9d3325158c0a51453333038c12517520f4bc933251649ab485904a20688161eb878e4838b8e2e589422338b1e2c28ab259b89aa4b0965a30181fe3c788994b0cf2a3cb8899483c8424838c0e48d9072488c14250d520f210943e48f814241e504b210881a1eb878e2909c1e2a98be62e587ab5ff9615174d2160048842483853a412813621087ae1e385d21ea837e58496fe4888b965c98b6e28993bd488c90e488825a3b29676028829a57247ab5cd836e5b987aa48896b656d8ec9488c90e2359bba00682591ead79a21087ae1e398022e58b6e4ef814a48845d32108a427078aaa2a98eca1ea85d20db96fe0a197251ead64203f93f1174c81a2f987aa1e39c0618392265b892c25b685d25b552272109365483c01248588425c3920e5a692260df836e5f996d24d9c9160968a4a00695f5489c842412520f00488420839226412d36a4838142412522700488420df836e5f996d229089162a98a4a3b28c8e0fb849a4fc52170049216264939d485c54220687ae1e38be64859dae48996224d982ca5ff84a62e597722fd97c94d9c38e0e097ca76e96cd489ddae485854248996364d9838e0e0980676e96e14d9c81a2f987ae1e382ca5ff84a62e597722fd9805489ddae1509216414881a2f980120c492262f482c9489d2265819c0e285960a0e19639489c38e0e08a165ad9c0e5b942cb0b292425fe851e50352172068be615080121eb878e5e897e22f492160c4810a2859dae5a682d65f9962670384e25b4840a100838a2e39615485c8424dd93c24898a2605297e6589921326784fd414c012484920e414851e5fe9365484c01214b92125fe9215484d20e14992115afc8425a9c13e05192815a2d5a230195ad5a0c10a451566f59b97060bf97c159bc2fa0c4972d371c9aa2264c6f0248c6d07cc1f23714ce3578969209b96cd0afcce20af565721c82dd593c2ee5a4564b5f0974e0c29691590d64259296a609a96dd592c2860a7966d590d6c65e482725a2563323a9bb9586d61a5f8982e5c382fa5a693ef01e93ed586c3020c4970e5a695ff04282e201e95f72189bb9576c10a0b555d711095d3243825556fc1d672555b3235954301c9bb94fcd7d25a295da0a897914afc87228251fb19d90d1355d5e20a49691338cce257d82925a94ce30a593f1174c84220586b6191866a550955e1b2950913ac4ea174967e0a695d1174c2a60a395bd13ad7465a28292576434718180e90b4c2d251c852a49642d3147851249442bf59f95d20a89761092c24a5d1967e09a96c1092c24a59b828e5b1424b09d82665a2416725e82c5004c01209285d20b481660af825609484ea24380a214f96550afc2be05984020b485d2092801214f881a138922a5b4827e0d683425f697e65dc970d059c2d2174824a0e68012059980e0d883520d184ea5b196e65af82aa5dc96dd13ac3620fb9d89059c5d214d801209282d20af816620691fa102832213a42d317482be07f81662068ce235585364af840a13a83260b48be6585945a3cb9dd64cccc1251852bf05982be3389631355c012059824a0af85d2338839a206980e48a82ca13884e610283262fa4ce3103881a1299619174c2be0c88012092849a)))) (q (q (q (ReplayFast.packedGroup 6 0x485871212681be584812204a804e16c9c4a4c1cade2ef8aea10652fb050813e50f514b1b6904720092f9318c59e19f49eb2fd8685200c6da72b46cb2869bc1073c9ea2b3417f16786ca1f881b2032814269188020738c6205f48031f881b2032936205088025f950372508b4e2e585462b34f2b3fe86fe469475b40d80ca4c146832528b9510ccc0e1a09d8a1a0875a10c4d0b6fb8a391d6dc7276181b23048c0651893ae3268c8a58694a510cc6823039d7675e8bb26a99ba62f99c6a2bc8a020ec87e206c8c124cc9596528813e14b93ae0e88b463258c9a327893e3428c661d68122452817a0f581ca10c468330398c21a08bba12987663018ffa45c91ce3a6852e1f2882e71391c21b69cae74c4bbb30191e51a0d8c21a084a63ca853208683ea3bf84e21198b0a2ee9d4d3cad8c21a08c0612981b23ca8e6e41f908e713852e749814a0798c9a3428de24114f2b1d984a61f881b2630944e3ca93ae326933a5849c4d4cecd0a5238de24ce4f2b5108f2a713544f1b681426918d8e2119d5620094925139c76289992d691c6da0588d6272b8bf66cd576315787551a0cc0e7588c061f881b25198fda3f5813e4eb8c9e0588d6a36386825619762691883671595351a0ca261b68681378c47e3785d8b4ea9c7254ccc1230191e1255cc12301959a2559531529c7e230194a67549359560cc123019581761cc1230190fd75ecc0656bcc1256b557f304957d75dcc1243e55873019585758cc06440483720d882e5675d530319d51384c0d23845d5311f81d1713c84218b87127519c4e74499f625389ea2e288e619a5d4f1268b523bf8b962c993e9749cc064365c4f2ee8a2e7135d1300e804615581521a95caf358816205081e6078877e72b5cdb06c81e5735c4a61525c4f210862e1c497866fa47bb1ee84756fdc9526fd5c3b01e977d707c3a60615bf72518899458d1621045ae36e59ae20bd9b1d6f1c9f21c68669584c20a584475720b87556f0c1364dfc62e4df57631ce884218b871275197614abc8424ab5baf210862e1c49d466f589ea27599f56eac14a4365aa72ec8b32720878e6a95b3b34f8dad6cdc6da7445aaf05a99696a9c73a10e876930dc1d630d470f18b870e74b47ff27c862e1c49bd675198ba6179c8d19fcc9e0588d6a36387fe19f5a8f2109d4667d439314583915d8c5825d85a471c4862e75188421689c4a67d89ea15d9bd567dc89a1888ecd673c80221143930e882ba0e441db0769d122008d62363982564bcc9e0588d6a36386814e4d1963fe91ce47081d61b68ec930dc13e4e4467319c8c355abcb325ab8bed4b9c48612092e507adbc607a5903487895d63ac8ba0854cd33618cd161ec916192580f32495bd601ccae08758030c193c50cac27a0ca57ff04d9bdd10dc1ba14884355fec88a28157e706c9bce07657e3026804d5f6c1b206e917d5f4c05a08754235088562513458b19785895f0c07a042832257d82dd5e6d442050907d5e5c1d63dc57936ea863d5e3c0ae05457871e788295d1c14218a97455dfc32259f57770ba9cb1166c59a30d576f2cb8b0e22657470799cf65d1576b269863d5d8c62220a57471b1867d5cfdafa0c69ab12d0c5562d057370478e015cbcd7a325572718a94015c5c5de259456b35285695c3c91a098521722388861569215454c87a155888615691515c1c86e21f895d5bfc01a04c56f30418feb026815123bd1320338fe9020c08223b55eb2ec853e57a56eb18189695b9c106054486721888662ef56af1da92ba5ab8d655b8c25209580b624645d704682e516ac5aa175538b21993895b7c51e14a94695b6c5ea6f04adf2b78bbd5b5c09a03856d321888822cd56c70c6967d5b0c8e601f9c5d114c45611487c1585c40e58556b71e388295abc8da23787695a6c4ee462567f042813159dc51e14b9405585d2ba585566f3268c8a4ed566b0cf8bae71e565b3809c99593c3ce152564b2768899590dcda08b861558dc0a203a4d3b36986f234e56271aa86b21688731586c49a14c83ea15284667548411585dc2a1da561307f841142bc6e242b417f072817d582c01a0078151130da024919aa512dd98264b82fa65344b312c9ae66ce84b66d844b312c9ada12b9aad12cc4c212c9b35581c86221c8965572c20a0808471570c61e18488d271755b7026806e03a46c31bd86ee1b090cd500c73620e8d794fcc4221048ae20ff4ec33b08ec6013464b08086494fac2025c553c70a593c54edc7e64ed52470bb9245486c7d248653df06e9d754f0c90267d42d704482d5086c49a63a41ef07b82194efcbb24ac463b1ab86aa16c8639175c73a17553771ce936b20a81170459cd5357c4221048ae22cd464f1bc864e3579d554a9cb1e2fb52271f887d63e74ff33fc987a0a282a267352172ef8829454ca3a1ac504b3038e953fcd90e6a3826e6914dd73fc904a37599c60a49871451c0c6713506371e833d389c55a1cf8e253dcc51e7494f5b1c48d993c2c6b63c18d9a) (ReplayFast.packedGroup 6 0x6a550a767c9a2e0bd99d940dc0c61f59bce56f4c1730594593f3cb6e3f350330a6828266f4fd769e826a6894fcf2d99b8d3bfca2e74b465716786d205086551a7c69e0574e570d68a29323c4a22d4846d0b3c2ce013421b14c84a663d8b520fa821a3bf8b962c9890e3234e534378e563948c063048c0e43a90e24dc90e53ebc9f64a94fa772a88993e5cb526294bdf1278bdd3dccb262328b89371c3ba33d8cca7714b031cf8742207882237148ef22f8b011d6c8ee1d680d203190a523bc8ee4664f6f2348591161c646170856515ac5ea16143df22e806215a83dd312c2ea2824b031d480963128b013dac0ba0964c432188a391c2ca5a19d87092b5cad60648c41111c79a1118b9b2e6826202d87c13d6c90e40c456b32e875215a4f5370089c93cad2de4b58c1a4b842c30b0821d3a4c17219d906d39fd2922ff929539ed1da385cbfe4754bbb3038bb9383cc0e2ff90f5007c02e00780e1381ca5e5fa4d9f29697e92b9cae6018806a6694ae766680666884adb2b68ae61074d7322b821d0b1c26a087400b090800a0b14d6305281ba0794d5320c86f26094d3f3009355318c09a4f2419f064819d2e7c04600a81312cec0420098131239c8e63594b231fc87312c4c6361ac4aff4a48c0a4a349eb27a8c22306935927ad356307935d269cc064a8495747f8c1a482494b20d9356304934d20dcc0e3029349060d3e6060480f22a81f21598d3e331480b2319805201c9a20b847ff264898a13947fb0248356090478367b9a1209f99b91dfc9a20b647771bc9d224f7467b1dd867a35e468b07981e21df8782202880e1a28e162fe474f363874d1fac5c615947db26982dd1ecd1621064773048812e45347573d687fd1d3c1e6078877267346cb327992e35a876e1a1467f00d8042054439304f8391175cb221fb8e05173c7ca1d545b32d59d1d160c9a6175457b11384ce1d38afe0b945771b48805157cc1e519417f14781d605086da05f403315d803212994b905fcf72724867d00cc576301817e1478ba610c803254c857a473855e413917e5f69bb22d19392329870e3878a1a2fe455f20b851e2e981d64698f2a1579c563b291c236387820588e0e2fe86ca078457b1d98575157c7da07587b23dc403315d8c0605f851e2e98c1207587e27418c960588ca624f8d8e38780323f38fd21d9895656687f21cd882e7558d7a1ad86da1899582129870e2868bfa2ce8b8e2e58af22c28b262528756226855e261866900cc17e15d876600c87f2256857a1c68f06413895a7418ca638787e206c8c061478ba616086da3e5948e2d18bfa1298a1a63f8b8a2af8b4e2759c31160c1623638c06755944e55c403305f85761d99d060588d8e3268c8a1f881b230185b218b8712751858217386fe0329d560748fb23eb847a70c80ee00c45cf1f89d0616c858218b87127518c9a32281b21738f6a3db84a61068b8a253931222680c60fc81d211f9479173cf6a3db9c3116cc16236385b21bf87b2755957116cd51a1739521160c71228b9c4a4df85b27464577304817e303858215d8e963a491de1ff933a46f81621b68d8e75591ca1fa91a21dec7da1ec4577160817e3048c0e7418c9e0588cea36385761de959620b9d5671586da54b957e6f7870e04b813628693e20e493311decb322fb86661da457705f9d06325893e1f881b2160851e0758c0e62e89f22098bae2ea8bee2bc812a2cc877a1c69bc6366855e15d87563e987fe226956e25181421b69d1664b477b27c877a6f5985e164477b0588d8e1de86fe1ec8eca55b477b5479516173c6da7554583301817e1478ba63038bba7418c9e0588cea363858254d87ea5679d561b695866f7870e5198136286839204b83b1160cca638781623638c9a35487e206c8c0e75e8c0610c86fe0329c561fe88361ec95861c48582367876a1e4855e6fa85ce286859b1de8bf9160c58218b87127518fda3f58b1227a889a52a9c4a2d1859927ac73a48592ad1ecc6fe0508c6105fc4323038c12301817e4648e7e39e918e46587fe50f918246181421b69d563638d6269188021df89e905fcc06304843206c87e205f8d721fc87ea1ec94f253590363639d56528870e2868f523298e1e721946e14a8b462fe8b9e71b503730481623d4d3ae50247b310c817e06c87e235c87ea1fc871a2568f061ec98ba27c8bae2fb90362af8b0604a8a4a00d80e244247b3413895a1fc8c06537947214a8f523639d561b694ce15edbde1ec910a15e96d53d4cc060589a4607997fe5334d733018c1210c8c0e3d594ee53d98ba27c8f522098bee69187ea6f18af235c9762536417f06c8c06304843205f94a652d94b253c94d620b936211e94bb04b8b1e1089c222e254b730194b627c92a552dc1b252e94de1bf9d5636381624eb940d529c76605fcc0630484323038f5653b94f652d817e3d454931fb9491528c7061b694c5524cb1a3bf54431e4988950fc9f27384f533d487fe532533b5e59d0646f5217210873a)) (q (ReplayFast.packedGroup 6 0xec459b15d817e012859a6308c0e3e0459b00a80460ba864204c457701285761f9417f012817e3038f4d15dcc0a01241db2ff8fc506ec40a1da40c315d80d2391404b076804a05f8f4e0308ba23ad8e4e166850614c8f1e3cd814a06e8b467188bf9166c04a0768eb63938886011887a00e815639781423c78a4a14b998d076c04a3938a263c740c3076804a3f1817e71c8f4d012c59a0768e4e1b2804a1b68886223887a21a8c063b1868a4b0404b1a1803a01181561b2817e3938552155804a1c887f2256861a030878671c8ea11e1c5521d79c721b68f3e3d19d563698c6a73a404b154875e1b68f060128142664962e3898f3e3d185623ce404b2f085523aa8ea20128ea615897ee38946871ca803a011815639386ca221887a28d86860508d691a1c6da221888e225887a21a999637686863ae474f1fc86191cbc3ce73546cb3928e4e1af8e2e1a28e3d03cc0f2609468b0528a2614b86ca1a2459b221888e225887a21a87861668c0639c98c2398468728786da3018bf64118f89166c59a1e1843239d459b076868600a803a039878639386da10c8ea6032872e6308c06166472f393888621e8a361cb8eba28799051a1c786221888e225887a21a874e10c86851e1c17e39080323a8474f1c68f05078c14a07841db3af8e4e05f8f56011803a0558e6a3a58fbe0768a1a1d341db06c81421b686ca076474f39a81421d3963a3898e291d3ca263c9417f05f87861d3951e3f2474f1e1817e3938e8e3a78e963ef87e2154855a1479d060588d8e3d78f863669bc639a86b61d38f653a7c78605f8ebd3a3c78605f8fbe38acc063f64bf306c90351e1cc0e3a287863038e4e2cf9d063298e1e4638f1d1f9cc0e3ee47873038eb519edad26a78306678465727d83b118ac7e6121943d15dc0ca0318ed505fc7863938886223889621e886a15d8656376817d166c0323b1417f1668e9e1f887663b18fb220b817d166c5521d7859a3a38fa21f8882e18a4657301857518ac17e3ae459b00a804645692a515dce4e1e18e8a15d8f423f192a63ad8ba65e5862a1668f8227c8fb915dce2a3a287664898e8a1e18e4e3ad81d614781b25e5867a3cd859a3ee904e3d886562fc8575166c1422e9859938ac83e3e3459b1b785991e1ce2a38f467b2d181b214781d62e99d063258ca63878bfa19e876648987863e74e2b38b8e5e38a851a0758c1206c8eb1398cdda3984eb33c28c0639c4d6b221888e225887a21a86873768eb9012c55200a804a011803a3ac875e3b0462b18a81d65008c96741459b3298e1e3278d6a287851e16686853e3c7663e74f8b1548fa21d78fd13c2c5521d78e623948f0a3b24f5f1af94093d0c5523f1875e3e74eaf154855a19a4e4f3e38e4e3038f913a0c03a0964e4f223804a12995223e68b1e71c8e4e0ff8419393d5223e69c723d08e4e3e3952e3e29c863ab8e821fc81d614781b252d8f5d54bc5521d78f9a548cc063e3551f223889621a888621e8dd9546c82220687c1211c97622e89be7009d71060c182211551765b992a0a69821537c9ee59254db3039451535c40e2e1516704196fe4f25123459912203292c5459c0c6033916551ed47a154875d51ec7ee51e54cf3019601532d84209e99bd531c26a6bf465320a865272c51c32c391c11e1c7361e1480338c89611dec6061cc474f050877a200874d3bccb4e2508b952b2cb4e2d28ace7578ac9378c1b637843b35318ef21d983b1531d1be0ec54bb70081ed52dc6fe3b2477720c87751fac05e1fa41cf25481cd52cda6a0a59a51529d0326194d631488d61528da56655836e6a5549711083ed523c7e2521c1b6754547b1d78b1a6179cc94e0c1b637893824eb443710d93824f754731c59d2d51bc8ce2cd8876259544f1bc9d4150fc0c607597e5502c83221153fb2618a9e73053e72618a9e28253e319796d94e4c8d2359537f23e8286024836e4394057072805603753731f0844a5c346cf23e828a24c9da21b3443b01f843a72c40d7022805e22d85c2161816e035533b12a83fd203c28a23e85c601788b620381f226c9da5025c06602550df0ba9c05027c09e0384af709c88fa0249da924dc5ee03948c323085c60a890de32d8cbe30e8d822bd885624d52bb01f858e4ae9c5d202c80a36b533323e90e5493cdae32b8d71491db3a24e52171d480662b551cb1fc9ced167c59e1b48685470cbaa73951bf2cc876a5ab86662fb51a32898bf9466c13e078c52e078517b30d86f27485087421924e5258032525924e45e81b25218d5236381624eb93f9463c51a2898ba62fe461f1fc861d461c69629044672359901082c20a0808465460cc1230093511fac8aa1fa51632158245442c26a0a7829a64c994a58a9815002c8fe25f837200250eb6b59a7e0db997d439c242768892d353c9f6742457315c8669316c6e2755415b30190f1010c0360108159035cd4e31680d5438d79220a45b717880a616d50df23097d118fdbee1a3863d429d0a64db9246) (ReplayFast.packedGroup 6 0x2728cbe3118cba35296f21ad97120ba881e1e786a60cd972a19a86461598d9e16e97322a98e75091c1f21ce9d3e5c488ca233972a5ce80960ba80ee59185ba0f741f307c823a5bb41f3571805a02582ea00396fa0a4821232a8cbe32b9c423608cf207c971a05d82465cc8a720b183be5ae83625c295d65c888ae1729df1091d5c607c971a05d805a0a4821232b8cf202582ea09197222a483c9091d5c607c971a05d805a0a4821232e8c561ce8902091847608080265ae808e03685ba1708f6e5c4424757181f25c6805a0a4821232e8d4a025873a1e7878a5ca85865c488d201f859204b95c107cd5c601682920848cae33c832a07c960e05a82460f696b9091c0960ba83560ed41f357181f209197220ca8aa216e8e190cad5c607c82465c885ba01682920848caa71097320b196ba243832a10a8a5e5ca41f35718292016821232e8c5607e960e07c9722123842e10a8aa24e8442b5c895c610a973110bca4e4e8842d123c0960ba848d07cc292016821232e8c5607e960e32f8d8232a9c4222b9df25cc86965ae808e23e81f203683aa24c448f190865e221971110ac05a0a4821232b8cf232a9c4202582ea00396fa0b18dd25ae95d65c243db02582ea00396fa1a59496583970a0d783b50cac8ca2ab89610b1c35a0ca421302582ea08442471ce82c5025c09608ec00e15196f9025d6ee5c083060ec400f083800e5ae82025c082465bb83060a38096243823a32b8cf210a83b632c960e0d997320f684771d0873e2329d5910ad6ee10a8cb2583442f29b973110ac16a05c95c65c6834701b80a20d1423b09196ee0a397020c18212085823a22e9729025c2465bb97020c1820e02583db0cf83b108ec73a01a83d9025c73a08b823a57197225c4800e5ae80a201b964602585ba039409709196ee0a397020c188ae0858cba352800e5ae82021d0873e60080965cc973a2459d5d08ed72209196ee5c083061ce823a17183db08b9711091d70200396ba08087421cf83da5cc891603f95c6091898622688ca23688de5c8973a5c48b6a2f388c1091c00e5ae83da5cc80fe571829a0169702393821232d8d1a091842a574424700396ba0f6973203f95c6016829a5c08e4e0848cb630e8d2e346972a10b87421d19722091971211d973a2da8bd61c7848e5bd44771ce878a5b0807e197986e74a424700396ba0f6973203f95c6016829a5c08e4e0848cba3158d4a5ca85c6161971a1a5960e022824510bc00e5ae83da5cc89165c0842e39383b20f38a4110bca9e2618a3d10ac42612281ca59143db2fd85425c242c716e85c61729712162971908ec05a0a3821232e8c5600396ba4f181fa5cc9d8e58341fb022816a036400f07e823a10a96f61d084261d183fe5c084aa32d8d2e00396ee0c184f1003c542003423b07e8cb63468caa710800e09a848a5918e6a07295c63a3960e024823a0d585425bb4247223964507ec1fa1ce8245003c73a003824723188ba5c4822e5ca400f0038cc632b81fb0b18062591400f5c2842e09a873a0038c2a32a81fa72f82465c8884a0b1806a016971208cdd3e57141fb09a873a000808e0b18d7257188c65c89d3e5c4400f5c0970a10b87a211e87a608c847609a88221d0874613983fe5bd84ae0f681fa00391613a3c06e1cf874604197e139dc7261ae971939ac47a5844e6339396aa0c09671393c3120be9729392d65207295dd391c78a5ad4e4309b8e3d1c2c16e191870938fc8fe7718cd228a4c432178c4138bc6fe1c1950138ac73a20a4e2700e80460544ddb1f287751f3c7ce4ad4db74eb8c9e319817935bcd6e1bd86ee42a4d6f427870653f4d430fc84712d5c1ee1e19b71298c4d620a470b16185c23508d6e1c245db2d58db516dc5a617685b619a475f1d79b2a29d9b2d1d7ca562989b25173d79a04f9ba9154c55238a8f25154cf1e0128dda28787123c4883238f87163c385521568556011803a389875e3c585627158d9224f85ce2bc81521ac8a9a2fb4e273898f2d38acc0e3c74e273018f1d376d51e3c8448f12384f610993391a5c1061a59d7d23bcaaa4e847bf01988ed111c7be1114da70d98e91221c06a2214d9b0448fe922fc8be4854d6b20c944d161c8b616141670bd816518dc6363bf409722f8095287c55a2874c6b4548049045c81e0454c330ce93ed046c11a5da47db04687d92fedbfa21c84fd28dc20a30c464f20c864d287dd1201248971c698f916ccbb616c488f07280dd221c8c64ec81ed21ac6ea1c089c120dc07e08b86664f49d391e1c8ba6e841670d280fa0594783684828a66e46cb46093491a2c68a1b29bd20aa82a661c46cb1a2986269482ae69a468b1a286ca09e827e63146cb1a2989a0a29afd1a2c2760a1828262a46871a286861e082760a199fd1a2c68a52c828e0a79a5d1a2d9ba66d82aa67146870998272531461f1af90d1166cfe63fb91d21bd91ad15dc8ba75c41db20d935505fc7b6187404b0128c0e05f81da012417f05f85761668d4e))) (q (ReplayFast.packedGroup 4 0x5718e8e583873a1d48e5205c971a0ce866256c9cde5c885ba2da87bd08ed73a2f39701084c2125c0800e59c8c322f49729084c00e59c882230c8be659181f25be80965bb87421ce87a21e287b22e5821258a95c60a99329084d6f65be80965bb87a21e996ba11c827676741f30039672100840e5bd973a02596ee5c0800e59c8c325ca830e2f583b21ce88be5c4812e020409700396720cb800e59c8dea5ce800e59c80967089721025d646003967270197121d4879e1e28096249861a571873a1d6409700396720cb964602596fa00396721ce87a21e2954256c9c0621788ea5c897125ce8b921d48b6a4d0828659896b9025c00e59c840e5ce9646025954270188e210097125ca97025bd8bd622f4097003832e59c400f591800e5be854607c823a583806202597225bb829601b821232a9c420ca95e65ae432b23e87f908ec062025972207c823a5bb82960848cbe360806e3a39c5208085ba5ae8a8e091c8ae09c88fa24c409759181f2025971a083c60603b409709181f21ce9d3e5c4800e5be8096083881e1d0879e1ad832a5bb833e0d8960e1a9817239487525ce8b7e4f08b365cc89f629c91f90d8d6f207c432b02582ea07c873a74f971201a88c6) (ReplayFast.packedGroup 3 0x21309f832907cc44248c40976ce8931003c00e59c8c32591800e59c8212102973a07c96fa08e836202597121d488221ce8bea47340970039672102973a5c080965bb87421ce8746020822e190865e5ca971a0c388b22a189ce3728dce3458d2e13d84aa0ff842612282aa0a982325c843635ce96fa02596ee003967207f88221ce87a21e281ca5718e8e58383625c489ba08b9d3e17b8bea5c88b925c68b6a05c91010d8c1ca571973a003967201e80965bb88221ce87520d88bea038934602882765ae436302596ee003967207f81ca))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,5378642594998538279),(3,55399466),(4,114349),(5,7154040715702963204),(7,71305),(12,27540078097),(16,54085263),(18,105667),(21,4758338403678032390),(32,28507736741),(37,5858627394517110824),(39,39654020),(48,13770078564873),(53,3840672102620681),(59,102537),(60,29493698797593),(61,62738054),(63,62738057),(64,63037151),(69,16453804856975),(70,27702433451),(86,33318826000),(87,105615),(88,211743),(89,20493046666767),(95,8777913554014856),(96,1750639675715887630),(98,24268725297672),(99,17075376607974),(102,3501067281795452036),(103,18973426985476),(104,14315832778760),(105,13150567093924),(110,28639848101),(111,93843),(115,8495198404711088),(118,33348968488),(120,19664385883674),(122,13479879285156878),(123,20075359784997),(124,25684168335),(126,4758337853920645636),(130,25549696675),(131,61186697),(132,20217631886863),(133,20079520534565),(134,17137237061282),(135,20079519484420),(136,20493313791503),(139,62236869),(143,32275027111),(144,10351220965264902),(145,12674084645129765),(146,114340),(148,47795846),(149,60386471),(150,60378758),(151,16868545252537),(152,30917873286),(175,15348110280749),(176,2003119425784651268),(177,20218437193225),(178,114353),(179,1792708966340283141252),(180,17342320408639),(181,25009673871),(182,31455795371),(183,31452124810),(184,16105367230090),(185,31455794826),(209,31327604361),(228,5444222691562503697),(236,88108),(248,34022742757),(249,16178928522411),(251,62745767),(255,16655125669522),(268,27563704863),(269,2127673134846066193),(270,17209720670892),(271,17211737089229),(273,8107689538571927),(276,4006810751191576243),(281,2291727934025726773910),(282,17136296482978),(300,8316592448919611),(301,4257390680574286350),(302,17074704732902),(303,14183077026321),(304,4257602202076471341),(305,19735533097489),(310,10351222039006729),(314,4530145099213014178),(319,31452124815),(340,99886),(343,8883520332415534),(345,11406618723912196),(346,8213655246444741),(347,16317162804901),(348,8318177032639689),(349,10281332988987913),(350,25682597543),(351,55939717),(352,53310635),(353,11407237869474308),(355,15695473642116),(357,31858448555),(358,32265773592),(359,11759150042456590),(362,8670639898832007),(364,32812922551),(365,4258660143545552521),(371,17344989511183),(372,32274497233),(373,33480354509),(374,4457805617201508002),(375,4439755275993715350),(377,2273154701721233337481),(380,16383207117454),(389,15970888681608),(391,4330711332547762704),(392,8847113526539938),(394,2181820919266419214),(397,16592989691593),(398,2198916836179791387780),(399,4313266633565116042),(402,16661580728487),(403,3806589403564049),(404,8811376986642564),(405,34020383276),(412,3885168428410612782614),(414,3753199043803634218),(415,83599),(416,8777844702417592),(417,8175442374248489),(418,8175442374234153),(423,62754447),(424,16383207118022),(426,16383207117966),(427,16383207115918),(428,16383071587470),(430,16520376848465),(432,27678515789),(434,33885831208),(435,1034912703362023300617),(450,2003438906652758532),(451,31998188233),(459,33483488429),(466,29986481829),(467,8776878598490248),(469,17418428455586),(470,28506630153),(471,8390129538359856),(472,56732356),(473,127701),(474,64072388),(476,27564537522),(477,1750498178957590033),(478,16524002039945),(479,33737496747),(480,2143142813759340562441),(481,10281332988987908),(490,66187310),(494,8669056259419814),(499,11970670339856969),(500,55636569),(502,53303467),(503,16517670682682),(505,32263434864),(506,22279223282185),(511,31871302843),(512,17418301066440),(513,17273598334602),(514,24817002629636),(515,1967268544432590345),(516,14162530935311),(525,8354667072948872),(529,1145719658164695091721),(532,16247773284397),(534,10316724192172072),(537,33888783034),(538,3359274727278951815185),(545,2678969353654309),(549,8777501773238960),(559,8536936703509),(569,32936923333),(571,16452060013199),(582,8142874722520726),(589,14388847512708),(590,12674635349135400),(591,213845),(594,65134632),(597,33854607390),(602,33349030600),(603,219929),(608,8283611405064900),(617,17350625640990),(618,53565575),(622,28506688165),(634,17350657098280),(643,17349582624940),(645,62740651),(647,106691),(653,586227236880787430946968708),(656,63037134),(657,29941047823),(664,7825388855981739),(665,33311448104),(670,65035304),(690,1178151849150684171165858),(692,12815647582245420),(693,2237908869945502212),(694,64874148),(695,17351061132474),(697,26349697029),(699,17212950832818),(701,1034912703362425965071),(702,156459),(703,33348960286),(704,4295746193206367394),(705,4566420599288202402),(708,16386830994574),(712,17143418954444),(718,53565603),(720,7085755747341444),(725,2697482933075846384132),(738,33484296376),(742,4439649723683007655),(743,53577388),(750,33887928856),(759,8918789685604002),(764,785105595571998831121),(766,23130361487),(773,17333578154030),(779,3322579573783420494376),(780,121509),(781,19661701529105),(783,59857061),(784,63037157),(785,208749),(786,8460567284127789),(787,17074705257188),(788,66083880),(789,207625),(790,24202297252425),(791,199439),(792,54075017),(793,217873),(794,63014542),(795,1034856863838970322959),(796,203541),(797,204565),(798,59859621),(802,215833),(803,17136699139222),(804,181023),(808,219935),(809,221983),(811,201509),(812,61165199),(816,12674429190720552),(818,203559),(820,188199),(821,32275025067),(822,17074301002407),(824,7857544456337449),(826,217903),(830,31320526479),(831,203571),(832,159513),(833,31455797931),(834,16524812860626),(836,20150927780904),(837,203577),(838,204601),(839,213819),(840,4566455576955542178),(841,201533),(845,208769),(846,12426759483957768),(847,17074675314728),(848,8672079110818966),(849,16524813650120),(850,207685),(851,34020357805),(852,24202295128593),(853,7858231651104809),(854,7434744929869),(855,8883534853927076),(856,19664387989023),(857,30655221957),(858,3418182885061137),(859,14045646463560),(860,20080190573060),(861,174879),(862,14680279306769434),(863,199535),(864,208745),(865,208751),(866,201581),(869,32123213450),(870,44899977),(871,6561154026619312172),(872,4293623424367744527),(873,14171131634191),(876,203625),(877,866346927204342792),(878,185097),(879,23130361477),(881,1035018993563531759119),(884,5480325432886974504),(885,8174891275718697),(886,1750392625841323537),(887,16177317121166),(888,21310432104985),(889,55939780),(890,64316069),(891,32275027177),(892,15283954734730),(893,151333),(894,10782245783102983),(895,1145021352219998379661474),(896,6838365632402564),(897,6561154026617987628),(898,4439367835577029255),(899,66122256),(900,1750639125022396953),(901,33318813720),(905,99983),(906,33612737226),(907,4330647011117537297),(908,66441957),(909,85641),(911,1035021001272032513551),(912,529930752651280512196105),(913,65647306),(914,14518078960153),(916,55617552),(917,3377775690885187002919),(920,8318034482592301),(926,33887928344),(927,33887928350),(928,60393127),(931,28362481289),(939,31730014915),(946,1750392832935080982),(947,33618246858),(956,17143556845752),(957,25147043504),(958,4902734448390578702),(960,65399016),(970,33887902760),(980,25096042334724),(982,61174439),(983,24202298039885),(986,60395175),(987,16040144767620),(988,33482459832),(997,17136700190358),(1001,1182827828099308139676834),(1003,34022482605),(1011,16798722586681),(1013,3752846776486359593),(1015,65383108),(1018,37557385),(1020,4295601049061874729),(1032,66187304),(1033,33318813736),(1036,5851883828957705),(1042,33337164312),(1043,33483494071),(1044,34021171885),(1045,17418428455620),(1046,9573384530959368),(1048,8319617181244068),(1057,32260022326),(1065,8315629300906029),(1067,4330500226315229712),(1079,51726893),(1080,8812203231255756),(1081,567718890720012741398022),(1082,4185333223974271023),(1090,3067447850106636814),(1096,26855612937),(1105,896327230841352891409),(1106,3418735867608593),(1107,13081846044810),(1109,1116289698016074628627501),(1110,17418436285572),(1111,16517133811766),(1113,27702417551),(1118,896327513761860304401),(1120,66118184),(1121,32275014287),(1123,26266698544687),(1126,19660086719505),(1128,13448829772528687),(1132,32126884011),(1135,129749),(1136,66447031),(1138,8776878597959816),(1147,47742504),(1148,48791080),(1155,66183214),(1156,32123213455),(1158,33341616724),(1159,8213862748890262),(1160,7254583902216719),(1162,48852031),(1164,47795855),(1169,11443182326026280),(1171,24821834467844),(1193,66450156),(1194,156453),(1195,33609588429),(1196,66450645),(1198,32808999109),(1199,8460566881474732),(1200,4548159153722423342),(1209,7190135111184921),(1212,62978606),(1214,8739896604500495),(1215,7262026288369704),(1217,17351058224312),(1228,1108825958292836601350),(1229,2301059674753244688546),(1240,1750638641696484369),(1241,65134638),(1242,8812546828638351),(1243,16240626391589),(1244,2051487104609277521030),(1245,8812546829424783),(1246,33871688250),(1247,1108825958294313782799),(1248,1938375791358481),(1249,42799748),(1250,16731107334316),(1251,34022744749),(1252,31326310597),(1253,32244023312),(1254,32244023320),(1255,61429931),(1257,271296174662301883736263684),(1258,17074673992216),(1259,19660086717457),(1261,9859944751049745),(1262,185125),(1263,66431675),(1264,33348770537),(1266,54075014),(1267,8493750992066186),(1269,2227092236094366900367),(1270,17419376644838),(1271,19661164658193),(1272,31327619716),(1273,8425382100427436),(1274,16661581514919),(1276,12806566529170),(1278,8883330178441900),(1288,4547101271830858286),(1296,33481133752),(1307,8883537141147848),(1308,16593392080073),(1310,17419511114402),(1313,9857678891561489),(1315,9858297366852113),(1316,34022468279),(1317,32128201383),(1320,3176526907431739439),(1321,2996169743513440806),(1326,25091881586725),(1330,2996169743511343652),(1331,33887928878),(1333,8777844836627109),(1334,32244031534),(1335,4367980190405057186),(1342,27295045803),(1347,32811105917),(1348,16040145817797),(1349,1921781813005000921614),(1350,17281662946454),(1356,33885831704),(1360,30646815369),(1387,8883536441438305),(1388,31317904009),(1389,52502153),(1391,19662107328025),(1392,1996074744839839223940),(1394,16929735394966),(1396,61172903),(1397,31322895015),(1398,48847019),(1401,43848324),(1402,66418361),(1403,4439367835580964490),(1404,61165190),(1405,31586339460),(1407,25009673893),(1409,33347719880),(1410,73349),(1412,94371),(1413,28641948325),(1417,8460632373433486),(1418,61165193),(1420,32928516740),(1421,26887393924),(1424,8917963847602824),(1427,32396374189),(1429,31049471626),(1430,595813475054891043260011652),(1431,54087311),(1432,60378761),(1434,4566490343100471972),(1435,10106235355671569),(1437,24989695519),(1439,27425592964),(1440,121515),(1442,17350657110128),(1446,6552896044030488),(1449,8880634633921039),(1455,8881802865025551),(1456,32939022533),(1457,27426903684),(1460,17350658479828),(1461,37556868),(1462,16039743163012),(1463,12806275497503),(1464,15284770008231),(1465,73350),(1466,17074703671945),(1468,73353),(1473,33349030563),(1477,1173420042735694469767830),(1481,14680278366460442),(1483,10106310935221274),(1485,6838367111687812),(1487,6485821001588778),(1489,1425851497592925201),(1499,8918513877615778),(1500,32139230891),(1501,8811376985311277),(1502,49901232),(1503,27425327748),(1505,33612731591),(1507,43851402),(1520,87717),(1526,17341768285719),(1530,6561189349643294764),(1533,7858231926880297),(1534,8882986310260899),(1539,24266312269337),(1543,4294123577359228424),(1545,24202299088921),(1547,62223531),(1554,62759567),(1555,4185825808144715817),(1559,66439877),(1566,16662252865703),(1571,17212802430649),(1573,3428939870628241453),(1582,34022744781),(1584,34020367035),(1594,20080728494117),(1597,13081847623334),(1598,8777501774025392),(1599,17144230548152),(1602,16593392079502),(1661,2162420405600921417378),(1677,4186036773160776233),(1699,1140252706043670165026466),(1707,3319649637278949897),(1720,4403828865601927213),(1742,185157),(1766,6203733590430247),(1768,10280714513697284),(1769,66447547),(1771,4348767319657903778),(1773,4566173758381447842),(1774,30646815364),(1775,6561611630827821099),(1777,8918235100058308),(1778,147225),(1781,16593123646148),(1782,1034820835041950834692),(1784,16383070510219),(1785,181077),(1786,16383207119558),(1787,32139754706),(1788,33733826186),(1789,4367979984651125922),(1791,203557),(1793,51730597),(1794,17143962128088),(1795,23801450149),(1796,16863704746628),(1797,199467),(1798,25550483114),(1799,4902734379669003272),(1800,61167781),(1801,61170341),(1802,27432946341),(1803,64313509),(1804,8777776389260450),(1805,62773993),(1806,53565093),(1807,31871319250),(1808,199463),(1809,8777913827689634),(1812,26881102468),(1813,24202299085329),(1814,8174891812573229),(1815,15696548432516),(1817,31326309001),(1818,66418359),(1820,66450107),(1822,61437099),(1823,4367839247170372770),(1824,66433237),(1826,4566174034208326818),(1827,8918925657080994),(1829,19662099985433),(1830,8670227180917398),(1831,66446053),(1832,17075643205832),(1833,70278),(1835,14536653850295825),(1836,8811376985331844),(1837,8918784316895394),(1838,51712646),(1841,8918444620743842),(1843,2198914543412146101777),(1844,14321487286926),(1845,65371312),(1846,19662099984910),(1852,2337664474302238000290),(1853,171807),(1854,34022478008),(1855,16589230019214),(1856,27425578628),(1857,38401752601),(1858,66443451),(1859,8460705125734572),(1868,28325467697232),(1869,16864779538629),(1873,16592452820682),(1874,10351839440555526),(1877,47270111824),(1881,5282166917628467244),(1882,14321487269511),(1883,33481149112),(1884,10280714513697289),(1886,17350657110113),(1888,4903897732499644936),(1891,62738063),(1893,32132126375),(1900,66080784),(1901,17349552960112),(1905,20218434833935),(1908,33311448080),(1910,10387092936349736),(1913,6489131755068493864),(1914,3500680253165605508),(1916,6489096157701104168)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24975,get4 s24975 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24975 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6959a826a18a5e16440df3c1805a2d58cb632f8c7631184626c299566c59b1a2318a5625d89c20229afa3c19b0a01680de15881aa6684463346805a2d58cb631d8f7a3e3996a118857a659991a067c1ca0674d1b2a08a6e6e44b9338c88cf7238be5021c47602183b223399f268b9a3266f8bfa64883664b289b633492e1233c0860ec885229384761778b92087c3b211d8bfa2338f060874b935d28a470428df1087c05a0ec816a0c29b926dc836623183c633d9bfe08748cf655830a66045df695830a6a040872938f060ba8f9a164808640b85de67c816a64845df0168b5632f8c46177816a6c29b166c688c65fa45df65d995666199822318e05164da5666f9a826a1993a15d92aa0ed449305a83bd118d976655998665c81ee4aa8dd1021c08667c9a32648816a0d9901d021c2ea293805a021846222788ce75c81fa32f8c463d88329118d5d2112890e09680b602e82ea293846212485921288965164c5fe76c951a2f9449305a8a465d285de1f08b822594463588961e07e85de2e440873c18f7a23181ee32f8c4602188ce07e8f8e0cadb166c69b1e25d832907ed9823e28bca6624087243825a0218f063de81ee32b8cf202d80ba574847611881ee32d8d1a10980de16e85622598b5207e8f6a394974e5d2859107ecb5e05a80ca1249af9037c1ee32e8c5601681fa3dd80dd118c90e09680b65749622587995666199823e28dd22f29972662857a1188eb61778b7a2594f9b0ba847632c9a5666f9a825b296ce6a1857632b8cf23748f9369c833f0578692298833d3e3c16a3da4f8b66188466604f7b0169b726c2997622e8f613dddafa07299a13dac8c60169bd93d8c16a6f64f5f2678f55025c0961fa4f570c6939d3d4c5ea70a4dbb22b88fa0918daa36b9c4232b82420009ba11decaae1de48ab01788aa07e8dba77c4f4f32f8d821be4f472ae877938bc09e03a85e21809371221c64622146ef1bb8cfb1bc8e2d334dd0a2e3461f18790c12edd3d61cc40af07f80ae33e81be0134a530b18cd22ed43b705a83b51beca5277946ef1be86ee42b46fb43086fa42741ab07281a93d0c2ea04c4f230318f213cfd42a506856251146e71b990bd3cecb2272640cf237910e03391053cbd066034901d237c0c62374f2744d8f2303293093c7c0d242a4f173fb80ce467458349a85624a243e7075972d0cfc33e41885820f94f130ea83a64d24f0f2ff92913c2d89e6c385c26c245b716885b5395c83245e4bb723f8e5518fc81e18f463b30a86391c2c05e1c244471e984451a9c05a1a943f72ed83f5161c05e1614f0701f93e1045c816045480b0188809371c3563714af722b8af539ac6760e28e3d167d2fa48f814649f455b289859d155c5561568e69382ce0a03845d71ce85d63bfc6223e94e131b88e113b5d43252282364c94ec750a948208d93193b0dc3e2814ebf751889918dc71618d9d465db4ebb71193352d2cb4e2d294dd3adc4723acc7c22468f693aad6e26964d933648f5d368d9563689a95307c33e3074ea771e8475167c1461674ea30999a253a7d6261ca4e972098be13a4d4863408de139dc712415985e29c44c7131919939ac6b20124acb2b28b89073c71a0734bdf2f7926d393c3360f44bdf5518e4e52f91aa30195527418c9a3228c0e55387e23de8f7639a954a39493165218bde51f4e6b3049545393d546303954e3019c72554417f1c6817d1fec7fa44a4e1b09c9861373dc2a1d84c7f2c18bed30ecc3a654836e6944c3b0d0834a64d467b19e8c7e0be8c3931fcc7e6894d3f016808e23e93a5229d89e0be987d12bc8a62d884ad1e5c7921e5892134bdade0d99945065c1960714c7f19e82f267e4c3b6b482ee6c34c2b155855a1a88049307c3b2130d0a61308c1e0bc830e67a4c1f680830267444c3429936e0c484c113dd6de49284f64954bd71299cf92e4cb7e259483b46b919e1f3c83a1f34b8f165877e2f942c323182c12dacb6a6829ab20bb9af92dacb6a6a483066754b6b0be82f267b4afb2b189022b34aef66c99b60bc99bd2a4ca9269382ee6954a930c182fa69249cb272967614692352a1d04a3a24a732099d467234a3f0d59a4d272d67649549277118b8d1a1c91a487868511bc7a61e8846d237c0ca47d48c340f8c1240e48b322c903e1bb902d22cc7061bc931d1f4c7d24d68c0a4d7488f4b68c0a4b7484b30792e11b2c6ca30193591fed12e15891310fdc3f62bb47d32ff8d3d1efcc4631f417f63f895a05f47b36b18b626ae473f5db9cc51c7c7a26fb9c451a9c8ae0a89ba11a5c85e4af45931fb87c1162c0aa054456b0bd816a0d281662be83bd142d21a1f487ca1f591d513dc50a48d44f36398bca637442b10a986512bc09223e8356439448f243847110ac42a69f448b0db837e6a144770cf90a60ec442f627828a6c4442b0a899bd0f7c8ba3d489c10f6c8d215a43b70d983bd0d8d66660287525fc432b2f289bd08cc2061d0873e08c423b5a382965ed42332649c7d) (ReplayFast.packedGroup 6 0x368d1a01598d663798e2021981a0d9817219d83be33d8cee6ff8c5e1e18002001814d021c05634698de63881760219865091d0761bc9451084c5be221417722e835a2168215036c47604280da0ba8852023968e37c408f21482ea0234157231806a1599b3a09140db02280d9016c05a3708dca7109bfe07b878669d80020d69d49036cd1a01580da6e49a3212498e222e806e055998605d8ac26e283566a182123318cae0b1435702889366dd81ee32f8d824b6835e6d980e616e893224e88f22db82621109b4d05dcf060d19b766a181ee0d58859055c05603698e211d806e1249a3234681566a19c5216e860617b9b8a6dd817609140db0158476036825f0ec967e01b98420c298dd036cd1a01582ea04980da610825e64895e637199bd097c0da015984207ecd9a11d40db0ba8d1a01580da07e8ac2097833e0ed99826a09b8677184ae2bd8cc66e585ba32b88e62b98b550edc33e21682c50cfc35a0d999390b1c786018982a2b985ee1cc42b723d88fe69f425f0ba81fa049825e57998dd097c8ba0ba825e1e180624b68366646425f25d8cbe3118d8226f92da0d9997e23d8bfe30b41fb3c181fa09782b66609b720b0ddc637d81ed0adc35a3c1885a2b98785097da76037993907ecf060d198d260680df07b836621640db01580de03641774ee81ed046c35a21640db11d8d1a055812604680da69d986617b9c51046c4760ba810a07b8cae33c81763fa9865037cd1a0158ac20378f0611d810a0468fea634411b0ba81ee32b8cf204681770d683b9046d86618195b5037ccb22b0408b04b83b1015c056022864267c9b166c6897629580de0ba82c1037c8ba7598575022c08a037968e0ec885208740df0ec8852023c476042830a5ef8df1022c12e015405b22e8e05015c056022847602399f26c69b1622e805a6c4967e01f9b0a171924e1be408f0ec8476124808e68a817664880de0469a2105dda2e68a88a259f807e68885c677c8daa71082c62fe81a9023c3b211d830a0239b85046c07e59f40df17188a9023c8ae0c2967e01f99ae6dc85c62029df1022c05611d82ea0238d1a02280de6e49b820979a31037cd1a0ba83c605d811a0ba80de6df9b8617288ae1a993ba77c40df0ba88ba15d8cbe360815669f9a7a17286f9022c0560ba808e3468ac211d808a40f816a07e9b925f2998668c97c615d833e32b9b6633c80dd07ecd1a036c35a4b6408f67c9b166c69b121d788ba21185762f28cbe6c78d821be85ba17188e66c2408b0ba80562b0808e05d9b8a6619a321a9808a05a805a32e8c5603685ba1cc4177346817668b99826e183b64aa86a505dcd1a05d9a2a64888a223d83b633d8cf236c8d8a24b8bfe2b4417734688ba15d8cbe32b8d8233c83b665f81fa1be85ba17188e665d408f11d810a023978e6a1408f34682ea01581760239b8622b88f61a98cbe3609df233085ba1719b962399b7105dc476046c10a5e399bd023c2ea11d857632b8cf237480865b296ce3e440870558475015c476042808604680560ec8852023974a37c408f021811a01583b20238d1a12482c63338c5605d830a25d84626898e6a19b916664841776df9a2e05d805a03685ba17093926dc40570238ac611d82b60ba857a6c399f26c59b1a296805a15d88ba2118cba32f8bca3528c563119b1e1618d9e6c2939216e99a203680561bc973e2df8bfe568457b0238d1a0f19b926e09a3205d805a15d8cba3528c5616180da6dd85ba4e443c70b1835a3319c4232b8cee0ef817668985766df411b02184760f19b0e67c974e6c59b1a695890e15e82ea2fe9956046870a6c245df1919b0915ec05a6c3857632e8d4a31585866c2939216e8cb2655808a05b80d90f1c08611d857a0ec81aa2fe85923468ac640f411b30a810a234807e4e49c5e0f185f21ce811a20a457b34680862b1857a40f859305d816a65e457b02184760ba8d1a05599be6a09a7a097c05a22e81766f64157042978d021c086055825e0b0d74a5d3821f2918475055c0863c1821e34681560b044936e4830a68c41573468f060878476042967e006849219b81550f1c20618888050b0c3c66609b9268b9b7201682c10f1c3b20c29a3264882c60d6816a7108cee0f144930ec84761189b9229489720b744630c29a3225d8a51097c08e3c184760ba821e67c974e5d29b1a0168b5632a9c427719d4a65583860cf9b05087c2ea0978a820ba825e08784626619a320d5849201692aa2d544630b18cc67108cae33b85760ed9921097db9268b82c60168df62d5421f0ba821e68c82c60d69dd9087c2ea11d805a2d58caa32b9c4233c82c65f297c6037833e6d940df0d483b9021c47602180de0ec821e6c59b1a295931e26d8cd24d6421f34680de0ec81aa02184764c7821e3349a2e26d935906ac5de66f40df02182ea15e81aa0ba8f0611d890e11899f26c59b1a0378a562118bca0979b1d118cd1a24382ea11d903e05a992207e825e118457b32c8f9a6958a826a041ab)) (q (ReplayFast.packedGroup 6 0x800a0648196636827e61941970ab827a69f41930008016002807a346819202096da46f87662b18169064c19261998d209d98be103840213c98e660a88be62d419309e82a66a09a76699805e22d840e1009a8a6679a62037c7522f28ad5002c07a5df8d1a037805a4b6901e2b09c220ba92d60028fae299400b4b892da4b58c1a00292de256912104ec40e2fb40df34680de04e8ac21038bee1b2417743b8c0e43e416b5a28bfe76d413b0378d1a235840e5858bee4ae816a129813a27a934904ecac62fb815e1c59db2028c13a028935d05ad82a13c98e663487524d140df04d8d1a0378ac24c7903e152850605a40df01e810604c82ea04d977e346854a141800a037931e40f816b480934a44e9cda059cc9235440df01e810604c80121528506235813607f8ac61ad8f060378bee4a98be62ea8b322eb882205a816603e416b1c5804a6fd416725987f61d680ce48781ae07981623639d563c940df037895a76c814f04e9312032914104ec13a3018f2104ecc0644d40df23580aa03780fb40e8c0e41040ab00480aa1c5815d02ac96672887f61c8946e1d6890a1a4841a02a882a039d7ce5e9875259440ab208951a11480aa06540df23581ba379876272880ce1e687c611c91220378f220328c0e4c340df44b91261dd9135002d88663898660d083ba33d8cee3329c1600240a302880ca3039529028cc0e476406b30191d5005c06a000807a5df8d1a039805a005840e2fb80a22b080de41d805a346816a13c9461037d81a0ab997d028c00201a8f5a005c07a5df80e60168d1a0369c220ba80de7058cee0f0814e005981a5b680a1037c0de0a99b4e6ac822265a40170369c220ba890e0168d1a053988663798e260a981a03798d207d897a03e8cde339854e22d806633f8c4636189be13c840a62d8192005813a37e885628a414f0a99aad046d97205a98cd039c07a5df8d1a04d80e610381f22fb8cb22b0840212984de5a28bfe4de8e0e478862a4a740e732c80db03698da0a99b45036c2ae0aa98bd01ac00201e977e346806a2b080ae01692d902bc1065e3406b01e8d1a708811e01a8c2a2b180ae40f859260680a305c81a101adc2201e8012235977e07f890e2c0806a574890e111844a127971501ac07a5df8d1a0288cb201a40a370882ea01e88d65df890e3468cb201683ba33d8cee3459c1603780a240f895e2d780da12540a30ba8d1a0ee8cf63458f0615285060288b5e4a984960369db1037d886637816660640db05a81ca64640a324389666428de6021d1ea40792d64b3914a4b4406b62f996a6d2856a6ac405b34b834e0d29985000c47602180025d2974e042812e37c400302180da6c380a201682ea6c59b1a295897667c80020379a566e69b127199b0a01a86460f740df38d80a1036c0a202180020369a566e6820e6c440db02180a25d2974e67c800258a80da6c4829e6be40a30219b1a67c8002627826e69582a26c4829a6be95d62fd9b05021c00202182ea21480e606a82665a3821d021c3b204b8d1a00080860289a2e03999be6e69a2a7199a225bc99220838ac60379a25039ce3602140a334680020a582665bc80a264e9a7e6a09c6669d820e2b19a7a037c17219190c1028c00234696f20a3829601b80a258a8ac26e2997e08e97ba6d180da6de867605c80ea17c90d1036c0a201b8e2d021c0020219a320a498e1026c09a61082ae68a409b0a582926364087000805602198420ab82a60269a29021c00201582960a4828e02198d9026da0a575808f2fd9a1d021d8be5758bf6633405753282920999865000c47604280025d3974a01580630ba8df1016c06e59f8475015c002015989e0ec805a2b19b0e04b9b166c68a5667c80626c49c666c286464c740636c59b1a29588ba23d82126c2806236b8cc21be9b1e16e88e5018db1632b878601899a1016c056000989e01b9b166c68a5625d99f2021805a655808e2b09b1202680a2695838a38f8dba19b85ba1c9409b22e89360399b0a16e8f4e07b408f3c183466c282c2695408722e864219789c252e9b09016c056000989e026806e6c59b1a67c88ba24d9b0a07b8cbe3609c5216e86061be9b11000c47600080865a38059021c08e000405b21480070ba8a45000c08a015847600082ea09740030368ac6346805611d800268b984201b9a3225d9a260428fea648817219d8e6a43499be17c9635000c0da2b18d1a00181fa0009b82661817240f4003036800607e8d1a03780026df9a8266088fe05c8c6d000c33e25d811a0169c660ad885a1e1800201882c60ef8cf633b8cca35f9d4a28a867664e405b25d805a0219a7639a9975046c33e04640df07e8ac634680de6df99820d98175037c8ba0379c6605383560d9997e085897632f8cae3118d8233c86fa21a83c90d5c17605342c705c991905dd42e41d86c61ba943a17c941d053d97a0d9811b216878601899a9037d62a03792da0d9997e0849975037db6a0379979021c1ee191811a69e4007) (ReplayFast.packedGroup 6 0x62974a6c5974e0cf8bee74288ea6fb8a3a2409b1229d807a067433f0cf9b15067c40e6ee812e067433f310816a29d8c4e6c441bb09b989d062c4766c582a67428cd605a890229d9b1104ec002035818a6c59b12228834e293974a5d381ba6a5833e65583662fb8be62ea813a23a9bee6be8b6e4df987a69543676559a961ea806a528837604f89165989b0662794966be8b6e0ac92050cfd84a2b341bb087834d062c002035834e0aa88d60628be62ea833d062c0d60008aa26c3834e2359b160aa87aa01a821e06e80660629956528816e58a989d062dd8e0458189019c1ba23580650d3db160aa84760a999f22678a1674282ea049812e1ea806a0d99b122b3984a655813e0d39b1e0ed871676588126e69a550eddc126c283b603b989d0edc2a217191f50d9caa22879b0e24099f25d2974e292806a0d9995605b989e02780ee6fd85a21828ada1f0436724088ba5d39d8e5bc869a695989e09b9d7232e8d4a16199f62349b090d7c28a627435705b99550d3cb622f292a10d2cbfe557434753f950630695090aac1fe08184750a9c4762678ea5035c0020358bee2c78bee0d288ea07f8346742813a0aa807a10282a66ee811e152834e233891624480aa14d434f1f98fc90d2cbe62659d0a3a943472fb834604b812a334963211d42970a5826609f9a290a5d9be0a59a7d0d1cbe62659d0a3a99c3a01e8bee23a81fe2f98baa2659d0a04e9bba102854a04785360cf8ace612834621e891624480a90d1cbe62ea88ce1928172154433f2a88a1e13a432b7089bba1299d6d0b8da7a1919a750b6c2ea0b642b7045869e612937639195c1035c0d60ad80010b1c10a08182e22e799f50b0d4d62e542b704082162a082a65ef82af2408d090aac8d631342a72a08a8e6e140d700080d604b812a0ec8a16130828f6ee9c06097c85e2189bd6292411b41f8c0641c40df3fe8c063fb40d70378002046825e2b38afa63e88d64e49cd6129801303b807a6ee801207f8a1e1c7828e28b9bee05797be5eb961e5e097a65778e4a035428f07f8292226841a0fd83f214d425f00080de0468aa20a3823b1c587f2012823a0978f020a4c1fe70c425f01e88626ee8012097428f2a8811a1c88a3228b80ee07f84a62e280da70c8ede3018eed046c11a2b3894e63e8afa11d899e042820671e93ce5dc8126287889a188874209d95d203b936a017805676c427714c8e020fe8c8d046c47604687161fc899e29284a63bc411b2a8847626787222ed88421a39c7a08384a203b809a76c91ee14f8119083c20e152425f1fc81fe1c794d663f423b3bc840e702421f0c88a15083c4d62988e461e88b9507cc02e0b7417305c99460d09939062c15e28b81062a88902152858a2879a8e22685361768d4105cc34a28f415b54396be58840df01a87aa0e99021017c5926358172606400b07b98ea6dc4003037805e002800205692a66c69b1629584a61b29afa07c81ba6c4415b037805e00280020568bee23a807a04b9bb9056c15a6c540df000800a01780de6c592a66c68a5606284a66c481fb6be86ca07cc2b20a1989e6958072579418b1299afa6c68a565d2974e1b282120628bca6c78b7a2dc8c06474847e0319086627807a382418b55995a647886f235480c606240df017800a00080de6c49b166c68a560569d0a04e819f6be854a2db90fa141956256894ee1bc91de4a688326039825056db1a2958169037c00a01780022359b1a257890e6959c220c89a960dc80dd019c06610392ba6c240df6c59b1a29581a902ace0211c40a35588c0e555405f0008ac206e8ac201780022b1800a6c580a22b0895a2b18f526c2894205680ee627875a6be974a5d381fe01e9c2204799a207287521fe9b1e0a08b7a2dc840a695978e2e685563808eb5028cf06028405f0008ac206e80022b08ac60029b1601781f270a80a36c2806703799a1017c0020029b1a2b18ac26c58a566be805e2f08bee102807a7088f066689af65df820e0ba9b0a0199a9662788b606787be6ef405f0028ac22b180026c69afa028860662785ea6c2805e6c588b617f854a2358a5601e9c225df87620ba80aa6689a9665582223378ce631c8c46067832a1029af5028cac2235896603b890e6279a5601a828202841f366885ea6c280df22d806610384026c780de6bd400b07c81fa002421708486ca0e981ad07ecd1a07e812e4a982160ec41fb04b83b205d83a253681f9085c2120e881ad084d0fe30190ed07ed5a200c929907dc76626e41f300280022b081bb04b9c2106bd2f2518415b1fb8dcd01ace0e0569101005c06a479400b005800a000807a5df8ac234681ba4a996d606b41bb05a84a601e81fe2e288ea1d980e25b580ee020803a02987f21838b961ca8b1271141af01681ab536945d064cb067118b961e48921005c00a00095b2004832201e8d1a0838ac600592a62f9896a208860a0278465005c16a129876615285065b580ee01685f241d943a512923a4529451002c016))) (q (q (ReplayFast.packedGroup 6 0xd798e1044c1526ef9add03dc2766dc406729380020448aaa2a9837601983ce03d41a30f0847103ddc060ec8f5e01e89aa04c832a6ee8106217889e09680e203d9b7a0689b7e69e9ad265e9b6a0db880d03dc61603d9ace69d82e265d836e3ca40f70f0834603d86466b699826a086ce63744736db846317298d10dac36a11844474bf83c316f85c26364013171801103ddb861919b6d019c00204483760f389aa03d83ce2aa8f5e2a98a4e11c83b2087844676c80660f0444726a9ca5019cb5e0ec821e26a96e607d828a11a83b611180650f0c3c21bc8477409935111cc3b23d7828a15183dd11ac8a222b9a2d0a2c28a6e1444707d83b643a84460db88ae621816e1728d3d0e0db7a68982a263543772fb8dea11a436b0dd993a0da99450ddc3820dd9a4d11add0a2fb83ce26a80f60f383b246c8aaa0878aa62c783b208e83b626a9ca604e80fa05b846761098de0bf9885118d97269c836e6b2444767699be0db99210f7c3de0b1411300081122fb8dea0448be674280020f383b21df89aa111846209485420fc91f21268e360fe44630f38be6742877e0f389aa15083f247c9ca604e44470f383b22f99d0a1df8b3a26a8b9e38c8aba57c8a720d9821e0a485420fc89ca1af86f241b421f0879b7d10ad8de6388ad263643fb0fe9a2a61082b268243fb0fe829a0a798d90fedb460a898bd0fddb8a6b5837e65f43f36b29a1e0bf9b610f7c28609c9a090f0d3262ff93210efc4fe58295f50eec7aa0d9c5420aa411304480020cb807a5b189aa04c81066ee832a217825a08387a90cfc33e0a898e2606838e633433f68c99220e39a1d04ec13a10a4257094825600b965507dc1f66a0428b68a82fe6b5413b0cf82720a29841044c112000836626a9ca604e418b173924104ec18a08e83b20ed83ba29383be083813a1518b8a47287665b0413b1518b8a2398fde0f09b8668b98de6a0813a6dc43bf26a83b20ed8b3a094825a128904e2178ef235987ee104846a11383be0d3819e0f2c0de76c80d20f1d0b630190a90efc3be0f09b8668b82a263743c309d8f3e301942250c43bf4b491f24b292e245592c50eec18a2af83b208e83b626a806a1ea820e096891e04f81460ee871649f8bfe4a043bb1c89be204c806e033834d0edd9820e2d9220bf99450d9c3ce000435f6218222606434f62198e20df98190d2c372619433f68a98da09b9a7d0b8db6e634828a69d42ab0b882aa6a1836a6b742e36b29b660dc9a710b1da7e66f829e69942ab0e1837a693415325d89be2b488ba68a4113000818a2af810a0c696c601b807e1f695da04489aa5b982aa1e487b60548b9614e914d0aac6b21d38721054c7921ed8b961018b85044c0020c68f560429bf21f6818a2af823a00096c621881121c8857e1518d5d044c8425e186b102cc7da044815202c86a2057418b2ae8a4e0629b926df9a2e0aa9ada25f83ce26a95f26a083720b1998219d8e4272998dd0b1c3ce08e42ab0629a2e2ae9b7e6e48a4e042831a5b189aa01b98de36f8f566a08972054826e39a9981062caba06283ce0ec821e26a83b20aa895a25187aa09696e608342ab4e4827619182aa250825a5b9820e504942a1bf90690aac06a0d186fe0d29559062c18a2ae8a4e042831a5b189aa01b807e36f8f561f6897205482aa256806a1ea82ae07e82e2661816e63842af69e986605b99390aac6aa0aa82ae0b186460a482e268c9986638826e05b9db10b8c3860e2854265c42c76889b76634997609b8e690abd7b25eb88290aada7a6199a760b885c253f8c06542418b062895a25489460aa420f0839a86693837e64e42ab0ab83ce0ec89aa08e87aa09682aa07d42af209881a268831a0b142a76e09ad20df837265e8cb269e420f0a9848a0dc9985062caba0629392209820e0f383b208e86aa087827619182920aac2a60dc82fe68c42a76b7838a6514293509906a1b6942909dda220bf9acd087dad20bf9a25083c18a08389420f383b226a825a07d420f2098aba01a83ce0ec87aa08789aa09681f608e86aa07e84be083423b26a96e5087c3b2751890e45981f607e820e1bc89b61ba9529083c3461bf86d254e41fb6e0838a65e41f766f82fe693418b2688f5504ec5c62bd40d76fb90e1004cb622f29535000c13a0048002035818a07d9b126c58a764a984a607e41f7035974a5d382ae000401304e80120358002062807a07d812e0ca41f72b3823a0879a966c59b122288ace2938b5e1c88bb628c8a2e65581f66be8b8a4df82923a09a5507dcb5e12883ee03b9a560d7995669594a2019c0924cc401300080d604e818a25681f60008aa225389020359b160198012735418b06284760a99d0a6c58cd624089166c49a5629d9b9a1b2418b11d8a1604b81260a99d0a042899e6c5974e0aa818a6c48ace18f820e12883ee6959b9a47b853e6c1418b240894e2a8818a287889a09d83ee6958ed63018ec5067c13e033418b2538aa22569b0e16385dd04ec0d6000813a) (ReplayFast.packedGroup 6 0x3f82220449d8e0fb834a12883fa1b24113004808e02489160888169024c246000801202383d204781260c6978e38d800200483d20ba809204481ae04086c9044c1ae1b282120d382a60318599024cc2a2f08bee2f98b1a2c580922099c5e1aa86161ae81126da424730a808e06ac01200083d2047978e38d801205a801200081aa02481da040c1ee14e83f9024c2022438b91023c012000808e09781260c6809209181022c887321ca8606178854212982c62e587a22d396d631a9ca6377836a00d8c7e0db4103000831a0498012010806624084a604085425b582220da836d040c10229f9a2e6a0826a6d242470248002097831a049808e00482b60918732181828d0add2da15082b5091c092000825e0c68126004854209182b75b58369091c2421518101090c24650b41033f59b41024c002097831a02380920408242150828a23b836a054428b0d9815330492d5040c002004828a23b810205492d9040c0b204e853a2df836a2fb82dd024c002097831a04980120d1804201989020248542088836e0da89020408a3a31089960ad8d450dbc84a4b542232f9899628e40930888a7e024434b2408a4228e8c422669cd235143470008012090934a15188b244e99aa63581ca6d0424309080010b7d46241d916e03184f10a2c002004827602c813a14e8b7e0aa8bee06b42770d992d9097c0120f4800107ddab26d282fe682408f004800202381f609781fa0f4831a0d988ee054425f07d804201980123108c4d090c54602c422308898d507ec1fa157945507ecc2230541f7023819f0048169023c0020048be62eb819e07e8bee7428d06209881a20881f6223808e087c5460b1408f00480023d18e32313808d07ec04237b806507dc72a1cc85a20f481f604785fe38c818e313890657b8e9d067c0027428be62eb8d0600481aa06781f70f48126150894a0da96d604e419f38c8c4e0d9415b69e9ad20dc9b8103dc70235b40b302c94a669940b302c826e40c9a0902cd84209a98bd023c08e295809368b9a8209b98dd023da8668c826e63840670199b7e29d9b79019ca7e2a29b85010c0426e08a566df404329a8a7e6e44013019812e004871a01080920239c227018abe03f8615024c04201980121c6812204b8a1633482de1f695da0958bfa218888215c85324138b361ea806a0568df25f1961e0e3979d023c0420808066004871a3ab812e0ec812208780922af891603f83ee763834609d904e02383b5024c066004871a04b83b208780420808eae0488952251895a32c88ce59883b609d808f05b8069010c066004871a04b812a0109c227019bba0978abd010c066004871a04b83b204880423658cd20b787da02c8abe218888215c866a2568b3617e87aa01a815a09d81fa05b961e37c4043000806604a812e0ec80121c6804202396d62af80f616e8a4e0ed819e054828a07d88fa11a8b5e24a8daa7108092090828f12982c5067c7aa054c5420da40f71c68eae62e88266f185b617d80964e18345025c9120279519023c06604b83b207d80420a288fa11a801216e8122293827604e893236a9c421368426019812e0ec800215091ee0fc404301980121c6812e0ec8002048895a2a9870e010827617e8c6219a820e2098be61ea404301980120008aa61c3895a251871a04b83b20878eae0108b920ee404301083b6083816e38e40130008066048812a04b809658d808e7089c0e0ca8dea7019bba6f5885e218978e2928bee01a87aa0d3819e65d997e6628012660408f0198002025812e054808e576825614c83ea1dc408f04b81220ec812a58d82760a2808e2aa8916763821e09683b6172816e03d9066428814a40340f718b9d69023c28a2af8712197965e03d83b6171828e0fe82a214e808e68c428f4b193020519029054c06604b81220ec812a000809658d82760808aba2a9890e32c95d23ab8b920a382de1f695da220960619a85323db85d605497ca588838e5e8428f08783b605b83c9025c06604a812e025828e00080963d78aaa2a9806604b83b2048821e0a2834a03b83b204e8276172835f4c28c064c4434b630854215183f20b191f1025c002019812a04b835e025832a7019bba1ea9bd62188f56057820d025c002019812e0ec8122293834a2af865e03b864209d80960dd8df25b396925ea836e5ee43775b2968e5e997b60dbc5c6055434b2938aba03b812e0ec812204a82760d282de1f69bf202c897219a8f6e38a96ce33897ca5ec8e6a5884097190813a02582750d7cbee37a812e33483b204880ee09d834b0d981510d1d8ba2eb8e76292433f0f084610b8d8860d298e1025c28a07d80f611a88fa17180950b1c2c60f79b4609a9a2909dd5e25778df21194223689826e69e41fb07e9a7907bc33e6e2997e0e39b5d054d1223cb8fe1044c15210a81126e49b8668b9ada66085c60a8837e4b1411322d8111054cdc23729c166ff815208899da6b582a207b422309d86a668c822264842776e2822265f4153)) (q (ReplayFast.packedGroup 6 0x28e806a2a68171006c042000801a01789f227d80762ac8a9e2ad968230c89aa096825224786ae20d861602e815206e8102204844665e41532ac8ab61858a7a0e081a2054829102ec0fa06e818d01dc00201789f627c801a010968230c89aa57c825a02689160168a79017c0023938002006804207c815a252401b0108202000801a27989f227d89d251e83b25a08c3226a8b9e08b95f209682527118916247805e2ad84a21ab8b8a2e58bda1e2878e438405f01d805a026904e4b140575a08059006c0420008bd624388ca57c95d2258801a00e80ba52484a21fc805e70d89de2788056570416b15183f9024cf7271198fd01dc09271685c601d415b30c8099055c61e43b4093024989d054d41a1af941504ec872284410f0439a31017c20224389621fc805d043d9220df99d9041c642199816a040db7665d837e6b340eb0108002261823d024d8860bb984101dda2205d9b0901cc9f272c40670418211017cb062494043017804201c80ea056404303a80420438091010c0420178002261806628e8a4216b918603a8072040807604e815901dc0ee5b587f201d860d019c0020108986017807203a810208781520c78542019415301783d1040c8e20cc8bd628140eb0009c36010407300080424f0805e252815202488e204080726ee83265b5805e03a415325293c20f4833208741170d083526b2405f000805e27d80422a58a9e30c809205589fa408815204589ee2a689861298b8a0578b0a7518a1e2264153000805e0ce800201789f60108a962a78092314968205441573ba80a73018ed9017c002017819200080422618a9e2a58a9a01780920558196199902203b9ca61fc80a6183419728488da3c09021055c05e01b80020079159017c10e06b80420008a962a781020ec8a9a065866618581da000866619080422a58a9e0408a9a2939db201782ae67c9b123c281566c241db4849c5a19e833e0d74197010819600041af00089f201081972a58a9e04083b22a6823a5a0815219e92d64b286f24074193238954105dc2ee6b3415b2f5808d053c326238856d044d3263019319010c0025a08041041cc1208841030408106695410f30c8001041c102065986503fd39a47540430008c3201040eb0549365027c17604340573a7805620983e1015ca0a2638e9d010c09e015800203a80420548216041858a04480fe02388c20e88f120ea83b23b98ee228089e227f88b2711815a1ca8f3a1cc411301088c20ea81d903fd6ca0d697c503ac09e01580fe00089f603a8c5276c81520aa853e38996f219f82e22d298fe05340ff015809e03a800226b80fe4b58ed24078c5251e89f24b492ca1938d5a08e85624b3990a4b140ff0ec815208583a276c89f208e40eb00080ea0ec89f640840eb29e80fa0e88215027c056027828a09d409f01580022ad836630a83ce2ac809e1518c522e288da27c89d22ce8191027c09e0d98f29027c3ce27c823a0838a79015c25e015806e02497f603a800202781ae07e80fe04496ca099968d07ec09201597f65c184ba5ba827a24281fa3a3961e5d297c61ab8da506bc25e015809201b809e5fd80ea000827e0a3827a03f8a6e5bc815241d81ae0eb83b2280877a09081f909ec4ba25a860a487425f09e84a60a385422fd825d0a3da8668c826a6d3427f5b2968e09a978109ec0ea0d99365097db3e69c826a687424730393a905dcc1205d422343b8c0243d410f4e590f103ac10e024805603a895a03b40eb043800203a806a1ea83a6085410f088800103ac9f227489f627982225fd80560248b3a2e789aa01b80ea45689466fd810e7238ecd088cab208740ff02480565fd974a69599f204480fd085da566a583726c641fb6c38ea269e40930a59a566e69b11015c0920159a5507cc90e4f6405b0168da106bc21636881ad036c0da6c49afa0ac989d026c09a67c989e0a89b1107bc9a64a44173017817262741bb0fe844207b41ab217886207c8259067c9c621389cd063d07a303907105cc3566c3416b17192461fa415305c94a1044cb762e0809e17980ed040c42e09f827a63640ff09a82666be409301581ba67c408f46086c9019c36a010c1524b6400b0028169004d53230091d9002cc0a75e8c0256a4003000800a04b80120f4400b0048002002832e0f4400b004808e019891600080fe010872a21087320f483ee09682ea10980b60248b5e2c884a22d48eb216a8b965a395de5e083da0a68d120024093245801208880fe24583ee31087d2257849a0fe4067019800201080121ca88421cc808e08083d204781265e38e9e155881e2098be638d80922c896e23808b523ac409307e87d2040890e57c95d217f818e02d8eb2112845e1054067004808e019891608880fe010872a1cc83ee09680b60678b221288b5272686ca5a395de0a69781019c00201080121ca88421cc808e08083d204781265e38e9e155881e06a8b225b88b525964043004808e02480420198cb20d24093004808e0248916) (ReplayFast.packedGroup 6 0x54986ea555419b049973505bc83246d40f300b81d214c820a00b81be07485325938f9670681e207081260b3405f2d7805e0a9802e2d7805e0888c0e43d91da53a945a04f862a4d4405f2d78c1a3c38c1a00b8b5e088806a4de87aa04f8e1618a902100bc02e017949e423925200c948a45f97da3548d8e05893ae4ff405f00b82de301908249281d24fd852e04f91767368c9e3198c0242183ce04b948201792ea0e98ef9017cf363cc86b61ba819a51d402f00b805e4a591da0909351017c0f200b82de08781d259385060f3876604b805e05b92364a1821247f416f05b94464e0933d05bcba2067931a4b58eda3b793de3258ca60008bce24f8e1e1f3816e4c281ba4cb419f1f5847e031938252180023c6855250a8c860a4893e50d8bce1f381ba506405f4048e5240e87d641c8e5a39781b6378805e34390aa32881ba067421f00b827a03c80664839382023419f41c8d6243340f300b82de03c8fee4458766471916a2e881d23a28e860f393de0008bce3258ca624f8e1e05b91ba04b81ba20e40f3004802f03c8c0600b82de0ba901a06880021408d32311819e49d8d6a482419f1d9928a20b83ce293901a07482ea19089fa067889608b920900bc2de00b80f21f88c0608785361cb8319087cc0603c802e10c821e50c8d6a314421f1f8821e1dd811103cc2de1d98c060b8402f0b787660748e5220b831e301907e01983ce1cb853610c9db239c8e6e00b8de20668d0e1ad80f10c7cc063fe431b00c920e1dd82e7304956508bc1b611f822e03180ee4d8925e63289fa49942e304b82e10b1d01a0b195be42642e347391b64478ffa37691710b7c2e60b7949a4a491d60b890f10b7c2e601a80161f882dd0b9cc0e01a8e7a07e831a32682e639f431b06d8c8a4ed90210b9d3de1ea42e31ea938240842df040819600c820e1dd94cd0a5d5be0a581e508ac3e656f41ef07b900214982290b1d09a145907d0adc3a6628422308882af0748ef50aacb4e1fc86810a5d406424813e495428b300828909ecc024a341ef14a8229074c1d207b938e27d8bee2eb83ce03a840e418424720c882e2f741d312981d106bc1ae2bf41d30748afe06b81d3252809e03a827a09181ee11e8296475851e06c9d060318bf2326958e32281d21f19c810a5c09e03a827a09181d60a580fd091c12e11e894a08cc24630491de08c9561091cc220918232028427b043827a53841ef12981ee408423f060823d07bc4a607b429306c86c672b9746320876e07441ef11e81ee0a492a244091e656a81b200c822e55a429307b80ea0a482a706592950a4cc0e53a90f609d91d9097ce22349850107bcbfe07b801601a8292126825e1ea429300c849a0a4429712696de0a342932ee810235a820d0a3c1b24ed9bca077428b30194e109fd0f2475958e4d394e64a4850e2fc427b30294e509ddd0606c966d099cbd2644423f4de94e503ac53e08f80ea2ec988d08fdba603a40ff09180fd084c7d63a4401300491d103ac53e12682121298476129854608f821203a87aa090825f01a8bfe4e0949903ad236404924a3a483a608d85261f1975603a4243516949e4e090f508fc2121298e7900bd08e432802e42d423306c822d084c2121288196301823208484a211e843206c806a408822e303956908cc2121288bb9084c47a301821208c92524bb81b210c948a423822f20c822d08cc2123018232490920a3788d0e25b948e4064233129806a1ea821e4084213301917e301911e301847a45c91420848ff908bc6f2451422b417852e40142230f3800907ec1fa526421f1f882174f79bca52142132d18435083cc0655a41fb2ff949d078ce2631a41db4b9932106ec71606641af3038c124a641a33018c124a7419b63f895a2b2419730389a5064cc5a6f987cd063cc0e42241834de8c0653d4103301810105dcc12421410f304810d05cc716185416f2d18526468416b218822a27b9061036c6f203640132938011056c07a0ca41531d18829053c74a092413b2a48aed043cc0e53b410730494f1040cc0e52a40eb5d48ea9036c83206040bb1cd883e35e40ab35d87cd026dd365448b8901dca4a2af405f11f80d23788d02074405b1569cf607840575729dea02a4043446851e464400301080ae000402f20c8e11006c11e06640030108e360108002006802e0158cda4088c3205a4057000801a017802e01587a900bc05e0068042000802e0168ab22ad8a4e2d7809a01d968230c833605a8c520d3810626a825a02dc85e04e409b76c811a2ac83ce026834e0fd82a230c810d026c14e06e8255016c02e393800100bc05e006804200080ba00b81725a08aae016815a314402f155820276c811a01689920538d56026890e23295f257493ea08c85da00b80b63ac82e62de85b102ec05e0068002015920d017c01a010800224580ba0178a9e39340bb0108916000898602e80420fb801a00080ea2a58a9a05c84a20369db102eca9e28e407765f98da05b9b79017c986)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc2ea6ee422f0ba8a0d089c2ea284421f0ba8a05079c3026c0415f14c9c19047c11e002815e421811e56980120ec8fb600084ee05b94e1057d28e514852243b813e47481b60798c9e31980120ec83a205e80c64d2411f04795a205794e2474928e43b82764d2415f004815e7429ba62368a0a743898e08e9626087411f3ed815e00492a62f584a6047869620041df2e39d0a6e986964e289922368105057d28e08994e247491be562815e11e849a4d290861438bf243b415f474928e06c822653881d608880120ec854a14190ee0778c9e33a94522e382ba0e8813e0e4993e286960a057870e5499c52032987d089d1d208880120ec8bb271c9c6a568928e42190ee57a848251483a204f974265492ae057422300483d1087d45255d8a4228990ee55d872a0129ccd086c00e08682f20bb968d086d74a0be9679084d19213b91e5076d5aa13b94e505dc1da44b409b026817645741fb44d92ea120934d078c01270b81e1010c04230389c9078cc322fb41d30c09a9904cc1d204c9b25074c2f20c39ae904cc3026a8401f0078131024cbba39e402b00a8091070c02a3ae41bb00a8efd067c02a1cf419b00a9c89061c02a5db416f00a821905ac02a6fd415700a9bad04bc02a73c412700a9c8d047c02a72d411300a8dfd043c02a28d410700a8899013c02a013410321b97f903fd83666c828267540f70c480f6632826a61d40f70a6826e69b40f303c9a420be9ae903cc3120c099e5030c0124e740bb04081f9006c01200683b1025c0963018105028d69a47640970a294e9023d69e5a88829012c08e01280961b186da5554097055808f1b0808e1b586de42f408f1b090ba1c19539012d57618786f254f40472ec877d00ac01200a80460128131017db3e68382fa6ad404b01281e21c48a1d00ec8520af84ce60b402f0c0991d006d5da130401307480120068b1e00b8421005c0161bb90aa1b990ed00bc33a2fb401b004803a4148b0e2cc8af2074816a72789f60f38a4e000802e2f082ea584850234c812e34d8c2601780f6102801a05b81123d98f860648fa9017c03a074964e023853500ec08e00481d200e80960789366470842603f81ae02782ea2f080021408d2a332802e58480a22fb8be62cb9c8e23c812e01740a32809bb623c805d025d36606b89ca145810d017c13e7368c9e3198cea02895a25568a220ea86f60e5818603184d900ec01246f802e023809a03f81ae027894a11f80ba09f402f03c8012414812e07483ce584816a2c39c9e27d802e03d840a00e801a05b81123038edd006c11e06f81264148b0e7278b42006805773f8e2618d401b047804a057805e066801a2d6805609380bd00ec01203c89f60f380f64148322074802e04b96122c39c9e02580ee05b811200e887a1548a860308e26096848630e9881044c1d2584819a044416f27d804a1c88afa0174097004816a025804a3899cfd025c01227d90520f380f6102812607496122c39c9e0178096066824e006409700490522c39c9e27d83ce074938e03d805e0898afa25185a62b0868a180809505ac8264e3416304f9221044c0124148b0e72789f60f381d201780f628c8b5a102848e2b040f306b808e30380fe027967603c894903dc08e004966a2f9408f0048d4e02380124ef9c6a03f850a02793660268e92252408f0048d4e03f809e4d9808e06b40f30a381d61f740a304387e23048e5602840bb00c8231026c176526408f06c894a4ed8c8205893ad017dc8e348402f074964e3538535005ccfa03d401300b81d2017801200592a24069242447876602383ce413812e49d809a48280ee23785820ad408f00480160689295005c012017802e07480160f38c064a49012413926244580ca48d812e49c87664a1809a47f80ee15882b5005c0123018279004c05e00b82ea00080120238a4e0f382ae005904e04b80ba0978c2502ec0ba03c81120588d8e1d98d520919c56542411306c93ae741940d03cc7e20b190b643281621b8883274c40bb037919645c91a605b81d6131401756a9102519801606080321f88e5655a408f00480ba04490f651695a647680f253a8c363278c6604b808e55780c61bd9d81044c0ba00495321f880f2019920e00c82e63048e5653c40bb004805e56b95a9016c03255a4013074802e0008bd22f18bce0678c0600481b206e83ce413964e0ab85060a58c96327893e31981c204b876605a82120758f22016942a50687ce511405b04f805a24f80ba1f386ea707933d02ed05a4c2405b04f8f823df8bde53f80ba032805a189953a03b81120e9818662b98b21ad89da2c28ebd084d4c252b87ce53441c342a876639487ce04b90bd06ec01206c8c060678066483813e03c96760a58c9e319808e3c480c605e40ab56f80aa42a4013301819e0008bce00b80120f3904e0ab80de462916a4678c361d98c96471893e04b87ce46b40133018011067c05e30190f200b945608894e630d8c9e319813e4759022031905903dc0f6) (ReplayFast.packedGroup 6 0x15c04e000801601989d600480820be80560308b69015c066275811a2ac8ab62a794426fa80562898f566b0408367b85422a79a0e2fd9a19015d0da30190cd013c06a027805640480563fb808e420804e424851202a90ce06d90f22cf808241c40ab01390927278e5a049819e46f8e521d58a3242f80162fb8be62bc8826404947202a408f004804e015909239690f22cf8fee12690120c5907227281b202090ce1d5801603e81e212181f5020c1d6463814a07a405701380123038ff64258ba6015818e1269016774851e0759c960ae8c9634784ca0f581e21044057303804e42591be3948ba63fd8e662d181b614480561d590d620b87361f890160759c963b2822a19c8c99015c04e42591be3948e6600590c62fb8be62bc8826064901642c81d6015832e435404f74298c2005401f4208c06423400f208854200080b607f807a00384e6703810a08e804d003c0b61ce808e004801e020800e0c08c321d695f902dc01e03b408f02388e231e408f1ce801e26e808e10280e602d82460c0800e0c7810a703824601e801e07f886209b80ee01340b7023873a00789ba1028361023c54637a8419020c24601e81fe703810a34182ae21882d6013401f1ce801e020808a437801d01cc8ea0c78011007c08e01e80721e7878a70982460078619023c08e01c801200582f5023dc3a01cc08a0a28072198808a1c6808e5f082f5023c8221e8878a37a8bea0b0800901cc81e1e7878a19a8612183828e093406f410934e00c9205008c67a2a29c59005c016151968200840534d484ee4bd4023008804b01b801e004402330c80120d1832200582be0869c3e008804a02d8226232849a12982623759021012dba62f88baa1268335008c01208682be70f829a0c8801614f88da0898c4a2f680720b190e20088b1e1268b0e2cc8186071811216b804a2ab819a1ab404b08682be05c87f6246813a3758115005c01630c842100fcb666bb4017004803e5a0804a023801600488da08b8bda0a680d62c38111005c22e00488da2f6803e5a08016274829a061822e00f854a5a080120a688da2f68016012808e5dd807a2da8002014802227490e20c88bc216b816a12a85325b981c6094990a1ab8b1e4ac813a1fd8aae13e850a1a19c5a34a8a7a05d81fa03e9bfe33283a20368d727719a0505ac8762c792b210493f2115844e114892205a87f5023cc320af404b30c8219005c3220b88c4a0d480164f2832a210807a0868829005c3523a78016000804a70f975e0bc971d012c00e0bc975900fc22e2f688da00482de150829a00f8c4a0d481de1ff804a01e840a0b282825dd846e48a404b0d4804a20a800200382fa01fd6b22fd969500fc0120a6832223682de08b8bda2748ab22ad8f56729800201f8f4200f9642023407f3d5802201f8616023c5420ba81e2004819e2c792b209284124fc8b5a1fd808e1168eb200382fa58f96865a595ba0728041023cb5a1ee8921012c842205804a17497b202382fa5c7422f2368012089822e5b4898a2638c321ce824a20a422f262898e264801208b830620a878e1eb824a0a28b950c1c78a1e880020038b960bc82fa2ac8c3259e411747b8a7a62581160c183410cfd24213b922d051c16248d814649e410f470810d02fc0be17390190a0c32a5dd80163a797d5005c6b601285f2005404f1e9879e1d1804d03fc33e0fc402f12d838a0c4802d02cc1f602c80f60d680fe0a08302672435b60d8302614402f00b84b50d5c8665dd435308b898e3a588da312434b0a98a620d2434f3f39b462d89b510d2c2a60ad88290d1c03e0088f410d0d9de68f837e0dc992648c99c10cfc33e0c082fa68e433f67783126b940470118be50c9d942442991d049c8722208125090c322729412f218812d08ec326090419b08e8011056c15a004407301c8655049c19a0498be50cec59e435901605290790bdc00e0bd82f20c097650bdd74a0bd97bd09ccff20ce984663b827261a433b0e1837a616418b44486d244340bf5a98189013c0be01341f707d833a67583126af433b0be8302685430b0c2967a5aa830e5a3430b0c283060c497650c2d7be0c297490bfce6200397be0bf968d099c4f22f382650cdc3fe10743332ba8bbd0cbc7ca5c98d910bacbb213941d30ba81d26c882f26b941d30c381d10badb626b282f66c1412f21c863204b41df0ba81dd007c2ea00740470ba8045040c2ea040401300483b102dc2ea02d432b0ba9d0106ac2ea06a43270ba83bd0c8c2ea26a40730ba80710c7c2ea30f42570ba825508ec2ea08e415b0ba81590c6c2ea3b043170ba8b8d0bbc2ea57642e70ba86510b8c2ea74342df0ba93e50b5c2ea55042cf0ba93f90b1c2ea10e42b70ba877d0abc2ea0b542a70ba87d90a6c2ea2ce42970ba85950a4c2ea59f428f0ba95b10a2c2ea708427f0ba95fd09ec2ea46c42770ba921109bc2ea13f426b0ba8a15097c2ea53e41130ba8111096c2ea6fc424f0ce83b1091c32e0ec42430c583b1)) (q (ReplayFast.packedGroup 6 0x800a004854a003830a214834a307400f00480165a08662199800e08682be260401b0008221003cf7208740030008006152800a069854a00280120868c1e0af801610f84d2104400301080162758ab62ac802a05f80120468b2a001802605b8f720708a9e2c281061e5923209580025109bea035800e001800a004854200681ee00c832654582fa0349811003c00647b808615080de003803e607402701080162758ab62ac802a035800a08082060098056029402b51080ee1fc802a183803672e40430008006004811a2c28b26002824a01082fe057804e01291ee15080fd013c0ee0909ca60aa803606e404b07d80b202095d20ac80f1010c006002824a00482060a98f5609a816e26882560028012150882a1e898fe03b807e0c480f647b97dd00fc0ca033400b05681e20028072001801243781e207f876a010803e15184021378c3201e831e0a282922b08156073827603b804a00380de01b895610c93523c88265012c11610c80e609990f6564957a0eb814203e403f0048006010807201e823201290de1da850a078803d012c01205781aa63d404300490de01c876a1428006078853200fd02201a87aa02e8116085809100cc0be3018145007cc1e0088015003d136007803244140070018c32001824a003804e00f8012005865a199821a0528022260882a0cc841d00fc012005865a0868022236882a0c689d62b7400f00180120a5800d009c01200d886e21f8202009888a22481023a68eea2a78ab20388e6e4b08056031853a09c400f0008006005808a0e68012150854600380a2014803e13b8fc243d9296031851e741805e327847e198812a3198076108817a06f82ce04d863a058403f00580123d28002014809608f89d62ac802a27280ee006da36017400f00180160038032007400f1518006005808a004824a10884122b880c206581a20c1843d001c0120038042001804e150801a03f8002301803e019925900fc01215080fe147852e023401b001804e010800e0009c26151839a0048dea056803e036821200684ee060401b44092a2031809e016400700482ee001854a010800e307815a1418049001c49a010801a1038005006c4a6092801a307400714f8012001827e02681120008bce0b4409f34e8d51023cc065034067146851e0cf404b065823e01a8bba303803256f81660834043010806602d40434a9809e02281e2150809e00480fe010801203f804a023801e03191f1027c04600440670c58011003c00e013c2ee004400f004800e013810e01980aa150815a03f800202584ee027410f02a804e003811e0048bee4a9808a539955a26c854212c9292102851e03f40ab307800e02a80b70788c1d02ac15a00240670768001013c00e302811d003c002003801202d804e09f9c2637a854600f400f01380b6004827e02a800e00080760768052129811a2c9806611f80a102dc00e013853613d809b004827e074401b00480460068005013c00e00482ee013407752784ee51a404f307801215084f603f401b09782b601382d9003c00e01d8542006407700480760a2849a0048ac22b3827a61280020bd813202d815a02640b701e81fe2108a3228b82e64c181862fb4077150800f5de82ca0438012437800e02a807a0c7828a217886202d88666f582e601d410f00482ee27280fd027c51e4a5409b02682f20c39abe6538b6e0ce409b026833a2db81e66a4409b657830264f408b0788023092808a048812a008842258484120268c1e0bf9d0a150812e04380fe06f9229026c022104842204a8122092808a277865a2f6843e054821a0498542043402304e84a6022809a151814a008811e027803206b413b27c8546307409b129849a02281f2151813a252809a08d9365049cbb2049414b1988c1d049c542139410f2b883fe2cb8406043404f38a96d100fc03e0138b6e0c087b1036d2de0e690424d3806e481913e4c8813e1f880d9001c1260c288520018c1e049c546108411b2e2828a1084057015984e0468e1a60f411b0a88781045c19639f4063214830a01841130459ae20449b31045dae20c382f26bc41130c09aa903ed962656875264540e73c580c63c740cf03384324c240df40e84323ff40d303780c603490aa10c900d037c01e3c580320624057613829e01540d727c8015030c98a2ef40b70c7807a0d540ab37a8bed023c466020c35a0c482fa62440670c781f5015c2860ac983100fc34e013830200f87b1013c04e6d68b626d5404f2db8b666e7401f01384a6007804e0788b1e108401f01384a60238056007854200681a6307401f0138066037811a76c808e000805600480aa11f801e413820a03b83c602080d263c831261140ab092801207d820604280825e28061023c15a013408307b851a14b816e4024057013815a013811a0049db20e780de019824a015847e007904e03b83c6034808260e85422ac8a9e68d8bf661540830a780821508ab22a79a362fd990d020c01215288a65738349) (ReplayFast.packedGroup 2 0x19d0a005d6820028016008800600780020028412134854a0e69022045806a1ea809204f80c606c8db5007c006002801a1508012104803a133821a10f8c1d006c00613884e6002854a00080121088f560a996d20538e29003c10a0188011000c00a004801a000801e5a08045000c01a))) (q (ReplayFast.packedGroup 1 0x1400300580067428016002800e004800201a81161ea902204f802e5bc80ae02c400f004801e003810a0968019003c00a0058542003401f) (ReplayFast.packedGroup 0 0x80ea))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h96 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u77 := (R u80 (R u78 (R u70 (zu 13 1 [12,15,5] (by decide)) 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 (zu 13 1 [15,9,5] (by decide)) 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 (zu 13 1 [15,5,45] (by decide)) 70) 78) 80)
  have u79 := (R u96 (R u80 (R u78 (zu 15 1 [14,13,31] (by decide)) 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 (zu 15 1 [13,11,31] (by decide)) 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 (zu 15 1 [13,31,47] (by decide)) 78) 80) 96)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24975 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (R (zp true [7,14,22] [] 0 0 (by decide)) u72 72) u79 79) u87 87),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u90 Z1335 90),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk45.1.2.2.1.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R u64 (R u63 (zu 63 0 [62,61,55] (by decide)) 63) 64)⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [7,59,61] [] 0 0 (by decide)) u72 72),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),(zp true [35,37,55] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u79 79) u84 84),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1881,(zp false [3,54] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨Z2780,(zp false [17,23,53] [] 0 0 (by decide)),Z2780,Z2780⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1104,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1104,Z1104⟩,⟨Z2068,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2068,Z2068⟩,⟨(R Z2972 u26 26),(zp false [23,27,53] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u84 84),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1391,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1391,Z1391⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 4 (by decide))⟩,⟨⟨Z309,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),Z309,Z309⟩,⟨(R u96 (R u80 Z1659 80) 96),(zp true [37,38,61] [] 0 0 (by decide)),(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨Z2659,(zp false [6,20,27] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 33 2 (by decide))⟩,⟨⟨Z959,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u79 79) u87 87),Z959,Z959⟩,⟨Z1943,(R (zp false [9,18] [46] 0 1 (by decide)) u74 74),Z1943,Z1943⟩,⟨(R (R Z2837 u87 87) u127 127),(zp false [17,51,53] [] 0 0 (by decide)),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨Z1149,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1149,Z1149⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [23,27] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,(zp true [28,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u72 72) u112 112),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1423,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1423,Z1423⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1774,(zp true [38,55,61] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.2.1.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 44 0 (by decide))⟩,⟨⟨Z997,(R (zp true [14,38,61] [] 0 0 (by decide)) u79 79),Z997,Z997⟩,⟨(R Z2020 u47 47),(zp false [17,24] [46] 0 1 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u64 Z2855 64),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76)⟩,⟨⟨Z1165,(zp true [21,26,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3098,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3098,Z3098⟩,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨Z141,(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),Z141,Z141⟩,⟨Z1477,(R (zp true [28,37,47] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1850,(zp false [3,18] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨Z2757,(zp false [17,18,30] [] 0 0 (by decide)),Z2757,Z2757⟩,(zb 53 0 (by decide))⟩,⟨⟨Z1064,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87),Z1064,Z1064⟩,⟨Z2052,(zp false [18,23] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨(R Z2888 u128 128),(zp false [20,27,54] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩,(R (zp true [14,61] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨(R Z1225 u32 32),(zp true [21,38,61] [] 0 0 (by decide)),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u107 Z2241 107),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(m.sepC 61 (by decide)),(R (zp true [47,61] [16] 1 0 (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (R (zp true [7,14,47] [] 0 0 (by decide)) u72 72) u79 79) u112 112),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (zp true [22,35,37] [] 0 0 (by decide)) u87 87),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R (R u45 Z2312 45) u47 47),(zp false [3,6,17] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u64 (R u63 (zu 63 0 [62,55,47] (by decide)) 63) 64)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,14,38] [] 0 0 (by decide)) u76 76) u79 79),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u63 Z1585 63),(zp true [35,38,55] [] 0 0 (by decide)),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,53,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨(R Z904 u26 26),(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1885,(zp false [6,20] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2785,(zp false [17,27,51] [] 0 0 (by decide)),Z2785,Z2785⟩,(m.conC 6 (by decide))⟩,⟨⟨Z1113,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1113,Z1113⟩,⟨Z2078,(zp false [20,33] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨(R u90 Z2982 90),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z35,(R (zp true [7,21,55] [] 0 0 (by decide)) u72 72),Z35,Z35⟩,⟨Z1398,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),Z1398,Z1398⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [37,41,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2666,(zp false [6,23,27] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 35 2 (by decide))⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (zp true [14,26,61] [] 0 0 (by decide)) u79 79),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u70 Z1973 70),(R (R (zp false [9,29] [40] 1 0 (by decide)) u74 74) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2841,(zp false [18,23,27] [] 0 0 (by decide)),Z2841,Z2841⟩,(R (zp true [7,41] [16] 1 0 (by decide)) u72 72)⟩,⟨⟨Z1153,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),Z1153,Z1153⟩,⟨Z2175,(zp false [23,30] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩,(zp true [28,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u72 72) u112 112),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1437 u26 26),(zp true [26,41,61] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1781,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨bk113.2.2.1.1.1,(zp false [6,33,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 47 1 (by decide))⟩,⟨⟨Z1001,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u79 79) u112 112),Z1001,Z1001⟩,⟨Z2026,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2026,Z2026⟩,⟨Z2859,(zp false [20,23,27] [] 0 0 (by decide)),Z2859,Z2859⟩,(R (zp true [11,59] [16] 1 0 (by decide)) u76 76)⟩,⟨⟨Z1172,(zp true [21,28,59] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨bk107.1.2.2.2.1.2,(zp false [27,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3102,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩,(zp true [38,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),Z161,Z161⟩,⟨Z1505,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z1505,Z1505⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 18 5 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1862,(zp false [3,23] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2762,(zp false [17,20,23] [] 0 0 (by decide)),Z2762,Z2762⟩,(zb 53 5 (by decide))⟩,⟨⟨Z1077,(R (R (zp true [19,22,41] [] 0 0 (by decide)) u84 84) u87 87),Z1077,Z1077⟩,⟨Z2056,(zp false [18,30] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨Z2893,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩,(R (R (zp true [19,22] [16] 1 0 (by decide)) u84 84) u87 87)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(zp true [21,41,61] [] 0 0 (by decide)),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64),(zp true [55,61] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u72 72) u84 84),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨bk109.1.2.2.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84) u87 87),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1589,(zp true [35,41,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨Z2626,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩,(zb 29 0 (by decide))⟩,⟨⟨(R Z908 u26 26),(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1889,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1889,Z1889⟩,⟨(R u63 Z2796 63),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(zb 63 1 (by decide))⟩,⟨⟨(R u70 Z1127 70),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R Z2097 u72 72) u112 112),(zp false [20,51] [40] 1 0 (by decide)),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2986,(zp false [23,30,53] [] 0 0 (by decide)),Z2986,Z2986⟩,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u72 72) u87 87),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1404,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),Z1404,Z1404⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (zp true [11,21,61] [] 0 0 (by decide)) u76 76),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1742,(zp true [37,55,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2677 u84 84),(zp false [6,23,57] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 38 0 (by decide))⟩,⟨⟨(R Z988 u87 87),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u79 79) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u70 Z1985 70),(R (zp false [9,51] [46] 0 1 (by decide)) u74 74),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u64 Z2845 64),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R (zp true [7,55] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨Z1157,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1157,Z1157⟩,⟨(R (R Z2203 u74 74) u110 110),(zp false [23,51] [46] 0 1 (by decide)),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u64 Z3063 64),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u96 Z1446 96),(zp true [26,55,59] [] 0 0 (by decide)),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,23,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R Z483 u26 26),(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u74 74) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1005,(R (zp true [14,59,61] [] 0 0 (by decide)) u79 79),Z1005,Z1005⟩,⟨Z2043,(zp false [17,39] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2872,(zp false [20,23,51] [] 0 0 (by decide)),Z2872,Z2872⟩,(R (zp true [14,28] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1204,(zp true [21,35,55] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u63 bk45.2.2.2.2.1.1 63),(zp true [41,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1515 u77 77) u94 94),(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 20 3 (by decide))⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1870,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1870,Z1870⟩,⟨Z2769,(zp false [17,20,39] [] 0 0 (by decide)),Z2769,Z2769⟩,(m.conC 9 (by decide))⟩,⟨⟨Z1093,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87),Z1093,Z1093⟩,⟨Z2060,(zp false [18,53] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(R (zp true [19,55] [16] 1 0 (by decide)) u84 84)⟩,⟨⟨(R Z1278 u26 26),(zp true [21,55,59] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [30,53] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110) u128 128),(R (R (R (zp true [7,11,22] [] 0 0 (by decide)) u72 72) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u84 84),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1383,(R (zp true [22,37,61] [] 0 0 (by decide)) u87 87),Z1383,Z1383⟩,⟨bk45.2.2.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u96 Z1599 96),(zp true [35,55,61] [] 0 0 (by decide)),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2651,(zp false [6,18,20] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 29 5 (by decide))⟩,⟨⟨Z936,(R (R (zp true [14,22,38] [] 0 0 (by decide)) u79 79) u87 87),Z936,Z936⟩,⟨bk109.1.1.2.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2819,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩,(R (zp true [7,21] [16] 1 0 (by decide)) u72 72)⟩,⟨⟨Z1134,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1134,Z1134⟩,⟨(R (R Z2101 u72 72) u112 112),(zp false [20,54] [40] 1 0 (by decide)),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u90 Z2991 90),(zp false [23,53,57] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u72 72) u87 87) u112 112),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1410,(zp true [26,28,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 9 2 (by decide))⟩,⟨⟨Z363,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u87 87),Z363,Z363⟩,⟨Z1768,(zp true [38,41,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2681,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,(zb 41 0 (by decide))⟩,⟨⟨Z993,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u112 112),Z993,Z993⟩,⟨Z1997,(zp false [17,20] [40] 1 0 (by decide)),Z1997,Z1997⟩,⟨Z2850,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2850,Z2850⟩,(R (zp true [7,61] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨Z1161,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1161,Z1161⟩,⟨bk43.1.2.2.2.1.1,(zp false [23,57] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3080,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩,(zp true [37,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1468,(zp true [28,35,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk49.1.2.2.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,6] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2750,(zp false [17,18,20] [] 0 0 (by decide)),Z2750,Z2750⟩,(zb 51 2 (by decide))⟩,⟨⟨Z1009,(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),Z1009,Z1009⟩,⟨Z2048,(zp false [17,54] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2879,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2879,Z2879⟩,(R (zp true [14,41] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1220,(zp true [21,37,59] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk109.2.2.1.2.2.2,(zp true [41,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u72 72) u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),(zp true [28,55,61] [] 0 0 (by decide)),(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨Z2575,(zp false [3,30,53] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 23 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [14,19,28] [] 0 0 (by decide)) u79 79) u84 84),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1877,(zp false [3,39] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨Z2774,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2774,Z2774⟩,(zb 57 3 (by decide))⟩,⟨⟨Z1097,(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),Z1097,Z1097⟩,⟨Z2064,(zp false [20,23] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨Z2946,(zp false [20,53,57] [] 0 0 (by decide)),Z2946,Z2946⟩,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87)⟩,⟨⟨(R u90 Z1284 90),(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.2.1.1.2.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (R u63 (zu 62 0 [63,58,54] (by decide)) 63) 64),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u72 72) u79 79),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u90 Z1337 90),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk45.1.2.2.1.1,(zp false [53,54] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R u64 (R u63 (zu 63 0 [62,61,47] (by decide)) 63) 64)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u79 79) u84 84),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1572,(zp true [35,37,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.2.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 26 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [14,19,59] [] 0 0 (by decide)) u79 79) u84 84),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1882,(zp false [6,17] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2782,(zp false [17,23,54] [] 0 0 (by decide)),Z2782,Z2782⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1106,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1106,Z1106⟩,⟨Z2069,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2069,Z2069⟩,⟨Z2973,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2973,Z2973⟩,(zp true [21,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u72 72) u84 84),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1394,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Z1394,Z1394⟩,⟨(R (R Z2457 u16 16) u47 47),(zp false [3,17,30] [] 0 0 (by decide)),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(m.conC 5 (by decide))⟩,⟨⟨Z310,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u76 76) u87 87),Z310,Z310⟩,⟨(R u96 (R u80 Z1668 80) 96),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨Z2660,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2660,Z2660⟩,(zb 33 3 (by decide))⟩,⟨⟨Z960,(R (zp true [14,26,28] [] 0 0 (by decide)) u79 79),Z960,Z960⟩,⟨Z1955,(R (zp false [9,20] [40] 1 0 (by decide)) u74 74),Z1955,Z1955⟩,⟨(R (R Z2838 u87 87) u127 127),(zp false [17,51,54] [] 0 0 (by decide)),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨Z1150,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z1150,Z1150⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [23,27] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩,(zp true [28,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),Z88,Z88⟩,⟨Z1433,(zp true [26,37,55] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨(R Z378 u16 16),(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1778,(zp true [38,59,61] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.2.1.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨Z998,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u79 79) u112 112),Z998,Z998⟩,⟨(R Z2021 u47 47),(zp false [17,27] [40] 1 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2856,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2856,Z2856⟩,(R (R (zp true [11,47] [16] 1 0 (by decide)) u76 76) u112 112)⟩,⟨⟨Z1166,(zp true [21,26,61] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z3099 u128 128),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(zp true [37,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),Z158,Z158⟩,⟨Z1489,(zp true [28,38,55] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1853,(zp false [3,20] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z2758,(zp false [17,18,51] [] 0 0 (by decide)),Z2758,Z2758⟩,(zb 53 1 (by decide))⟩,⟨⟨Z1065,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),Z1065,Z1065⟩,⟨Z2053,(zp false [18,27] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R Z2890 u128 128),(zp false [20,27,57] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩,(R (zp true [14,61] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨(R Z1226 u32 32),(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2242,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2242,Z2242⟩,(R u64 (zu 61 0 [60,63,29] (by decide)) 64),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (zp true [7,14,59] [] 0 0 (by decide)) u72 72) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk109.2.1.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R u64 (zu 63 0 [61,59,55] (by decide)) 64)⟩,⟨⟨bk65.2.2.2.1.1,(R (R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u79 79) u112 112),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1586,(zp true [35,38,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,9,23] [] 0 0 (by decide)) u74 74),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 27 2 (by decide))⟩,⟨⟨(R Z905 u26 26),(R (zp true [14,21,28] [] 0 0 (by decide)) u79 79),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1886,(zp false [6,23] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨Z2786,(zp false [17,27,53] [] 0 0 (by decide)),Z2786,Z2786⟩,(zb 62 3 (by decide))⟩,⟨⟨Z1122,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1122,Z1122⟩,⟨Z2081,(zp false [20,33] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2983,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2983,Z2983⟩,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1399,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),Z1399,Z1399⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2668,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩,(zb 37 0 (by decide))⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u70 Z1976 70),(R (zp false [9,30] [46] 0 1 (by decide)) u74 74),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u64 Z2842 64),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨Z1154,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1154,Z1154⟩,⟨Z2176,(zp false [23,30] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.1.2.2.2,(zp false [27,51,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩,(zp true [28,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R (R Z1439 u26 26) u32 32),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨bk113.1.1.1.1.1,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 14 1 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1782,(zp true [41,55,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.2.2.1.1,(zp false [6,39,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 47 2 (by decide))⟩,⟨⟨Z1002,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112),Z1002,Z1002⟩,⟨Z2032,(zp false [17,30] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2867,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76)⟩,⟨⟨Z1173,(zp true [21,28,61] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨bk107.2.1.1.1.1,(zp false [27,53] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3103 u128 128),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(zp true [38,61] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z163,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z163,Z163⟩,⟨Z1507,(zp true [28,41,55] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1866,(zp false [3,24] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨Z2763,(zp false [17,20,27] [] 0 0 (by decide)),Z2763,Z2763⟩,(zb 54 0 (by decide))⟩,⟨⟨(R Z1089 u87 87),(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2057,(zp false [18,33] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨bk49.2.2.2.1.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨Z1254,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z1254,Z1254⟩,⟨bk43.2.1.2.1.1,(zp false [30,39] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 61 0 [57,53,29] (by decide)),(zp true [59,61] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u72 72) u84 84),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1360,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z1360,Z1360⟩,⟨bk109.1.2.1.2.1,(zp false [3,6,54] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u64 (R (zl 63 0 [61,59,55,47,31] (by decide)) u32 32) 64)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u63 Z1590 63),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨Z2628,(zp false [6,17,30] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 29 1 (by decide))⟩,⟨⟨(R u90 Z926 90),(R (zp true [14,21,61] [] 0 0 (by decide)) u79 79),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1890,(zp false [6,30] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R u63 Z2807 63),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(zb 63 5 (by decide))⟩,⟨⟨Z1128,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1128,Z1128⟩,⟨(R Z2098 u72 72),(zp false [20,51] [46] 0 1 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u90 Z2987 90),(zp false [23,51,53] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u72 72) u87 87),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1407,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),Z1407,Z1407⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 7 3 (by decide))⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (zp true [11,22,35] [] 0 0 (by decide)) u76 76) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1754,(zp true [37,55,61] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R Z2678 u84 84),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zb 38 2 (by decide))⟩,⟨⟨Z990,(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),Z990,Z990⟩,⟨(R u70 Z1988 70),(R (zp false [9,53] [40] 1 0 (by decide)) u74 74),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2847,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2847,Z2847⟩,(R (zp true [7,59] [16] 1 0 (by decide)) u72 72)⟩,⟨⟨Z1158,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1158,Z1158⟩,⟨(R (R Z2204 u74 74) u110 110),(zp false [23,53] [40] 1 0 (by decide)),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u64 Z3065 64),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩,(zp true [35,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u96 (R u90 Z1452 90) 96),(zp true [26,55,61] [] 0 0 (by decide)),(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,⟨bk49.1.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [9,29,33] [] 0 0 (by decide)) u74 74) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 47 5 (by decide))⟩,⟨⟨Z1006,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u84 84) u87 87),Z1006,Z1006⟩,⟨Z2044,(zp false [17,51] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2873,(zp false [20,23,53] [] 0 0 (by decide)),Z2873,Z2873⟩,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1207,(zp true [21,35,59] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨bk107.1.2.2.1.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u63 bk45.2.2.2.2.1.2 63),(zp true [41,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1516 u77 77) u94 94),(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 20 5 (by decide))⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1873,(zp false [3,30] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨Z2771,(zp false [17,20,51] [] 0 0 (by decide)),Z2771,Z2771⟩,(zb 57 0 (by decide))⟩,⟨⟨(R Z1094 u87 87),(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2061,(zp false [18,54] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R Z1279 u26 26),(zp true [21,55,61] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.2.1.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) u128 128),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1385,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),Z1385,Z1385⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨Z300,(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84) u112 112),Z300,Z300⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(zp true [35,59,61] [] 0 0 (by decide)),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨Z2652,(zp false [6,18,27] [] 0 0 (by decide)),Z2652,Z2652⟩,(m.conC 5 (by decide))⟩,⟨⟨Z941,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u87 87) u112 112),Z941,Z941⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,53] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2834 u127 127),(zp false [17,30,51] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩,(R (zp true [7,21] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨(R u70 Z1137 70),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,54] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2993,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2993,Z2993⟩,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u72 72) u87 87),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1411,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1411,Z1411⟩,⟨bk113.1.1.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z372,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),Z372,Z372⟩,⟨Z1769,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 41 1 (by decide))⟩,⟨⟨Z994,(R (zp true [14,37,61] [] 0 0 (by decide)) u79 79),Z994,Z994⟩,⟨Z2006,(zp false [17,20] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R u64 Z2851 64),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R (R (zp true [11,14] [32] 0 1 (by decide)) u76 76) u79 79)⟩,⟨⟨Z1162,(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),Z1162,Z1162⟩,⟨bk43.1.2.2.1.2.1,(zp false [24,27] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3087,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3087,Z3087⟩,(zp true [37,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,35,61] [] 0 0 (by decide)) u72 72),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1471,(zp true [28,35,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 17 3 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1833,(R (zp false [3,9] [46] 0 1 (by decide)) u74 74),Z1833,Z1833⟩,⟨Z2754,(zp false [17,18,23] [] 0 0 (by decide)),Z2754,Z2754⟩,(zb 51 3 (by decide))⟩,⟨⟨Z1042,(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),Z1042,Z1042⟩,⟨Z2049,(zp false [17,54] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2882,(zp false [20,27,30] [] 0 0 (by decide)),Z2882,Z2882⟩,(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112)⟩,⟨⟨(R Z1222 u32 32),(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.1.2.2.1,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u72 72) u112 112),Z194,Z194⟩,⟨(R (R Z1541 u26 26) u32 32),(zp true [28,59,61] [] 0 0 (by decide)),(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [14,19,35] [] 0 0 (by decide)) u79 79) u84 84),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1878,(zp false [3,51] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨Z2775,(zp false [17,23,30] [] 0 0 (by decide)),Z2775,Z2775⟩,(zb 57 4 (by decide))⟩,⟨⟨Z1099,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u112 112),Z1099,Z1099⟩,⟨Z2065,(zp false [20,24] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨(R Z2968 u26 26),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩,(zp true [21,41] [16] 1 0 (by decide))⟩,⟨⟨(R u90 Z1287 90),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R Z2294 u76 76) u112 112),(zp false [39,53] [46] 0 1 (by decide)),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R u64 (R u63 (zu 62 0 [63,54,30] (by decide)) 63) 64),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u72 72) u79 79),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u90 Z1342 90),(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk45.1.2.1.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u64 (R u63 (zu 63 0 [62,59,55] (by decide)) 63) 64)⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (R (zp true [11,14,21] [] 0 0 (by decide)) u76 76) u79 79),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1583,(zp true [35,37,61] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u79 79) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1883,(zp false [6,18] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨Z2783,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2783,Z2783⟩,(m.conC 7 (by decide))⟩,⟨⟨Z1108,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1108,Z1108⟩,⟨Z2072,(zp false [20,30] [40] 1 0 (by decide)),Z2072,Z2072⟩,⟨(R u90 Z2976 90),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩,(zp true [21,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u72 72) u87 87),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1395,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1395,Z1395⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(m.conC 7 (by decide))⟩,⟨⟨Z320,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z320,Z320⟩,⟨(R (R u96 (R Z1673 u94 94) 96) u128 128),(zp true [37,41,55] [] 0 0 (by decide)),(R (R u96 (R Z1673 u94 94) 96) u128 128),(R (R u96 (R Z1673 u94 94) 96) u128 128)⟩,⟨Z2662,(zp false [6,20,51] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 33 4 (by decide))⟩,⟨⟨Z962,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u79 79) u112 112),Z962,Z962⟩,⟨(R Z1967 u6 6),(R (zp false [9,20] [46] 0 1 (by decide)) u74 74),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2839 u87 87) u127 127),(zp false [18,20,23] [] 0 0 (by decide)),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨Z1151,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),Z1151,Z1151⟩,⟨Z2155,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,(R (zp true [28,47] [16] 1 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R Z1434 u26 26) u32 32),(zp true [26,37,61] [] 0 0 (by decide)),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1779,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨Z999,(R (zp true [14,41,61] [] 0 0 (by decide)) u79 79),Z999,Z999⟩,⟨(R Z2022 u47 47),(zp false [17,27] [46] 0 1 (by decide)),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u64 Z2857 64),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112)⟩,⟨⟨Z1167,(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),Z1167,Z1167⟩,⟨bk107.1.2.2.2.2.1,(zp false [27,30] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3100 u128 128),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩,(zp true [38,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [7,37,61] [] 0 0 (by decide)) u72 72),Z159,Z159⟩,⟨Z1492,(zp true [28,38,59] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk113.1.2.2.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨Z579,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z579,Z579⟩,⟨Z1856,(zp false [3,20] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨Z2759,(zp false [17,18,53] [] 0 0 (by decide)),Z2759,Z2759⟩,(zb 53 2 (by decide))⟩,⟨⟨Z1067,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u87 87),Z1067,Z1067⟩,⟨Z2054,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2054,Z2054⟩,⟨(R Z2891 u128 128),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R (zp true [19,21] [16] 1 0 (by decide)) u84 84)⟩,⟨⟨(R Z1227 u32 32),(zp true [21,41,55] [] 0 0 (by decide)),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64),(zp true [55,59] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u72 72) u79 79),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u79 79),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u63 Z1587 63),(zp true [35,38,61] [] 0 0 (by decide)),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [6,9,29] [] 0 0 (by decide)) u74 74) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 27 3 (by decide))⟩,⟨⟨Z906,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u79 79) u112 112),Z906,Z906⟩,⟨Z1887,(zp false [6,27] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2787,(zp false [17,27,54] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 62 4 (by decide))⟩,⟨⟨(R u70 Z1124 70),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2087,(zp false [20,39] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2984,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩,(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,21,61] [] 0 0 (by decide)) u72 72),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1400,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112),Z1400,Z1400⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2671,(zp false [6,23,33] [] 0 0 (by decide)),Z2671,Z2671⟩,(zb 37 1 (by decide))⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (zp true [14,28,61] [] 0 0 (by decide)) u79 79),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u70 Z1979 70),(R (zp false [9,33] [46] 0 1 (by decide)) u74 74),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2843,(zp false [18,23,30] [] 0 0 (by decide)),Z2843,Z2843⟩,(R (R (zp true [7,47] [16] 1 0 (by decide)) u72 72) u112 112)⟩,⟨⟨Z1155,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1155,Z1155⟩,⟨Z2178,(zp false [23,39] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.1,(zp false [27,53,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩,(zp true [35,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [7,28,61] [] 0 0 (by decide)) u72 72),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u96 (R u90 Z1440 90) 96),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R u96 (R u90 Z1440 90) 96),(R u96 (R u90 Z1440 90) 96)⟩,⟨(R u113 Z2521 113),(zp false [3,23,27] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 14 2 (by decide))⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1784,(zp true [41,55,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u74 74) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 47 3 (by decide))⟩,⟨⟨Z1003,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1003,Z1003⟩,⟨Z2038,(zp false [17,30] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2869,(zp false [20,23,30] [] 0 0 (by decide)),Z2869,Z2869⟩,(R (zp true [11,61] [16] 1 0 (by decide)) u76 76)⟩,⟨⟨Z1201,(zp true [21,35,37] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk107.1.2.2.2.1.1,(zp false [27,54] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3104 u128 128),(zp false [30,33,53] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩,(zp true [38,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [7,38,61] [] 0 0 (by decide)) u72 72),Z164,Z164⟩,⟨Z1510,(zp true [28,41,59] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1867,(zp false [3,27] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨Z2764,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2764,Z2764⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z1090 u87 87),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2058,(zp false [18,39] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩,(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112)⟩,⟨⟨(R Z1275 u26 26),(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 61 1 [60,57,53] (by decide)),(zp true [59,61] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u84 84),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1362,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),Z1362,Z1362⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R (zp false [3,9,29] [] 0 0 (by decide)) u74 74) u94 94),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u63 Z1591 63),(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2649,(zp false [6,17,39] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 29 2 (by decide))⟩,⟨⟨(R u90 Z927 90),(R (R (zp true [14,22,26] [] 0 0 (by decide)) u79 79) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨bk45.1.1.2.2.1,(zp false [6,33] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2810,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2810,Z2810⟩,(R (R (zp true [7,11] [32] 0 1 (by decide)) u72 72) u76 76)⟩,⟨⟨(R u70 Z1131 70),(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R (R Z2099 u72 72) u112 112),(zp false [20,53] [40] 1 0 (by decide)),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u90 Z2988 90),(zp false [23,51,54] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩,(R (zp true [22,61] [16] 1 0 (by decide)) u87 87)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u87 87),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1408,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),Z1408,Z1408⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,18,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 7 5 (by decide))⟩,⟨⟨Z359,(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u87 87) u112 112),Z359,Z359⟩,⟨Z1755,(zp true [37,59,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2679 u84 84),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 38 3 (by decide))⟩,⟨⟨Z991,(R (zp true [14,35,61] [] 0 0 (by decide)) u79 79),Z991,Z991⟩,⟨(R Z1990 u110 110),(R (zp false [9,53] [46] 0 1 (by decide)) u74 74),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u64 Z2848 64),(zp false [18,27,51] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨Z1159,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1159,Z1159⟩,⟨(R (R Z2206 u74 74) u110 110),(zp false [23,53] [46] 0 1 (by decide)),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z3067,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩,(zp true [35,61] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u72 72) u112 112),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1466,(zp true [26,59,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2731,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u74 74) u94 94),Z2731,Z2731⟩,(zb 51 0 (by decide))⟩,⟨⟨Z1007,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),Z1007,Z1007⟩,⟨Z2046,(zp false [17,53] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2876,(zp false [20,23,57] [] 0 0 (by decide)),Z2876,Z2876⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1211,(zp true [21,35,61] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk109.2.2.2.1.2.1,(zp true [41,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (zp true [7,41,61] [] 0 0 (by decide)) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1517 u77 77) u94 94),(R (zp true [28,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 22 3 (by decide))⟩,⟨⟨(R Z750 u47 47),(R (R (R (zp true [14,19,22] [] 0 0 (by decide)) u79 79) u84 84) u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1875,(zp false [3,39] [40] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2772,(zp false [17,20,53] [] 0 0 (by decide)),Z2772,Z2772⟩,(zb 57 1 (by decide))⟩,⟨⟨Z1095,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1095,Z1095⟩,⟨Z2062,(zp false [18,57] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(R (zp true [19,61] [16] 1 0 (by decide)) u84 84)⟩,⟨⟨(R u90 Z1281 90),(zp true [21,59,61] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.2.1.2.1.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u110 110),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84) u112 112),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1387,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z1387,Z1387⟩,⟨bk45.2.1.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z307,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),Z307,Z307⟩,⟨(R u96 Z1656 96),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2653,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2653,Z2653⟩,(m.conC 11 (by decide))⟩,⟨⟨Z957,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u79 79) u87 87),Z957,Z957⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2835 u87 87) u127 127),(zp false [17,30,53] [] 0 0 (by decide)),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,(R (R (zp true [7,22] [16] 1 0 (by decide)) u72 72) u87 87)⟩,⟨⟨(R u70 Z1140 70),(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(zp false [24,30,53] [] 0 0 (by decide)),Z2999,Z2999⟩,(zp true [28,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u87 87),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1413,(zp true [26,35,61] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1770,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 42 2 (by decide))⟩,⟨⟨Z995,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u79 79) u112 112),Z995,Z995⟩,⟨Z2008,(zp false [17,23] [40] 1 0 (by decide)),Z2008,Z2008⟩,⟨Z2853,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2853,Z2853⟩,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76)⟩,⟨⟨Z1163,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1163,Z1163⟩,⟨bk43.1.2.1.2.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3092,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3092,Z3092⟩,(zp true [37,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1474,(zp true [28,35,61] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u76 76) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1837,(zp false [3,17] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2755,(zp false [17,18,27] [] 0 0 (by decide)),Z2755,Z2755⟩,(zb 51 4 (by decide))⟩,⟨⟨Z1044,(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),Z1044,Z1044⟩,⟨Z2050,(zp false [18,20] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2885,(zp false [20,27,51] [] 0 0 (by decide)),Z2885,Z2885⟩,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨(R Z1223 u32 32),(zp true [21,38,55] [] 0 0 (by decide)),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.1.2.1,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),(zp true [35,37,38] [] 0 0 (by decide)),(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 24 0 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [14,19,38] [] 0 0 (by decide)) u79 79) u84 84),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1879,(zp false [3,53] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2776,(zp false [17,23,39] [] 0 0 (by decide)),Z2776,Z2776⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1100,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1100,Z1100⟩,⟨Z2066,(zp false [20,27] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨(R Z2970 u26 26),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩,(zp true [21,41] [32] 0 1 (by decide))⟩,⟨⟨Z1293,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z1293,Z1293⟩,⟨bk45.1.2.2.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(R u63 (R (zl 62 0 [60,58,54,46,30] (by decide)) u47 47) 63),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u72 72) u79 79),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u90 Z1348 90),(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk45.2.1.1.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u64 (R u63 (zu 63 0 [62,59,47] (by decide)) 63) 64)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (R (zp true [11,14,35] [] 0 0 (by decide)) u76 76) u79 79),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1584,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1584,Z1584⟩,⟨bk113.2.1.2.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 26 4 (by decide))⟩,⟨⟨Z883,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u79 79) u87 87),Z883,Z883⟩,⟨Z1884,(zp false [6,20] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2784,(zp false [17,27,30] [] 0 0 (by decide)),Z2784,Z2784⟩,(zb 62 0 (by decide))⟩,⟨⟨Z1110,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1110,Z1110⟩,⟨Z2076,(zp false [20,30] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨(R u90 Z2979 90),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u72 72) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1397,(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨bk49.1.1.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(m.conC 6 (by decide))⟩,⟨⟨Z323,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z323,Z323⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [37,41,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2665,(zp false [6,20,53] [] 0 0 (by decide)),Z2665,Z2665⟩,(zb 33 5 (by decide))⟩,⟨⟨Z982,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z982,Z982⟩,⟨(R Z1969 u6 6),(R (zp false [9,23] [46] 0 1 (by decide)) u74 74),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2840,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩,(R (zp true [7,38] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨Z1152,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112),Z1152,Z1152⟩,⟨Z2174,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2174,Z2174⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,26,61] [] 0 0 (by decide)) u72 72),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R Z1435 u26 26) u32 32),(zp true [26,38,61] [] 0 0 (by decide)),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 11 4 (by decide))⟩,⟨⟨Z406,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z406,Z406⟩,⟨Z1780,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1780,Z1780⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 47 0 (by decide))⟩,⟨⟨Z1000,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u112 112),Z1000,Z1000⟩,⟨Z2025,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2025,Z2025⟩,⟨(R u64 Z2858 64),(zp false [18,51,54] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76)⟩,⟨⟨Z1168,(zp true [21,28,55] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨bk107.1.2.2.2.2.2,(zp false [27,30] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3101 u128 128),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨Z160,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u72 72) u112 112),Z160,Z160⟩,⟨Z1503,(zp true [28,38,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 18 4 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1859,(zp false [3,23] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2760,(zp false [17,18,54] [] 0 0 (by decide)),Z2760,Z2760⟩,(zb 53 3 (by decide))⟩,⟨⟨Z1076,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1076,Z1076⟩,⟨Z2055,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2055,Z2055⟩,⟨(R Z2892 u128 128),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩,(R (zp true [19,21] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R u96 Z1242 96),(zp true [21,41,59] [] 0 0 (by decide)),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64),(zp true [55,61] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u72 72) u84 84) u87 87),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,6,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [61,55,47] (by decide)) 64)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u79 79),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u63 Z1588 63),(zp true [35,41,59] [] 0 0 (by decide)),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨(R Z907 u26 26),(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1888,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1888,Z1888⟩,⟨(R u63 Z2795 63),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩,(zb 62 5 (by decide))⟩,⟨⟨Z1125,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1125,Z1125⟩,⟨(R Z2096 u112 112),(zp false [20,39] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u90 Z2985 90),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩,(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u72 72) u87 87),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1401,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z1401,Z1401⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 6 0 (by decide))⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (zp true [11,21,59] [] 0 0 (by decide)) u76 76),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1731,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨(R Z2676 u84 84),(zp false [6,23,53] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 37 3 (by decide))⟩,⟨⟨(R Z986 u84 84),(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u70 Z1982 70),(R (zp false [9,39] [46] 0 1 (by decide)) u74 74),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2844,(zp false [18,23,51] [] 0 0 (by decide)),Z2844,Z2844⟩,(R (R (zp true [7,47] [32] 0 1 (by decide)) u72 72) u112 112)⟩,⟨⟨Z1156,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1156,Z1156⟩,⟨(R Z2202 u110 110),(zp false [23,39] [46] 0 1 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3052,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩,(zp true [35,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u90 Z1443 90),(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2522,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 14 3 (by decide))⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (zp true [11,35,47] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨bk43.1.1.2.1.2.2,(zp true [41,59,61] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [9,18,29] [] 0 0 (by decide)) u74 74) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 47 4 (by decide))⟩,⟨⟨Z1004,(R (zp true [14,55,61] [] 0 0 (by decide)) u79 79),Z1004,Z1004⟩,⟨Z2041,(zp false [17,39] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2870,(zp false [20,23,39] [] 0 0 (by decide)),Z2870,Z2870⟩,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76)⟩,⟨⟨Z1202,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1202,Z1202⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3105,(zp false [51,53,57] [] 0 0 (by decide)),Z3105,Z3105⟩,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨Z165,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u72 72) u112 112),Z165,Z165⟩,⟨(R (R Z1513 u77 77) u94 94),(zp true [28,41,61] [] 0 0 (by decide)),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1869,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1869,Z1869⟩,⟨Z2768,(zp false [17,20,30] [] 0 0 (by decide)),Z2768,Z2768⟩,(zb 54 5 (by decide))⟩,⟨⟨(R Z1091 u87 87),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2059,(zp false [18,51] [46] 0 1 (by decide)),Z2059,Z2059⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112)⟩,⟨⟨(R Z1276 u26 26),(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [30,53] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) u128 128),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1365,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z1365,Z1365⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u74 74),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u63 Z1592 63),(zp true [35,55,59] [] 0 0 (by decide)),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨Z2650,(zp false [6,17,53] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 29 3 (by decide))⟩,⟨⟨(R Z932 u84 84),(R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨bk109.1.1.2.1.1,(zp false [6,39] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2816,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2816,Z2816⟩,(R (R (zp true [7,14] [32] 0 1 (by decide)) u72 72) u79 79)⟩,⟨⟨(R u70 Z1133 70),(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R Z2100 u72 72) u112 112),(zp false [20,53] [46] 0 1 (by decide)),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u90 Z2990 90),(zp false [23,53,54] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩,(R (zp true [22,61] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (R (zp true [7,22,38] [] 0 0 (by decide)) u72 72) u87 87),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1409,(zp true [26,28,55] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z360,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u76 76) u87 87),Z360,Z360⟩,⟨Z1756,(zp true [38,41,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R Z2680 u84 84),(zp false [6,27,39] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 39 2 (by decide))⟩,⟨⟨Z992,(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),Z992,Z992⟩,⟨Z1996,(zp false [17,18] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u64 Z2849 64),(zp false [18,27,53] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩,(R (zp true [7,61] [16] 1 0 (by decide)) u72 72)⟩,⟨⟨Z1160,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1160,Z1160⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,54] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u64 Z3070 64),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩,(zp true [35,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1467,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),Z1467,Z1467⟩,⟨bk49.1.2.1.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z512,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u76 76) u112 112),Z512,Z512⟩,⟨bk107.1.1.2.2.2.2,(zp true [55,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2734,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u74 74) u94 94),Z2734,Z2734⟩,(zb 51 1 (by decide))⟩,⟨⟨Z1008,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u112 112),Z1008,Z1008⟩,⟨Z2047,(zp false [17,53] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2878,(zp false [20,24,53] [] 0 0 (by decide)),Z2878,Z2878⟩,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1213,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1213,Z1213⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk109.2.2.2.1.1,(zp true [41,61] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u72 72) u112 112),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1528,(zp true [28,55,59] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk113.1.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 23 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [14,19,26] [] 0 0 (by decide)) u79 79) u84 84),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1876,(zp false [3,39] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2773,(zp false [17,23,27] [] 0 0 (by decide)),Z2773,Z2773⟩,(zb 57 2 (by decide))⟩,⟨⟨Z1096,(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),Z1096,Z1096⟩,⟨Z2063,(zp false [20,23] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨Z2942,(zp false [20,51,57] [] 0 0 (by decide)),Z2942,Z2942⟩,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R u90 Z1283 90),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.2.1.2.2.1.1,(zp false [33,39] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110) u128 128),(R (R (R (zp true [7,11,47] [] 0 0 (by decide)) u72 72) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u72 72) u84 84),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1388,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1388,Z1388⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨Z308,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84),Z308,Z308⟩,⟨(R u96 (R u80 Z1657 80) 96),(zp true [37,38,55] [] 0 0 (by decide)),(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,⟨Z2654,(zp false [6,20,23] [] 0 0 (by decide)),Z2654,Z2654⟩,(zb 33 1 (by decide))⟩,⟨⟨Z958,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u79 79) u87 87),Z958,Z958⟩,⟨Z1939,(R (zp false [9,17] [40] 1 0 (by decide)) u74 74),Z1939,Z1939⟩,⟨(R Z2836 u87 87),(zp false [17,30,54] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R (zp true [7,22] [32] 0 1 (by decide)) u72 72) u87 87)⟩,⟨⟨(R Z1143 u94 94),(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [23,24] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩,(zp true [28,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u72 72) u87 87),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1421,(zp true [26,37,41] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk113.1.1.2.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 9 5 (by decide))⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1772,(zp true [38,55,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.2.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 42 5 (by decide))⟩,⟨⟨Z996,(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),Z996,Z996⟩,⟨(R Z2018 u47 47),(zp false [17,23] [46] 0 1 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u64 Z2854 64),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76)⟩,⟨⟨Z1164,(zp true [21,26,55] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk43.1.2.1.2.2.1,(zp false [24,51] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3093,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3093,Z3093⟩,(R (zp true [37,47] [16] 1 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u72 72) u112 112),Z139,Z139⟩,⟨Z1475,(zp true [28,37,41] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 17 5 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1849,(zp false [3,17] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨Z2756,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2756,Z2756⟩,(zb 51 5 (by decide))⟩,⟨⟨Z1063,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1063,Z1063⟩,⟨Z2051,(zp false [18,20] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R Z2887 u128 128),(zp false [20,27,53] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1224,(zp true [21,38,59] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.2.1.2.2.2.2,(R (zp true [7,55,61] [] 0 0 (by decide)) u72 72),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u79 79) u84 84) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1880,(zp false [3,53] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨Z2778,(zp false [17,23,51] [] 0 0 (by decide)),Z2778,Z2778⟩,(m.conC 8 (by decide))⟩,⟨⟨Z1102,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1102,Z1102⟩,⟨Z2067,(zp false [20,27] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨(R Z2971 u26 26),(zp false [23,27,51] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112)⟩,⟨⟨Z1306,(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),Z1306,Z1306⟩,⟨bk45.1.2.2.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u64 (R u63 (zu 63 0 [62,61,59] (by decide)) 63) 64),(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u72 72) u79 79) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
