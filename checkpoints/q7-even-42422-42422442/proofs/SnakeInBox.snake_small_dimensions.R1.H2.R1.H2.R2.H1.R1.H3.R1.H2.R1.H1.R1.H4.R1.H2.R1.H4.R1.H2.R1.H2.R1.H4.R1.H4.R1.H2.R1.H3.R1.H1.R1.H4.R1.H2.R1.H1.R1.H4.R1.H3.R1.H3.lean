import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s31431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 57349) (lf 57349)) (node (lf 103915460059301) (lf 7822347312344609701912) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 7600977402648716738632) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 140750239547404) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803497552822404) (lf 1144003925751349272) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135801968418983) (lf 900806794946347038) (lf 135801968418983) (lf 135801968418983)) (node (lf 696403) (lf 116009885581324) (lf 696403) (lf 696403)) (node (lf 16175194345) (lf 7674692292762348781588) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244535) (lf 9371783753541599313964) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 140751649931332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347516) (lf 8781496947082539794470) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1026915284114751620) (lf 6862945483724127797272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912860231) (lf 8855301948771138011194) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 8560226073697495678984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 8560226102284798001212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1958031) (lf 9372026936926361485336) (lf 1958031) (lf 1958031)) (node (lf 100949364644900102929465358) (lf 8855365009061525962828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 6272631653468280750094) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797121270128132100) (lf 1144003926154002462) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8120623129) (lf 8855446048566051340318) (lf 8120623129) (lf 8120623129)) (node (lf 9003002018649834406036) (lf 1044951121959649300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 8781397866791225835556) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959676955) (lf 1008918479804039244) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 8265096202707324796972) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 855758700151930888) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 8707664936990316838954) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2751782949) (lf 7822194189957278826520) (lf 2751782949) (lf 2751782949)) (node (lf 99135164195684672269221896) (lf 927843785873408058) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 936826793187459084) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 8560226103384309628990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 1080977168320561230) (lf 5436465229) (lf 5436465229)) (node (lf 13503521126143666995278) (lf 8707709957593427836942) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5435940873) (lf 954870334929666092) (lf 5435940873) (lf 5435940873)) (node (lf 34638576115755) (lf 8264979106917989695528) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 1044951123436044330) (lf 1777815) (lf 1777815)) (node (lf 16443654356) (lf 7231970443788607258660) (lf 16443654356) (lf 16443654356))) (node (node (lf 1302559) (lf 1144030864524427348) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 7527136373262611120182) (lf 17248559295) (lf 17248559295)) (node (lf 1843423) (lf 1153002877594271752) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 8560226092389193351210) (lf 3227907) (lf 3227907))) (node (node (lf 128104447385737) (lf 7084387477402337886232) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 8855337980866691924032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 1044925280483049484) (lf 16577781927) (lf 16577781927)) (node (lf 3424585) (lf 8707908152260916215888) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4899020807) (lf 837753098071392280) (lf 4899020807) (lf 4899020807)) (node (lf 7852154901) (lf 7822257243650597011486) (lf 7852154901) (lf 7852154901)) (node (lf 7584096337) (lf 1144046255204139120) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 1153055654555844622) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704425477) (lf 878307492936286266) (lf 5704425477) (lf 5704425477)) (node (lf 1548349) (lf 918826691014000680) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 1071972722408276028) (lf 8120901705) (lf 8120901705)) (node (lf 8121131113) (lf 1153035864822644772) (lf 8121131113) (lf 8121131113))) (node (node (lf 123158188507288) (lf 6198817661073102192664) (lf 123158188507288) (lf 123158188507288)) (node (lf 97926681115941660810297348) (lf 8855364996966898057270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1153014972222357512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 8707718984583891894322) (lf 3440913) (lf 3440913))) (node (node (lf 8633913990596238000266) (lf 864774699392434200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551710789) (lf 9371873836529263165504) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 846774590507466764) (lf 128108474212521) (lf 128108474212521)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 15906349229) (lf 927825094444171288) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 8855365006862502707272) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 1044949469739221004) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 864780749256523806) (lf 1138699) (lf 1138699)) (node (lf 1107986125593821334) (lf 7822338308443889827870) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728707) (lf 116011630624780) (lf 1728707) (lf 1728707)) (node (lf 16175177961) (lf 1153024868632461332) (lf 16175177961) (lf 16175177961))) (node (node (lf 1253401) (lf 107215269593152) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 7822284272944942678060) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 1062977069569114216) (lf 1810587) (lf 1810587)) (node (lf 14020088509751603462204) (lf 1153025969352065062) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 88859811120682653817520134) (lf 7600815246673852039192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 7527172404258653405242) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1153035862943596552) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 1153035866433257532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 16040419471) (lf 6715371534432717832222) (lf 16040419471) (lf 16040419471)) (node (lf 114912858300559) (lf 8855446073854818779212) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307497500845) (lf 8707601871202370748430) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794827) (lf 878307491728326696) (lf 43432789794827) (lf 43432789794827)) (node (lf 335897) (lf 1080950780309930014) (lf 335897) (lf 335897)) (node (lf 729111) (lf 950352990869733412) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 7010528450110397169700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1532059) (lf 112163273277516) (lf 1532059) (lf 1532059)) (node (lf 17114325179) (lf 1008900882584829996) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 1098953083653816328) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 7674692304856976687146) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046766631) (lf 774702707113295896) (lf 7046766631) (lf 7046766631)) (node (lf 114912455614661) (lf 1008908579166224442) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 140747017928716) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 1153049060707205182) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 9371720695450234617886) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192783) (lf 1008922872817385556) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 1153025967741452302) (lf 16175194347) (lf 16175194347))) (node (node (lf 149538950201356) (lf 107213927448620) (lf 149538950201356) (lf 149538950201356)) (node (lf 105016045559987) (lf 7527136365566029725736) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023623) (lf 140752455024682) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 8781496945983028166692) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777367054) (lf 123158389522528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 2105537) (lf 8855301946572114755638) (lf 2105537) (lf 2105537)) (node (lf 1843297) (lf 7674584199774221926408) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1153049059365027882) (lf 3547567) (lf 3547567))) (node (node (lf 10994520700901422022666) (lf 7822257240352062128152) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262142083443769480) (lf 7600977398250670227520) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642343) (lf 140748494503948) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391821) (lf 1153055658985029712) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899151881) (lf 864774695835664408) (lf 4899151881) (lf 4899151881)) (node (lf 303125) (lf 9371783745845017919518) (lf 303125) (lf 303125)) (node (lf 123709085573321) (lf 950352988990685192) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 7010501419716539875348) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295441557) (lf 1008913531397734458) (lf 14295441557) (lf 14295441557)) (node (lf 4094124077) (lf 1008898683561574440) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 140750105600060) (lf 14564368585) (lf 14564368585)) (node (lf 8389615731) (lf 8781713118765142343716) (lf 8389615731) (lf 8389615731))) (node (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 8855446061760190873654) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 7231970428395444469768) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 7231979464182001549372) (lf 3375385) (lf 3375385))) (node (node (lf 59926403964965) (lf 7822320290746845429784) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 954868682440998976) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 855787287454646284) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 1564843) (lf 954846692208443416) (lf 1564843) (lf 1564843)) (node (lf 1062970472298815690) (lf 8855446071655795523656) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129722662989) (lf 1062977062656868364) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5033517067) (lf 927848736225869854) (lf 5033517067) (lf 5033517067)) (node (lf 450601) (lf 918821193724297246) (lf 450601) (lf 450601)) (node (lf 64327135043605) (lf 17181597708) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952553) (lf 9003074038853966594068) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893321) (lf 954873085252239432) (lf 10268893321) (lf 10268893321)) (node (lf 69823216705567) (lf 864785694777147436) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 140753327775852) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 1153035864956862502) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875314855) (lf 756688308335345688) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 9371846811632964010042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 1153049057083326472) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 1153049060572987452) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 1974445) (lf 8264898036627138740254) (lf 1974445) (lf 1974445)) (node (lf 8191291231262545068174) (lf 9372026965513663807564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218401956012) (lf 7674593210272011567118) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 113810124955787) (lf 1080971124227833896) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120705065) (lf 1144001175227432990) (lf 8120705065) (lf 8120705065)) (node (lf 974919) (lf 950352991003951142) (lf 974919) (lf 974919)) (node (lf 7852679253) (lf 8781415881189735350308) (lf 7852679253) (lf 7852679253))) (node (node (lf 12550627475) (lf 113260637388878) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833759) (lf 94566322470956) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 6272532570977943535624) (lf 1843421) (lf 1843421)) (node (lf 141304291786976) (lf 9002857878166480322602) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 57727112224777) (lf 7379517368183718068248) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013061) (lf 1080966173472718906) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 140747420631052) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 8560226106682844512324) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 756694357796782104) (lf 11208302727) (lf 11208302727)) (node (lf 417829) (lf 8264961087021922041886) (lf 417829) (lf 417829)) (node (lf 62127843418185) (lf 116556555026516) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 8707800029585975410702) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 900827140072210486) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 8855301938875533361192) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 1062965522482430002) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 8707718976887310499876) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140077751713934) (lf 131954482544752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 7527172402059630149686) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 1153011673687425032) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326217) (lf 7010609522600271380530) (lf 3326217) (lf 3326217))) (node (node (lf 10994736881380117200906) (lf 837753101896597528) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7181295691) (lf 918839885153534016) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642313) (lf 801734195516096524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359055) (lf 1153055660864077932) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92919001325703) (lf 927848735823216664) (lf 92919001325703) (lf 92919001325703)) (node (lf 7852236837) (lf 7822284265248361283614) (lf 7852236837) (lf 7852236837)) (node (lf 132505178579145) (lf 1062965519663857672) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662138960) (lf 6936741465019331723284) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2080579607) (lf 102262634995770) (lf 2080579607) (lf 2080579607)) (node (lf 8389140541) (lf 92367299215400) (lf 8389140541) (lf 8389140541)) (node (lf 14564270233) (lf 1062965523287736382) (lf 14564270233) (lf 14564270233)) (node (lf 17114816755) (lf 6936741474914936373286) (lf 17114816755) (lf 17114816755))) (node (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1080963974449463350) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 8781496930589865377800) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 9002866895261339729980) (lf 3522841) (lf 3522841))) (node (node (lf 33538124849165) (lf 900803496679899160) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 1008911877969543232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 1062952873400696844) (lf 1925227) (lf 1925227)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 1368207) (lf 1008889887736987672) (lf 1368207) (lf 1368207)) (node (lf 61028331806735) (lf 9372026963314640552008) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 140753326931980) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3020005387) (lf 89620801847326) (lf 3020005387) (lf 3020005387)) (node (lf 4362526745) (lf 9371873817837565493278) (lf 4362526745) (lf 4362526745)) (node (lf 119311307415701) (lf 140752454795278) (lf 119311307415701) (lf 119311307415701)) (node (lf 1990771) (lf 6936723459416915230756) (lf 1990771) (lf 1990771))) (node (node (lf 972861642219094152) (lf 109964250021960) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200686117051) (lf 8265060173910305767468) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 738665108095467528) (lf 1663131) (lf 1663131)) (node (lf 141304358985967) (lf 9003074048749571244070) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15503515783) (lf 6862963498122637312024) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 918836586618650682) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 747675606019325964) (lf 16443580645) (lf 16443580645)) (node (lf 3309867) (lf 1153052359107919932) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 12953428137) (lf 6715389548831227346974) (lf 12953428137) (lf 12953428137)) (node (lf 1712209) (lf 954876378753957966) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 7674647253467540111374) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13892837519) (lf 864785697394393132) (lf 13892837519) (lf 13892837519)) (node (lf 34638710399027) (lf 8264961092519480180776) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 1098994318696153126) (lf 1777875) (lf 1777875)) (node (lf 8121131093) (lf 7674647265562168016932) (lf 8121131093) (lf 8121131093))) (node (node (lf 1548437) (lf 116559172272212) (lf 1548437) (lf 1548437)) (node (lf 4362592317) (lf 8855274924974350483510) (lf 4362592317) (lf 4362592317)) (node (lf 794719) (lf 8707502788712033533960) (lf 794719) (lf 794719)) (node (lf 1157564758318907584) (lf 8707718980185845383210) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 11342766217) (lf 8264961083723387158552) (lf 11342766217) (lf 11342766217)) (node (lf 119310502109321) (lf 7527172407557188288576) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 846766893925957644) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 1153049061109858372) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 819738699561877528) (lf 11208417415) (lf 11208417415)) (node (lf 4094058517) (lf 7084387480700872769566) (lf 4094058517) (lf 4094058517)) (node (lf 7583965261) (lf 123153624793184) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452495) (lf 8707908115977032499214) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 100066497855542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 7527172394363048755240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385241) (lf 950373883201585212) (lf 5973385241) (lf 5973385241)) (node (lf 17114783975) (lf 8560226089090658467876) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100797081) (lf 139648916504696) (lf 15100797081) (lf 15100797081)) (node (lf 55531042054213) (lf 8265060179407863906358) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821457) (lf 8781397851398063046664) (lf 17248821457) (lf 17248821457)) (node (lf 3326221) (lf 8707709977384637136946) (lf 3326221) (lf 3326221))) (node (node (lf 102815948431499) (lf 7600923333064909127704) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 8265069192104676802624) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 1044928579017981964) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539279))) (node (node (node (lf 110511187370117) (lf 89620399194136) (lf 110511187370117) (lf 110511187370117)) (node (lf 3691405351) (lf 864777998195752990) (lf 3691405351) (lf 3691405351)) (node (lf 1080978823360118984) (lf 116008409006092) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107217) (lf 9002812830075578630164) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 900827140743299136) (lf 10268893319) (lf 10268893319)) (node (lf 12685107373) (lf 8855256905078282829868) (lf 12685107373) (lf 12685107373)) (node (lf 1007699) (lf 1044951125180874820) (lf 1007699) (lf 1007699)) (node (lf 16846250171) (lf 7231970444888118886438) (lf 16846250171) (lf 16846250171))) (node (node (lf 774711505958748292) (lf 711652312329994264) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670170696942895236) (lf 7527136375461634375738) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1153025967338799112) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 8707746011679214305340) (lf 3473695) (lf 3473695))) (node (node (lf 11068532865973856010252) (lf 8855355973274968883224) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939107644646129676) (lf 9372026958916594040896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8255266859) (lf 936853181466918924) (lf 8255266859) (lf 8255266859)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 8265069170114444247064) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301381) (lf 8265060189303468556360) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 936856480001851404) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 878294296917508126) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855784546461073558) (lf 900806795214782494) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942163) (lf 116010422517772) (lf 942163) (lf 942163)) (node (lf 141303419363537) (lf 8560136008302017871892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282224791) (lf 1080969474624847936) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 7379562415175108132908) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 1062965524495695952) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 9002857875967457067046) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10846928731713944436742) (lf 7084306412609045069848) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302181895) (lf 864793391090106426) (lf 5302181895) (lf 5302181895)) (node (lf 1876069) (lf 8707800026287440527368) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 8707800054874742849596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (node (lf 12819194023) (lf 83571206193176) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929432590) (lf 9371873843126332932172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 6936714440123032567822) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 532521) (lf 1008893186003435550) (lf 532521) (lf 532521)) (node (lf 9003002017000365523092) (lf 1062965520469164052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846348531) (lf 1153012775078117412) (lf 16846348531) (lf 16846348531))) (node (node (lf 1302683) (lf 1080976073842098252) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 8855392013067104190508) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 882780298318807048) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099733975230) (lf 1153019372550635562) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 22542605918217) (lf 8264916047727113371672) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754491495030974873608) (lf 9371873833230728282170) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676901) (lf 1044913185854963724) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 8707800055974254477374) (lf 3506491) (lf 3506491)))) (node (node (node (lf 882795696851320965) (lf 3383707) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 3959873587) (lf 7822194193255813709854) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412361) (lf 1080977168588996686) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182222) (lf 1153024868229808142) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5435924489) (lf 1080971124496269356) (lf 5435924489) (lf 5435924489)) (node (lf 34638576050203) (lf 837761897721184296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728711) (lf 1062965521945559082) (lf 1728711) (lf 1728711)) (node (lf 134706416615636) (lf 7674692301558441803812) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960965571011592206) (lf 1144030866671910996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581245) (lf 7600923349557583544374) (lf 1581245) (lf 1581245)) (node (lf 1827023) (lf 6125057697579801018376) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 8707800044979138199594) (lf 3252619) (lf 3252619))) (node (node (lf 15637749897) (lf 7379535382582227583000) (lf 15637749897) (lf 15637749897)) (node (lf 7969930299079227113608) (lf 900825486644019264) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 1062939679260966924) (lf 15503777959) (lf 15503777959)) (node (lf 3457353) (lf 1153049061915164752) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1677795333) (lf 878304192119652376) (lf 1677795333) (lf 1677795333)) (node (lf 499749) (lf 8855274911780210950174) (lf 499749) (lf 499749)) (node (lf 114912858317001) (lf 1144046255204171888) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 6272631656766815633428) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 900827140340645946) (lf 10268876947) (lf 10268876947)) (node (lf 4362575931) (lf 8265069178910537269288) (lf 4362575931) (lf 4362575931)) (node (lf 5973286937) (lf 1098994320172548156) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466164312) (lf 8707908128071660404772) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 303139) (lf 6346391613663047041048) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 927841586850152502) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 6936777487219280986120) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 1153025970157371442) (lf 3457297) (lf 3457297))) (node (node (lf 1417261) (lf 864774699660869656) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8265096213702441074752) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 936846584397053964) (lf 132506789159081) (lf 132506789159081)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 9371873814539030609944) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 927851482454802504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 1062963868517138444) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 878307491057238046) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220062870) (lf 8265060166213724373022) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990867) (lf 116012436029452) (lf 1990867) (lf 1990867)) (node (lf 141303419347153) (lf 8707800032884510294036) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1677893641) (lf 107215269625920) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956063) (lf 8265006130714777223212) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 1062977070374420584) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 8560226090190170095654) (lf 2089087) (lf 2089087))) (node (node (lf 10847144912192639614982) (lf 7822176175558769311768) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 8855337977568157040698) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 8707908112678497615880) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 8707908141265799938108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176328683662) (lf 6862945487022662680606) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967751) (lf 1008918474770874444) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080994218402152652) (lf 1153011674090078222) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43432789794823) (lf 900827139132686376) (lf 43432789794823) (lf 43432789794823)) (node (lf 991273) (lf 9372026940224896368670) (lf 991273) (lf 991273)) (node (lf 680007) (lf 950362886474530852) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 7674611236765148987428) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 1144026468625399884) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 1008900882853265452) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369933) (lf 140746615259144) (lf 8389369933) (lf 8389369933)) (node (lf 141304358904033) (lf 8560136020396645777450) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57727112241161) (lf 9371720692151699734552) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1008908579434659898) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 738671705165299724) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 1153051259730493502) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 1089973376418857106) (lf 6863008537417445982238) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223439) (lf 1008922873085821012) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058063) (lf 7674728318260832927758) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 149538950201352) (lf 1144021519279570988) (lf 149538950201352) (lf 149538950201352)) (node (lf 103916399648939) (lf 7600923341861002149928) (lf 103916399648939) (lf 103916399648939)) (node (lf 1630359) (lf 950362887414054962) (lf 1630359) (lf 1630359)) (node (lf 8121147507) (lf 9002857874867945439268) (lf 8121147507) (lf 8121147507))) (node (node (lf 86441664369572064459407374) (lf 123156242071648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1597507) (lf 864791192066850870) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 8560027915313891016712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 8781713122063677227050) (lf 3178761) (lf 3178761))) (node (node (lf 10994736881380184383522) (lf 8264979098121896673304) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443753096) (lf 7822338327135587500096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500755017) (lf 846767993437601804) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457357) (lf 9003074085033454960744) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899282953) (lf 878307490654584856) (lf 4899282953) (lf 4899282953)) (node (lf 958501) (lf 7379562407478526738462) (lf 958501) (lf 958501)) (node (lf 132505178595529) (lf 950357387037261832) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 7674584206371291693076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408773) (lf 1080971125435793466) (lf 14295408773) (lf 14295408773)) (node (lf 8389107771) (lf 1008898683830009896) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 140752455172156) (lf 14564368537) (lf 14564368537)) (node (lf 8389615723) (lf 9003074047650059616292) (lf 8389615723) (lf 8389615723))) (node (node (lf 1368227) (lf 7379409281792660979736) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 1008906380142968886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 7674692286165279014920) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 7674701321951836094524) (lf 3408153) (lf 3408153))) (node (node (lf 33538124898317) (lf 8265042148516679974936) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 9371900858127027437632) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 882808885621522444) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 1400975) (lf 9371900836136794882072) (lf 1400975) (lf 1400975)) (node (lf 1062970472097464516) (lf 1008916275747618888) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 140753058463756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476885643) (lf 954870333990141982) (lf 11476885643) (lf 11476885643)) (node (lf 450585) (lf 9371864810638310735902) (lf 450585) (lf 450585)) (node (lf 102762974726248130400632900) (lf 17181696012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145169) (lf 1153051256911921172) (lf 16175145169) (lf 16175145169))) (node (node (lf 10268876937) (lf 1008916280780783688) (lf 10268876937) (lf 10268876937)) (node (lf 69823216672799) (lf 9371810775139363586092) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 140753864646772) (lf 2056403) (lf 2056403)) (node (lf 14093884494345342271550) (lf 8707908129171172032550) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 127004935774343) (lf 756688308603781144) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 7600977394952135344186) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1153051256106614792) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 8781713131959281877052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 1581225) (lf 756691606870229022) (lf 1581225) (lf 1581225)) (node (lf 8781650092566125297806) (lf 112158508515404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1067481769849749676) (lf 6936741461720796839950) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13892706443) (lf 107213658980392) (lf 13892706443) (lf 13892706443)) (node (lf 8120705049) (lf 7084324435803647606824) (lf 8120705049) (lf 8120705049)) (node (lf 581655) (lf 950362886608748582) (lf 581655) (lf 581655)) (node (lf 68727597867109) (lf 1153014974101405732) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550627467) (lf 113262784872526) (lf 12550627467) (lf 12550627467)) (node (lf 17114325151) (lf 1144008871808794668) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 6936615357632695353352) (lf 14832804045) (lf 14832804045)) (node (lf 141304291786944) (lf 1153024870108856362) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 7046766601) (lf 7527091320773662916632) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035269) (lf 9372026955618059157562) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 747687700647411724) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 8707800059272789360708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 878294296514854936) (lf 13355786375) (lf 13355786375)) (node (lf 417813) (lf 8855256897381701435422) (lf 417813) (lf 417813)) (node (lf 5436448841) (lf 1144030862041350228) (lf 5436448841) (lf 5436448841)) (node (lf 16175194319) (lf 8781587005880947834894) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 918841538581725238) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 864783495485456424) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 1098994319501459506) (lf 6510288981) (lf 6510288981)) (node (lf 8523800631) (lf 1153025969217847332) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302681) (lf 131954482577520) (lf 1302681) (lf 1302681)) (node (lf 1663171) (lf 900819989085880374) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 6936723444023752441864) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178765) (lf 7231970451485188653106) (lf 3178765) (lf 3178765))) (node (node (lf 12550774955) (lf 9371783742546483036184) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 918839885421969472) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 846770192460890124) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408207) (lf 1153055660998295662) (lf 3408207) (lf 3408207)))) (node (node (node (lf 110511187370119) (lf 954870333587488792) (lf 110511187370119) (lf 110511187370119)) (node (lf 7852236821) (lf 8265006123018195828766) (lf 7852236821) (lf 7852236821)) (node (lf 132506252353741) (lf 1098994316682887176) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792527921232) (lf 1153014973027663892) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3691241495) (lf 107214866939962) (lf 3691241495) (lf 3691241495)) (node (lf 68723839311917) (lf 1144006672785539112) (lf 68723839311917) (lf 68723839311917)) (node (lf 761931) (lf 140751649882174) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 1153014974235623462) (lf 17114816747) (lf 17114816747))) (node (node (lf 3020234789) (lf 8264852997332330070040) (lf 3020234789) (lf 3020234789)) (node (lf 8412670172896167502018) (lf 100063880609846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 9002857859474782650376) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 1153025970828460092) (lf 3359007) (lf 3359007))) (node (node (lf 59927477723173) (lf 9371846792941266337816) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344237589254090412032012) (lf 9371954901322555981888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 1071960072789655564) (lf 7449976939) (lf 7449976939)) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 1958055) (lf 9371954879332323426328) (lf 1958055) (lf 1958055)) (node (lf 61028197556295) (lf 109959485259848) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824881924623630630956) (lf 140753461166092) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5167489035) (lf 107212987891742) (lf 5167489035) (lf 5167489035)) (node (lf 8120705079) (lf 8855392005370522796062) (lf 8120705079) (lf 8120705079)) (node (lf 134704470204565) (lf 950350790772703252) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 7674593222366639472676) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 918828890037256236) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 747672307484426248) (lf 2056347) (lf 2056347)) (node (lf 141304358985919) (lf 1153051258119880742) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 127005875298439) (lf 7084324427007554584600) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 918836586887086138) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 765690004797243404) (lf 15638241477) (lf 15638241477)) (node (lf 3326251) (lf 1153055657642852412) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 16174653609) (lf 6862963501421172195358) (lf 16174653609) (lf 16174653609)) (node (lf 44535523156041) (lf 8855446074954330406990) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856897103) (lf 7231970431693979353102) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 927828394254614662) (lf 864785690951942188) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638710399019) (lf 819747499211669544) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 950357389318963242) (lf 1827033) (lf 1827033)) (node (lf 8389566549) (lf 9002812838871671652388) (lf 8389566549) (lf 8389566549))) (node (node (lf 1810581) (lf 116561319755860) (lf 1810581) (lf 1810581)) (node (lf 175926223028284) (lf 837769594302578742) (lf 175926223028284) (lf 175926223028284)) (node (lf 778319) (lf 6936642379230459625480) (lf 778319) (lf 778319)) (node (lf 141303352131776) (lf 1153025969620500522) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 15637749927) (lf 8855256894083166552088) (lf 15637749927) (lf 15637749927)) (node (lf 128106595131529) (lf 7600959383852160712768) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 855774093314916364) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 1153051260133146692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 878301993096364056) (lf 13356032135) (lf 13356032135)) (node (lf 7852236851) (lf 7379535385880762466334) (lf 7852236851) (lf 7852236851)) (node (lf 62128917192777) (lf 1144037459111116896) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 9003056021156922195982) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 107214598504502) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 7822320299542938452008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288969) (lf 1044951124644003900) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 8707800041680603316260) (lf 17114783927) (lf 17114783927))) (node (node (lf 1581209) (lf 139651063988344) (lf 1581209) (lf 1581209)) (node (lf 46734143692805) (lf 918834387595395126) (lf 46734143692805) (lf 46734143692805)) (node (lf 9445746397716005191888) (lf 1153012773199069192) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293455) (lf 9002857882564526833714) (lf 3293455) (lf 3293455))) (node (node (lf 129205167038635) (lf 7822284261949826400280) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 8855365002464456196160) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 1062942977795899404) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391829))) (node (node (node (lf 110512261111941) (lf 107212585238552) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228309031) (lf 9371810767442782191646) (lf 4228309031) (lf 4228309031)) (node (lf 1080987069898670284) (lf 122605478772748) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194349) (lf 1153019371074240532) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282175639) (lf 918841539252813888) (lf 12282175639) (lf 12282175639)) (node (lf 12953559213) (lf 819749698234925100) (lf 12953559213) (lf 12953559213)) (node (lf 1007691) (lf 1062957271447396420) (lf 1007691) (lf 1007691)) (node (lf 1144052310303654074) (lf 7674692302657953431590) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1026915284316102818) (lf 9371657641756916432920) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172895966150788) (lf 7600923351756606799930) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 7674728314962298044424) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 8781532987974186729532) (lf 3490079) (lf 3490079))) (node (node (lf 11611234469) (lf 918817894920978456) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114897932) (lf 105561438748736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7181262891) (lf 1044939574134423564) (lf 7181262891) (lf 7181262891)) (lf 3539297))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12684992677) (lf 8855364980474223640600) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323589) (lf 8855355999663247949896) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 1062957271447273484) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502150) (lf 878296495940796446) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1107989974220161190) (lf 9371846796239801221150) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 679955) (lf 116011093688332) (lf 679955) (lf 679955)) (node (lf 17248952559) (lf 8707709960891962720276) (lf 17248952559) (lf 17248952559))) (node (node (lf 12282159239) (lf 1080971125838446656) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956091) (lf 7527136367765052981292) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 1098994321514725456) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 1153024869840420902) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144912192706764834) (lf 7379454317788934766616) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13893181639) (lf 864793391358541882) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 8781587002582412951560) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 8781587031169715273788) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 11476983951) (lf 1143997876692516888) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644899552838074382) (lf 8265096220299510841420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823949) (lf 7674584203072756809742) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080497671) (lf 878301994170105896) (lf 2080497671) (lf 2080497671)) (node (lf 532505) (lf 1008893186271871006) (lf 532505) (lf 532505)) (node (lf 729159) (lf 140751649538068) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 6567806592340562624548) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 112163273244748) (lf 1269907) (lf 1269907)) (node (lf 140200551866551) (lf 954857687056285740) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389402717) (lf 936823494652559368) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099197104318) (lf 7010609518202224869418) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112241189) (lf 8855211858086892765208) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 954865383637680186) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 1062927584632881164) (lf 16443547845) (lf 16443547845)) (node (lf 3244351) (lf 8781587032269226901566) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 774706005379743774) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434569) (lf 113258020143182) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 7674701296663068655630) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023080049508360) (lf 94568939716652) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 94905178124558541550665754) (lf 9371783751342576058408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 1071972721200316458) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 8560136017098110894116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960982613777399830) (lf 1080987068958376032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559293) (lf 7822284278442500816950) (lf 17248559293) (lf 17248559293)) (node (lf 2089183) (lf 6936714436824497684488) (lf 2089183) (lf 2089183)) (node (lf 3293443) (lf 1153035865225297962) (lf 3293443) (lf 3293443))) (node (node (lf 1044928033423917192) (lf 7527109335172172431384) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 900825486912454720) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 1071946878649925644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490121) (lf 1153051260938453072) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4899020805) (lf 864774695634100248) (lf 4899020805) (lf 4899020805)) (node (lf 499733) (lf 837756400163045406) (lf 499733) (lf 499733)) (node (lf 123709085573325) (lf 139646433460344) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 6567779561946705330196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408787) (lf 918841538850160698) (lf 14295408787) (lf 14295408787)) (node (lf 35738222026797) (lf 927833890537193512) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901657) (lf 140750105501756) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 8781695104366632828964) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 6715326495137909162008) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 954863184614424630) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 7674647250169005228040) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 1153051258925187122) (lf 3490065) (lf 3490065))) (node (node (lf 33538124898341) (lf 9371810764144247308312) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710733) (lf 8855392024062220468288) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992019110461640) (lf 1098976173398310924) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674276) (lf 8855392002071987912728) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990906280989769924) (lf 8265096218100487585864) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224444023324234301610) (lf 1071971067906097164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 900827138461597726) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 8855355976573503766558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 129756532932620) (lf 1728659) (lf 1728659)) (node (lf 17248952557) (lf 9002947938064399990804) (lf 17248952557) (lf 17248952557))) (node (node (lf 10330573011789929414664) (lf 1144021520621748288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576148511) (lf 8855301941074556616748) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 1099005866588143720) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 8707800042780114944038) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12282306727) (lf 8264898033328603856920) (lf 12282306727) (lf 12282306727)) (node (lf 13893165191) (lf 900822188109135930) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 8781695088973470040072) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 8781695117560772362300) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 1417385) (lf 7084306415907579953182) (lf 1417385) (lf 1417385)) (node (lf 131405666967695) (lf 1008918475039309900) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152620) (lf 6936723447322287325198) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961593097067773902854) (lf 918841537642201128) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 991257) (lf 86869741076510) (lf 991257) (lf 991257)) (node (lf 679959) (lf 140751649669156) (lf 679959) (lf 679959)) (node (lf 68727597867123) (lf 8560054952304818077732) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671579275) (lf 1008919577168183374) (lf 10671579275) (lf 10671579275)) (node (lf 12819292319) (lf 1080958476622889004) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 6051171642093026263048) (lf 15101305045) (lf 15101305045)) (node (lf 141304358904001) (lf 8707709972986590625834) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 2751766537) (lf 6863008534118911098904) (lf 2751766537) (lf 2751766537)) (node (lf 110514274869385) (lf 9371954898024021098554) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 846758097832804364) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 1153052359242137662) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 13087211555) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273685835922) (lf 7084369466302363254814) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965263) (lf 1080980466855444564) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 1153029266276384782) (lf 16175194343) (lf 16175194343))) (node (node (lf 149538950184968) (lf 837769597188259894) (lf 149538950184968) (lf 149538950184968)) (node (lf 138001394393267) (lf 7822284270745919422504) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023575) (lf 950367285460631602) (lf 2023575) (lf 2023575)) (node (lf 8523817079) (lf 1153024869706203172) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546511) (lf 123158389555296) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 864791192335286326) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 8707601867903835865096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 1153051258388316202) (lf 3211529) (lf 3211529))) (node (node (lf 10994736873683535806474) (lf 8855274908481676066840) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 936839987327189004) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490125) (lf 1153051262549065832) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926082057) (lf 900827138058944536) (lf 40134926082057) (lf 40134926082057)) (node (lf 958485) (lf 7527136360068471586846) (lf 958485) (lf 958485)) (node (lf 132506252353743) (lf 950362884595482632) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 9002749779680795328532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954846693886673028) (lf 102262634922019) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570860077) (lf 9371954888128416448552) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272265) (lf 936853181668393022) (lf 15101272265) (lf 15101272265)) (node (lf 8389615675) (lf 1153051257985663012) (lf 8389615675) (lf 8389615675))) (node (node (lf 1400995) (lf 7526983234382605828120) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 9371954895824997842998) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 8560136001704948105224) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 8560145037491505184828) (lf 3424537) (lf 3424537))) (node (node (lf 59927477723179) (lf 8855337958876459368472) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132458639373) (lf 8855446067257749012544) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110232232) (lf 936852081955274764) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 1958059) (lf 8855446045267516456984) (lf 1958059) (lf 1958059)) (node (lf 1062970472298815684) (lf 1080973869785677896) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727060930605) (lf 1071986461069115404) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 1008913529518686238) (lf 13624500363) (lf 13624500363)) (node (lf 991287) (lf 8265069173412979130398) (lf 991287) (lf 991287)) (node (lf 102762089264516544363790356) (lf 950352989393338382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248952529) (lf 1153055654958497812) (lf 17248952529) (lf 17248952529))) (node (node (lf 14563877013) (lf 1080973874818842696) (lf 14563877013) (lf 14563877013)) (node (lf 11732696719620923932726) (lf 8855337969871575646252) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1728667) (lf 140753864745076) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 8781695105466144456742) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12282290311) (lf 9371702677753190219800) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 8265060181606887161914) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 1153055654153191432) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 9003074060844199149628) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 1974441) (lf 756691607138664478) (lf 1974441) (lf 1974441)) (node (lf 8781650092566125265038) (lf 1144026463994839116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994217999302828) (lf 7674611224670521081870) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671480967) (lf 107213659013160) (lf 10671480967) (lf 10671480967)) (node (lf 8120508441) (lf 774711502937882664) (lf 8120508441) (lf 8120508441)) (node (lf 974871) (lf 950367284655325222) (lf 974871) (lf 974871)) (node (lf 68727597867093) (lf 6936777502612443775012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269909) (lf 1008922877850550356) (lf 1269909) (lf 1269909)) (node (lf 9371810785588751548574) (lf 7084387493895012302902) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810645) (lf 7010402333927667777544) (lf 1810645) (lf 1810645)) (node (lf 141304291655872) (lf 7674701312056231444522) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 11342766245) (lf 7600878297068635340824) (lf 11342766245) (lf 11342766245)) (node (lf 114912455598217) (lf 102262903865402) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 765702099425329164) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 9002947964452679057476) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 878296495538143256) (lf 10134610055) (lf 10134610055)) (node (lf 958515) (lf 819742001653530654) (lf 958515) (lf 958515)) (node (lf 62128917192781) (lf 1080987063925211232) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 9002947934765865107470) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013707411) (lf 954870335600754742) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 864783495753891880) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385289) (lf 140751649783858) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 7674728330355460833316) (lf 17114783987) (lf 17114783987))) (node (node (lf 1581215) (lf 10939760760) (lf 1581215) (lf 1581215)) (node (lf 1613893) (lf 900819989354315830) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 7674593206973476683784) (lf 15101272273) (lf 15101272273)) (node (lf 3244301) (lf 7674692309255023198258) (lf 3244301) (lf 3244301))) (node (node (lf 11611234443) (lf 7379562404179991855128) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 9371864829330008408128) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 855777391849848844) (lf 62129453998121) (lf 62129453998121)) (lf 3440975))) (node (node (node (lf 110512261111943) (lf 1008913529116033048) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852040213) (lf 8855301933377975222302) (lf 7852040213) (lf 7852040213)) (node (lf 132506252353737) (lf 140751649439752) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 6936777493816350752788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 102265521143866) (lf 10268893331) (lf 10268893331)) (node (lf 8389107757) (lf 6863008545114027376684) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 140752455188542) (lf 1007709) (lf 1007709)) (node (lf 17114816699) (lf 6936777503711955402790) (lf 17114816699) (lf 17114816699))) (node (node (lf 88255274378863047984037892) (lf 8855148807692109463576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 1144014369366933558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 1153024867827154952) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 7674728343549600366652) (lf 3408159) (lf 3408159))) (node (node (lf 59926403915789) (lf 7600977376260437671960) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 1080969471739166784) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 1098981670956531724) (lf 7315742763) (lf 7315742763)) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 1564815) (lf 1080947481506611224) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465414) (lf 1144024264971583560) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 140753863868428) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167489029) (lf 89620801880094) (lf 5167489029) (lf 5167489029)) (node (lf 3691323417) (lf 954849990474891294) (lf 3691323417) (lf 3691323417)) (node (lf 9003002018649834406084) (lf 950352989795991572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080595987) (lf 954875284275494988) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117047) (lf 7822347323339725979692) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 765686706262343688) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887615) (lf 1153055656166457382) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8486322021408760414342) (lf 7527046284777389129752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 9371864826031473524794) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 846754799297871884) (lf 15638241445) (lf 15638241445)) (node (lf 3506477) (lf 7674728344649111994430) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 16174817449) (lf 7084324430306089467934) (lf 16174817449) (lf 16174817449)) (node (lf 53331750412365) (lf 1008919574282502222) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 7674692289463813898254) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1006739465) (lf 878307491996762156) (lf 1006739465) (lf 1006739465)) (node (lf 33539064487979) (lf 7084387486198430908456) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 950362886877184042) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 1153019372147982372) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1810621) (lf 116559172304980) (lf 1810621) (lf 1810621)) (node (lf 1581247) (lf 837769594571014198) (lf 1581247) (lf 1581247)) (node (lf 1040479) (lf 7674512142180183867400) (lf 1040479) (lf 1040479)) (node (lf 3187075) (lf 7674728333653995716650) (lf 3187075) (lf 3187075))) (node (node (lf 11342749833) (lf 819738703118647320) (lf 11342749833) (lf 11342749833)) (node (lf 128107132035209) (lf 7822320312737077985344) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 882795691481792524) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 1153052359644790852) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 837753097467224088) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3422855189) (lf 7527109338470707314718) (lf 3422855189) (lf 3422855189)) (node (lf 6510223433) (lf 1144037459111149664) (lf 6510223433) (lf 6510223433)) (node (lf 16040911055) (lf 1153049057485979662) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704425491) (lf 100066497888310) (lf 5704425491) (lf 5704425491)) (node (lf 9224218816401005428890) (lf 900812292504485928) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120967257) (lf 1062965523153518652) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 8781587017975575740452) (lf 16577781943) (lf 16577781943))) (node (node (lf 1843353) (lf 139648916504700) (lf 1843353) (lf 1843353)) (node (lf 55531042086981) (lf 918834387863830582) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 6936741458422261956616) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 1153024870645727282) (lf 3375377) (lf 3375377))) (node (node (lf 12550758539) (lf 8265006119719660945432) (lf 12550758539) (lf 12550758539)) (node (lf 8634004080183119200394) (lf 927847084408291392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 1071950177184858124) (lf 128108608430249) (lf 128108608430249)) (lf 3424597))) (node (node (node (lf 110512261243017) (lf 89620399226904) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638307680295) (lf 7527172388865490616350) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080987069898670280) (lf 122606552645644) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363561) (lf 7010609506107596963860) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 105565801365676) (lf 7084387488397454164012) (lf 105565801365676) (lf 105565801365676)) (node (lf 614427) (lf 1062965523690389572) (lf 614427) (lf 614427)) (node (lf 68727329366077) (lf 8560136018197622521894) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412490009117514285188) (lf 6346436649659320827928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 7822284280641524072506) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 9002893888271801679880) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 9002893916859104002108) (lf 3522847) (lf 3522847))) (node (node (lf 12684992683) (lf 918817895189413912) (lf 12684992683) (lf 12684992683)) (node (lf 114912724082885) (lf 1144019866925072448) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 1062953972912341004) (lf 16040960235) (lf 16040960235)) (lf 3162467))))) (node (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 15906218149) (lf 927825094175735832) (lf 15906218149) (lf 15906218149)) (node (lf 130306960662733) (lf 918844283200045128) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 140750642249740) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812294652502148) (lf 837759151492251678) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1107989974220161174) (lf 7600977379558972555294) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1745107) (lf 122608163454988) (lf 1745107) (lf 1745107)) (node (lf 16175194321) (lf 9002857866071852417044) (lf 16175194321) (lf 16175194321))) (node (node (lf 6715326495144419672198) (lf 105564055994432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 7600923344060025405484) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 140751650029648) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 7674701309857208188966) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144904496058220550) (lf 7527028270378879615000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 9371810782835944980538) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 9002947931467330224136) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 9002947960054632546364) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 16040419495) (lf 1143997876692549656) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967755) (lf 954875279242330188) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 8560027918612425900046) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5301854223) (lf 837761900606865448) (lf 5301854223) (lf 5301854223)) (node (lf 991297) (lf 1080950780041494558) (lf 991297) (lf 991297)) (node (lf 974937) (lf 140752454844436) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 6936741473815424745508) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269899) (lf 112161125793868) (lf 1269899) (lf 1269899)) (node (lf 12819325087) (lf 8855446056262632734764) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1062924286097981448) (lf 6241820749) (lf 6241820749)) (node (lf 9445881518900173848766) (lf 7231970447087142141994) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2751782921) (lf 774702706844860440) (lf 2751782921) (lf 2751782921)) (node (lf 99135754527527676485861384) (lf 954865383906115642) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1071934784021839884) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 1153035866567475262) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 837769598262853778) (lf 774706005648179230) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465225) (lf 1144027563506466894) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090831) (lf 8560145012202737745934) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023080049508360) (lf 107213927415852) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 94905178115550791936065562) (lf 7379562412976084877352) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1728663) (lf 1098994318964588586) (lf 1728663) (lf 1728663)) (node (lf 16443539668) (lf 8707709969688055742500) (lf 16443539668) (lf 16443539668))) (node (node (lf 10551960982613777399822) (lf 123156242038880) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559293) (lf 8265006136212335362102) (lf 17248559293) (lf 17248559293)) (node (lf 1826975) (lf 7231862342004387381256) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 8707908131370195288106) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 7600896311467144855576) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 9371846814931498893376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 1098968476816801804) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 1153052360450097232) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2751668233) (lf 864780748853870616) (lf 2751668233) (lf 2751668233)) (node (lf 958525) (lf 837756400431480862) (lf 958525) (lf 958525)) (node (lf 132505178595533) (lf 950340894362599432) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 6936714443421567451156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876933) (lf 954870335869190202) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311931) (lf 954855488033030184) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272277) (lf 140751649865788) (lf 15101272277) (lf 15101272277)) (node (lf 8523849851) (lf 1153049058962374692) (lf 8523849851) (lf 8523849851))) (node (node (lf 352291) (lf 6862900447727854010392) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 954863184882860086) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 7010609499510527197192) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 1153055656971763762) (lf 3522833) (lf 3522833))) (node (node (lf 24741897609229) (lf 7527172385566955733016) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 954868682172563520) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461608) (lf 140749434142732) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 1400999) (lf 954846691940007960) (lf 1400999) (lf 1400999)) (node (lf 1062963875027697860) (lf 954873080219074632) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 140751447654412) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 918841536971112478) (lf 2885804043) (lf 2885804043)) (node (lf 532535) (lf 918821193455861790) (lf 532535) (lf 532535)) (node (lf 1744981) (lf 134154579509260) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 1153035863748902932) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893333) (lf 918844288233209928) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 864785694508711980) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 1099008065611399276) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 8781587019075087368230) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100616656707719) (lf 8855193843688383250456) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 900822188377571386) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 9003056017858387312648) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 9003056046445689634876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 1581229) (lf 7600815249972386922526) (lf 1581229) (lf 1581229)) (node (lf 8781650092566125297862) (lf 9371954907919625748556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855504637150434525356) (lf 7010510423617259749390) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480971) (lf 1008913530189774888) (lf 10671480971) (lf 10671480971)) (node (lf 4362412057) (lf 1144001175227400222) (lf 4362412057) (lf 4362412057)) (node (lf 778263) (lf 140752454975524) (lf 778263) (lf 778263)) (node (lf 66528306159701) (lf 8707628904894762926116) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12550660251) (lf 1008919579315667022) (lf 12550660251) (lf 12550660251)) (node (lf 17114325175) (lf 1080958476891324460) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 6124958618387998687240) (lf 15101305037) (lf 15101305037)) (node (lf 141303419248833) (lf 8781496949281563050026) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7046766629) (lf 7084369463003828371480) (lf 7046766629) (lf 7046766629)) (node (lf 114912455614601) (lf 1080966173204283450) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 1098959680723648524) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 1153055657777070142) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 878288798956634136) (lf 10134560903) (lf 10134560903)) (node (lf 499763) (lf 7379517371482252951582) (lf 499763) (lf 499763)) (node (lf 53331750395977) (lf 1080980467123880020) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735759) (lf 8560226076996030562318) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 878307492667850806) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 8265006128515753967656) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 1044951123972915250) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147495) (lf 7674701308757696561188) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095695) (lf 1144037463741677664) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 9371810780636921724982) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 8781388844198808289288) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293449) (lf 1153055656434892842) (lf 3293449) (lf 3293449))) (node (node (lf 90068884532266470469812234) (lf 837753101628162072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302231115) (lf 8855355995265201438784) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227529) (lf 140748628738060) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539277) (lf 1153055660595642472) (lf 3539277) (lf 3539277)))) (node (node (node (lf 79791760605869319544422404) (lf 918841536568459288) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4093943829) (lf 7600923336363444011038) (lf 4093943829) (lf 4093943829)) (node (lf 123709085556937) (lf 1004406080123928584) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662171728) (lf 1153011674492731412) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1237015) (lf 102265521111098) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 1080956277599633448) (lf 4362575917) (lf 4362575917)) (node (lf 15101272217) (lf 950373883335802942) (lf 15101272217) (lf 15101272217)) (node (lf 8523833403) (lf 1153055656032239652) (lf 8523833403) (lf 8523833403))) (node (node (lf 1466531) (lf 7600770210677578252312) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1080963974181027894) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 8707709954294892953608) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 8707718990081450033212) (lf 3490073) (lf 3490073))) (node (node (lf 59926403964941) (lf 900803496411463704) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 1008911877701107776) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992018976014504) (lf 1044938474622779404) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 1564839) (lf 1008889887468552216) (lf 1564839) (lf 1564839)) (node (lf 1695823) (lf 1080973870054113352) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 1099008059235991564) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 909820593553129611) (lf 1080971123556745246) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4362526761) (lf 927828392979054622) (lf 4362526761) (lf 4362526761)) (node (lf 102762974726248130400632852) (lf 140751649488910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107210014928) (lf 6272640672762163413028) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563877001) (lf 109964249989192) (lf 14563877001) (lf 14563877001)) (node (lf 106115691405495) (lf 900814491527741484) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 639585914816921608) (lf 2056395) (lf 2056395)) (node (lf 141304358985975) (lf 1153049059096592422) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 15503646887) (lf 6715389545532692463640) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 8855355991966666555450) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 738668406630367244) (lf 15906709733) (lf 15906709733)) (node (lf 3244331) (lf 1153051259596275772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 1974465) (lf 9371702681051725103134) (lf 1974465) (lf 1974465)) (node (lf 8781650092016033906830) (lf 8265096221399022469198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1153014972625010702) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 864785690750451747) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 7084369471799921393704) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 1062965521677123622) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389599349) (lf 7010564478907416199204) (lf 8389599349) (lf 8389599349))) (node (node (lf 1548443) (lf 1080980471888609364) (lf 1548443) (lf 1548443)) (node (lf 1581121) (lf 7527109351664846848054) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 7674485120582419595272) (lf 1810637) (lf 1810637)) (node (lf 1157564758318907584) (lf 8560145027595900534826) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 92919941079177) (lf 7822239225953552613400) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 1144016568390189114) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 801730896981164044) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 1153035866970128452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 819738698689306648) (lf 13355835527) (lf 13355835527)) (node (lf 4094058533) (lf 9371765731446508404766) (lf 4094058533) (lf 4094058533)) (node (lf 6510223437) (lf 1080987064193646688) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 1153035863346249742) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 9371810772940340330536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901717) (lf 950367286131720252) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 1153029267752779812) (lf 16577880247) (lf 16577880247))) (node (node (lf 1843359) (lf 13087244408) (lf 1843359) (lf 1843359)) (node (lf 46734412161093) (lf 7600977392753112088630) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821465) (lf 8560036922513145774088) (lf 17248821465) (lf 17248821465)) (node (lf 3293453) (lf 8560136024794692288562) (lf 3293453) (lf 3293453))) (node (node (lf 15772000427) (lf 7527136356769936703512) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 7822347334334842257472) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 936842186350477324) (lf 66527500509225) (lf 66527500509225)) (lf 3457359))) (node (node (node (lf 92919001325701) (lf 1080971123154092056) (lf 92919001325701) (lf 92919001325701)) (node (lf 1499191) (lf 864777997927317534) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 140752454746120) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419363565) (lf 7010564470111323176980) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671562903) (lf 1144016570873266234) (lf 10671562903) (lf 10671562903)) (node (lf 12953559227) (lf 7084369473998944649260) (lf 12953559227) (lf 12953559227)) (node (lf 761883) (lf 950373883738456132) (lf 761883) (lf 761883)) (node (lf 16846315707) (lf 7010609516003201613862) (lf 16846315707) (lf 16846315707))) (node (node (lf 95119098552453) (lf 711652312061558808) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 7379562422871689527354) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 7674701293364533772296) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 8560172059089269456956) (lf 3440927) (lf 3440927))) (node (node (lf 59927477723149) (lf 8265060162915189489688) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947084) (lf 1080969472007602240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 140750105313292) (lf 7449960491) (lf 7449960491)) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 1958079) (lf 1080947481775046680) (lf 1958079) (lf 1958079)) (node (lf 100948774286038799349235726) (lf 8265069198701746569292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824868412175078228012) (lf 6125057700878335901710) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5167751181) (lf 107212987924510) (lf 5167751181) (lf 5167751181)) (node (lf 8120623145) (lf 954849990743326750) (lf 8120623145) (lf 8120623145)) (node (lf 8117540287063797563540) (lf 950367283447365652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 8707610890496253411364) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080595979) (lf 1008918477656555596) (lf 2080595979) (lf 2080595979)) (node (lf 17114341567) (lf 927836089292013612) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 846751500762972168) (lf 1810525) (lf 1810525)) (node (lf 140204578824383) (lf 6936777505910978658346) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1384489) (lf 7600833261072361553944) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 8855364999165921312826) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 855761998686830604) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 1153029269497610302) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 131954281644200) (lf 7379472335485979164702) (lf 131954281644200) (lf 131954281644200)) (node (lf 62127843434573) (lf 1008919574550937678) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541573222) (lf 8560136005003482988558) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5435940877) (lf 918841537910636588) (lf 5435940877) (lf 5435940877)) (node (lf 67624059232299) (lf 7600896320263237877800) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023641) (lf 950367284923760682) (lf 2023641) (lf 2023641)) (node (lf 16443654372) (lf 7010609514903689986084) (lf 16443654372) (lf 16443654372))) (node (node (lf 120958896783508) (lf 116561319788628) (lf 120958896783508) (lf 120958896783508)) (node (lf 17248559295) (lf 9371783759039157452854) (lf 17248559295) (lf 17248559295)) (node (lf 778271) (lf 9002677715489687502856) (lf 778271) (lf 778271)) (node (lf 3195139) (lf 1153029268155433002) (lf 3195139) (lf 3195139))) (node (node (lf 15637749925) (lf 819738703387082776) (lf 15637749925) (lf 15637749925)) (node (lf 128107668906121) (lf 8265042170506912530496) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 936838887815544844) (lf 16040911015) (lf 16040911015)) (node (lf 3408201) (lf 1153055658179723332) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 837759151089598488) (lf 1122313) (lf 1122313)) (node (lf 7852154917) (lf 7600896314765679738910) (lf 7852154917) (lf 7852154917)) (node (lf 7583965257) (lf 131949717815408) (lf 7583965257) (lf 7583965257)) (node (lf 17114718415) (lf 1153051256509267982) (lf 17114718415) (lf 17114718415))) (node (node (lf 5704458261) (lf 1144021519950659638) (lf 5704458261) (lf 5704458261)) (node (lf 9224227823600260169882) (lf 7600977385056530694184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 1062972120223285308) (lf 6510288921) (lf 6510288921)) (node (lf 1144050111280365750) (lf 9002947946860493013028) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1843393) (lf 139651063988348) (lf 1843393) (lf 1843393)) (node (lf 97926681079912863791333380) (lf 8265069186607118663734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 7674611221371986198536) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 7674701316454277955634) (lf 3408145) (lf 3408145))) (node (node (lf 15772115115) (lf 8855301930079440338968) (lf 15772115115) (lf 15772115115)) (node (lf 1679437) (lf 927847084676726848) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 140748897206284) (lf 132506789388489) (lf 132506789388489)) (lf 3473749))) (node (node (node (lf 756688309476966532) (lf 107212585271320) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015642841255) (lf 7822320294045380313118) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080987069898653896) (lf 116009617113100) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074449) (lf 7231970434992514236436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 1008911880586788928) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 837764096744439852) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 1098994320709419076) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675347548) (lf 8707709970787567370278) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1026913085091496068) (lf 6715371531134182948888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302198343) (lf 8265006138411358617658) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 1153029265873731592) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 1153029269363392572) (lf 3178789) (lf 3178789))) (node (node (lf 15906218155) (lf 9371864807339775852568) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323595) (lf 1144019866925105216) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 1071961172301299724) (lf 16846266603) (lf 16846266603)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p31431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a485e8835094e20dc3f8854e84870484376853f01e6090c18682c50f4220dc3ba8144a19f039c0718020a19b0e141e450cb9ffe1c0a864c8371069431e29f830302420512862c7e10ff220f438150c38e063ffc7f047dd90561f72860c48109a6125c85fd0051fc142f629e86e721521c3c41a90bb906e21123b5c7db106e1daa85cc145096a1c3a85bc3290e4542d6381854f1fff3ffc41a50b3814e032a858c6ab0e0542be3fc877aa15b017c065482d8fee1fe441650ab90861ea2854c6e70e0505d601a8174a14f13a429a849ea14b14cc1b2849e8b83170c2e084cea1471bd436d8722a0e705ac2e190728edf1fe43b750758b4a41d2850c5970bcd427e2cc85e6a13b165c317418584f616c40c24d498b3e18ca049c0930a3934f60bc8d4904c635ac0bc8d4904d234f284dc5750c59426634485970b7206ec2f3479382de1e4a84bc5f72125425602a84ce8f8712f425f87c2a127023c0e6418582c606840c25091a09e1dfa847c16f0d420922846c16f0d4e09223ddc7ed0f75422e3c4877ea113167c35f4d3d827234f2843c5af0bb5187e2fa861ea10b16d42c0508387120082840c08d01413f562fb8fd4a0ff126c361507d8cc618aa83dc5991aa941e627484cea0ef19d42f4507589361b1a839c05b0339403601f900ca0e317f43164131826604c4010506f8f2e1d0c819473f8e7e0012836c5a30c5941ae1a6859109220d8a7ebc1691fad1dc620484010a391d263a48770a0d3145c208417f82d216740bf50678b4641960b4817ea0c7015c267437b869e0dea830c5b30bd11cf62fa81670e7940e62d3817b82d205ea39ec08d07de1cf2409c16920711e4e06a869a8e7b1874406873d0f2607323a3c74710251e2641787888c6b02341f78635039d410e0b480410b5205fa81bc5b30bcd40d6406861c8f1b0f7c05047438e861e326c3c5f5039536163158d7b8bfe180428e4d6580320764125418182d2169c3508181001609226aac6a10d7d05e60b49035208634f4129903704da05e46b28d5f1b0e067c0da81bf0d42059c2d38d551b0206042d7800b0d36092469282b704ee06146c287958f16160e418879482f340d481e8d7b02d205ec2c181789b0b02340e885f10bee17d46c28d830cf618b282fc68d0c59417609482d8a0b705a40c05059a09e1d4a82bc34f008216a41bb5055869e01042d48378a0a705940c2505182d216740bd504f905e1e4a821d03502d200f48218d830b460602821cd25206a05a482190371abd410e0f7860f007a40d40b481810b3a16a42d38d811af6361c1f786e1081e2c6a20ac4c10515103e20a8505081d40d60b48207040a07ec6c18d6b1a4a357c82190351af616a4116817ea09b401c09f504b814220443abc7ed0ead412627490478a6a1282822c7550f7320943dc50359a4a00c41038d8307de16341a682051ad607ec6af9043011a17d40b381e302d208b40bf85670b4e361c37e861f101a203c39e87430f261ee40e78363056e0af42488d65206a34f2821c08d0bea059c0f181690016008c020803d1af634f41a6858d07de02843a987550e7a1d0c3c987b9039e0d8c15b82bd092235946c3869b8d42092a2c1c03d1a7a3494011800b069a05a42b385830b3a168c2d38d811b06361c1f7849106c61ed43dc873d0e861e243fe87550d36357c820c08d03de028234dc2150426083c6c28d371aaa17cc2d5804b02ca15840c5869b04ee09246b2503f82d205e281ec169008216a40be503b901e1e0e4128782812b182c04a81e0a06f40dc69e826504a609b46b58d651b0e0b2c81cc5a70d42092c0058180a06f00f40c085670b4e361c13382551ad63594165903581aa092a400c7431002158231ac61d0f2620bc40646318c62159431a503382ce012c0c35031814e2f72817c75d205b210c3b9502b954e029c62050238d421b0a604d023205630142208c08a05711642268c0092ff0ac414d82b312fd40a614f82b5135d409e7c483391f4d40960b781250252092a811c45f08a6111c6105015a02a0e6c7df4fd39fa63f3a810c4510ba23f0280fc0490b5e061a7e9cfd10cca3f4a80ecbc3054a27ba80dc5e5037e165c1065019824e405e04a851ca02b1b846ca47c38a82155c2aa87210a2e10ba2f7c8210f8517b62f785630bd9404e2a0848709ce133a74bc16502c6059c74b5011876e0eac267500f899e147435185810de61b7a1e5c6f90dee1602096c12b02a204b401043c5879612f41e2500d869e126c2d2837a8c0f05a42d481808c0b181c302851ca0170f6428e8605086d40262788118a00f04940938020a00b1fc4801c8370fb5400609680969fff20dc3f843f3879e0fca7fec3db086d12be25a84af0e1d3fee2a1838507a6118c2184ff98a8211a41c284349fef0e142a0846908613fd637a87249fe71504237852f0ab53fc61e9840a9fdf151436d86f50e5208a416d4fed8dea1a9c1254feb8a7e0484377814705af1c3c3bd87f910910b5616b851b05a93fa62d585f70c8104ae07e812b02a13f9e2cc85e49fcb01f41e34fe38cd2199c7c54fe18a72134c290854e9fbf3f7c152829316953f7e4f0828f13793f7607981449fb714e423084df0aa53f66291853908ae137c2a54fd7807a06027eac1670576072a6dec0d50491351e0b181749a47351c01780291a45351e6de80251a8d) (ReplayFast.packedGroup 6 0x1fae29086b50a9a401424b47458e8a1faa8bfc76b021945a60c6828aa29b453437146078082181a8a6c4b1073d441e0a190c3a05a1fbc2a950c1879e1072849c6b9092d40a601f8376a03f0634141501b87fe1472805c63d08393fae1c283c09b0f00dc01d849e9acb014c26748438a5a156a41bc0ff004120d680d85ec906314ec8b446358b1a18d2417c525218514e629c91068ee714e43b9412d8a8e04b2415c121106920a6090914c904b1484860473d83de1cf2410c543201520661888fea8fc311ac3f047f78a721fda0bac59502e920560b2909290170ac48144803803635923fcc1ab203d1c3e0b38d86828f14fc0a3418382ca060a2a9c5390aa5061e0b28186831705940c541cd82ce07320e4c1670391073e0b381ce8397059c0e541d182ce07421afc34d06bd0d861a6836086c70d341b1441f8a76107a24bc481092d124e24084928aa314e42a8453d8a7a1c3a0a5c53f0295050e29f8142829314fc0a447118a7a1c42386c53d0e191c5629e8714884b14ec21244238a76108a20ec53b0839108629d84208a031fe428047658ff21d923e2c7f90f89001641280048fd320c43f4473f90621cfa3dbc8310f6d1e0641887808f9720843e5476390421d8a3ffc82b10511d0641b87408f9320dc3e447e790861f9a3cfc8430f3d1e9e3d388188fdb1e9c40547bd8f4e1ef23adc7ed0eb51d3e3f6874e8ac320bc2b047fd905e20522b0c7fd0ac11fae40185608fd31ffc2b045018fd614023f3c7e70a011d063f48500800b1d04002517d8d9a2ace3778121156545ee2d7818982ca06222a5c5390a9545e62cc86bea2ef03cc0a2c53f028945d626f854d8a72153224ec4e90a661272389c53d0e25429e24390a6a0d700cc835509782ce425a8b9c5a720451a6e0b7869a9feb15147fa4ffd8a863ff27f6c16f1fd90dce1a7837286f30d3c1bc46a989161aa206cc48d01b105f60b4817c833b05ac0ce455b8a82156a251c4870945127e243849e87bb0d4c1ee4375869e0dd21bbc34f06ed10c62a1843087230d441c841e182da0782219c543086510be2a1842e886b150c21a44378a8610da394c5450e511c862a287208e4b1514392424b82de092a126c16f049909260b78248848f05bc1234dbd82de36f2391c5450e451c9e2a28726a28f0c8c8a3409582da02527f9c4ed1fe504ae2a3812aa2e300ec206516f82060cb40a8c54702a145b61c384cea2d711543098fc4a2d3050c27e841ea2cf004c076516587a610428b1c1970b8945862b785e6a2bf150c1c284cea2bb20f43e6c7f90f99456e3d9883ca227150488951598b3a17a285bc5450dea42da2a7c5390a9d20d60788834a2af14bc232840aa2ab209c37151538a7e03c40a2515188b619c28a7c7a906751f0641587c09083210c29e88410e1d43b62a290eca1cb439425484a705ad43f630790fca29b1374377831121c912562408494a297029c58351339ff62c1a3a2c0050fda1d1286ac53f21a93f7629f83131fb944162a291329ab306cc6a847e1870a44123d9c7f90fc11d9e3d987669a9f36346a781a51ab11f4642187d0893b121c24e50a5890e42928a4c5d709c201ac1bf84470749207e410881e906b1bb43668ab2850b0a1441a4fefa1921eaa55ac325025e3fbc8a34ab386220b5e29e82d692fb2acc0ad897d055a2ad28a3c547020604bc0a850a38db61514851514587a61472851c3252145450e28c8412a27b1b9c89e514185ce44fe376913d8d6e4122851d0a30dea1ca489dc6510e752ace55a82a71565449629c85250dce44923edc5290fb50a1641b882685070a0c26682848fb71b9c366848109ae1ad43ed51398fe220dc41a91378dda1adc8735115a22a1b8a16bc2d7028944d624086b5092d44ce19290a2a15742ac19d47db892e1f6c3f088370ff2209c422883d0dc61c34898c6650dfd42d636690bca09314e426e852521691f9624390488f4320dc3d046578cae44ba25bc8430fca12da897c6d50db21602823c487208d44b627f90d8a257150423a84ed0ab544a629086b921811ec63d987b0a24f211c3ebc8210fad449638790dd0a9d448e2e886131f15448606f810ca1af0f2c86b511f84da04322a5c4db08b6152a88ec48b0a39435e19082d905b6091486b511b8b7217a288cc45d222f01a469e511589620e92889c52f08e6156a878c06902191fde26d845d0a991dce3d487af10861fe43b987f721e2051286ad0d501e21fec0a2877d8f661df2888c2711d79443e3f9876d90561db2886c6131fa1442e2989100a173210c85c5109906e20d438251078f521ebc42187f90ee61fdc0a284f70a9d42ae8558840a20b193c21750e9a1d21dca870c6f30de216023bdc77b21c20cea881c5450dea0cac39444a1890e14cc2505101890e128224ec365093943fe2cb862ca1fb0f3420950fb890e127287cc7f90fed43de07890c6810f0e242674085810a001c04350f58dea0bf283bc5b30b2e41da879c6370ce143c6254854ea1df195c32d8580a1db194439050eb8dda0b9c38150c385e2430a872c53d21c943a642187eea17314f485c50e785d61c0a872c54f0fde210c85cc773108242e2868c53d21a1438e3fb90e18ff21eba86fc2f1215142ee85d87daa1bb1fbc86dc8431081436629e86d306261c3a86bc1df0b01435626f854ea1a70c2c29f90d18a4a)) (q (ReplayFast.packedGroup 6 0x99424b4b23a446489c8f382ad16612be6038920f244a2be418e86db164649044d24b238db601c418e8b2324822c9a591c6db063a2cbc9208b22965f1b6c18e91e7165e4906396923f8ca21c9a57cc15515f226844d189a512c6265c3968fe10fde40b48fb923f1331485e90c82a1242d2be657c9241047a25f2920c2b5053a2bea91fc319247b19447fa4af995f20a84596523b80d6032a91cc493246f0d5420652358a421532919c64f085d4896038815f244948c635d90e6a45f13340a8522d82421fbc8169176a4571adc90e522982420c4437790e48bc317742f08580a44b48944d09227855a2c92912d22513522cac23091b316614896038920f0a5248944d18fe10d761fbc3f887f321b643243ff90e71332489c1a49105135648744d35227932e0a544d350e78dda439a912d1e724470ab4594522187a60884217521f8dea0b6290ec6e70d9a1bfc37186650e1947f605391fd0841486e0a1811b027d48660aa8a44a42f055451c521583be0b6a062c0a70189484e0538142a42314dc28e51f1824247c2907d20f1342137c590520f89b2134c4d151e7a3ce3f8232cc7bd0f0d195632c86550b0147e62d08376a3bb1c84391863705fe2c1c2114b118dce47ec587c8330dfd1f2e05391aa87e7149c1f987cb09252c2e37687e6960f1f643be814693370d54209407180e205744cd4b05a3ba050a581c6b71f352bde1eb8412917b43e42a748b98d3e1afa2b0c767107d01de37a872880e32c445878b0b0a4a483c58184db0a9e1fcc3e091f91336117457b899b0ac203a427585352202127c2d2835516162c0c26d8b05090e22e445e811900be01dc03883a1200e0ddc1be837f160e150c23383d3099e10bc28e869d0c9e18142dd83cb0df5483e8fc8b0f133601f42b084eb01d2046457bc0fb052a2bda906c18d0389482e1c2842e960b266c2b080e91609478629984a1093e1aac1aa914c961b13ec1fb4b0596162c345888525133615842758535093e44041aa86ab161e13748f08b05214a2c0c22d854b0ba21fcc8f4c7ff0f8245328f0c52508aa15343f887c9219246ee30991e907e146c641e90f90aa1464e1e787e6a26714642085035814e051a7f8c37f21812c2629084d3089e0d5c8c74afda326125a51ec3790b42104245dc151016b02bc05a8020916f0dfc8ea45cb88ce3fc22b0c99b02a62c2c58484d322662c0c7f091e108ba2c4458786b5232e0d648d88b050fd61fc486486630a4222ec45b8a3d15fa172c13290490e121ba4375856120692c4e192872895fb1fcc3ff87f121921fbc81686e30d9212d436686d116262bdc89b826515fa412488283250dea13fc39481430d0646ea88ac06b0bae4452904d0e90a991aa612286a8a40f12f42658118a1e7028c8798436a40b197c21b51a78f821ffc8d3520387a610da8f0cb091616134c8998b03161a116c290854d0fe62c443ff87f121922c3c39d85d10d6a1b8c36686d116262bdc88291e0a29716a41bd5133961644cc4cd914b00fa47e658782ab12f94776259841ea30710f4860514b96122c444cd84f10a42134c0a98a3d23ba2c1422b854d0fde1fcc3e887ff161e1ad48cb835522960f0c1e3846b0b8e2c1c37180a7079e12c420f514b870a452c8c151dd933613c4269847123ba112c583838507860d548cb8b0ea3bb266c23884f10a42134c2a687f120064774587919706aa480c1e151f7861a04848bb513396162c245868461161e47dc26985210a9a1fec3b387f30ffe1fbc3e8902d1336054c588873b0d6a465c1aa9133160a18c430986c11fa144ce51e9133215a28f4899899b09e247e42318b0724060f1c2e386e3096a12c44185203899640228fcc53723f2395a900c63d23ff108c21084b323fb13f40a151fba1b61f44373863d0e1a12c421151f9878646bc1c48385017547de26980db212547d62fe862ea3bb036c8ee51f3899210da8edc37d23b520660538818a3e30c448a951ef8d4e36f28add15b0dfd47168e28846a3db0f4c8f5c653085d46e61bf80a723721f041d2517f81be45fc8f251e989f61bfa8f3c7f12006479629480df23b9478e28b8412a3c344dc57e51df807602028eec6bb092d476e02f83c6a3b3013404051cd8dce1b348e651d781e247560538830a3a70ccc8e8c6f50e45473e3eb8778810f015404351b389be46ca8e6c63d0e19472e27d870ca39313fc29e512d83ba0b6a7eed02d21b644b47ee51338146029c899484389ce210a8e3c3d90c8e10ba8e2c7d70841470e37391c18d9a1c328ddc0a3237546fe169851ca37b04bc0a8499b961e0ab44cd51bb814e2c1c1e9865f086546e63bb87d51061448626c9120a33b0c4c8ce90d8a36f1bbc8dac6cd0a7946ce06f9092a3630d5c8cb518386fa0e148c151af87ae10328d6c6cd224946ae1bf841ea307460c58351a980760dd28d3c6b5234b174488a51a38d6a1b047e451a18b3e18b28cfc3d50a3920de0828836a33b21248578148a337194c21951998dce1bfa8cbc5210d6a3f84802d005092546563f7902d0285464e80187f10a9d1f2e3e587dea12714848495191814610828c7c49520061fc42a64fe78b323f9c8c6c56f0d7d03f607e8020a3171b348c4c6e70a79461e309866ea30b16941bb46c787a610ba360c6c70ace1b028c1c3cf083d460627e841ea12715343f890032125) (ReplayFast.packedGroup 6 0x1e8c3d090af108a4d729bdc77b028d4a9e21a8433071a4a9a9bcc54b08b61fd49bbc81f0ce541e624390788723014c1d68390a6d30d3c2bd85690a6a4da29bac3cf25e94dce17392809dd73bac1338f9504d63b1a464c8c3119224a430b89529dd73bac1318f94a6e31ae435b893ea18b1aec862525fa4be20f2461d3710c26186446153719246185445f4fcb8bca4b6c7e5536fa1921bfa6abc5351aad4db686490a8a2af0d3c1a991568a5b139c29690fa9d431ad47e74d8d86ae18647024d4f9b1a353c0d581b11d414dae1a7857b0ad213ac9b4c6bf21f54d9e37d851ca6cb1354270893aa6c71ad48ad51398a4a44e4974509389ba424a9b0d2c904a239b278ac1bd02f93b9643d85d110d936366c68f1503463b9296dd2db12894d7e1a7835109e20f1a96fd2e125bd4d76090935b86224d6629e9357896a05129aac1711d5e07cc6ed53518db64d4281ac3112069355e2758d56a6a714d424f535181f6133a874d0e902894d3e081828aa69b07fc317534b820e133a9a4c8fb06ae23f248dc92b12360d5c4a1515b8a52456c24b518788b2461a7f5c46b1fd54d1e296849e8e130634190828a8937126c1bc47018e0213d438453458c2a19ba3f5c4dd0fd54d0e27a84ff21a94d060ad8af88c9319343248580a67f0634144533d95a62b3435a8ad4a67705bc0b682dc8c1b18342c047f982ca1fe299cc05100fd332666481e719254cde2fb81caa66b422c0c151538242454a999c59d038200e40be532f860a297267ad32f19e94cc62a285410d1a1cda997c33919d5143e287850d24a94cb62b8819900414cae98b8a7aa6530c4459a53278f2e16c4025874303151cf62c6873c833b01440ce53258bea073230dc7470c354c8e2f9861c9fd310647f445fb806e020a2fcc5f90bf6140438353218a4a48a298fc30b06120c14525531d8a8a150439b531b86222b5a187c313061e296298cc04926154c5e1868b86a62b09ec829531380920622988c5f703994c3e025930aa61b012c0c14ac586162b12985c5b1030d4c2633192eea60f188c2c053058b5e061a91ac4d324694c0e258853ca603061c97fc5d90fda1e4297ec04d0175424684881cca5f709941348ecaa5f300a46a3503b8b1e4bdc81d861ca53716ac2c5929b25ef00bc6a350c3814e112c8618146a5eb0dfc221841ea5e702e48a352f189ba136c60a52ef8bfa18aa325c64b071610ba976c53307a6119c312836f081502c60589000a5d70df431b8436818b110406252e989b64ac2973c4db0aa54b9629b813ea3d313842e891e89d4b00ec2cd83bb06ed3a7614a82ad1371355e074849e9a97355c74e81a71a95355e0d081ad1aad374640f87f49b6f36dc7528f1f03e23742752c1e503ce37826dbcea51d6a07ac6db52e3a5c63acc6ef81f11e654b8e97181eb03ca3722971d2cf1d994b869708ec303ce37b2970c1eb03ca36fa96fcf291bae07c475552cd81aa0932757ceaf259a374c0f48db8a59b07bc9664eaf9be23b1c0f38f2c9bb7376c0f581f11d5d376e6ed81e51b854b760f78f828ceb19d485052db9292174448952d9822601fa96bc015002e44ba7b6c2bd1e753cde79b82c105723caa79bcf6d057a3cda96ac7670ff543a626990e8a5a7085439252d188ca156a967cdf703ce3cca966c1f51d4d4b2e0de903ea5934b2475d826d1cc94b2613582691cf14b1e2d1817a801b0034007912ea58b1adc4e852c388ae11844fc52c188424afe279854ca57b148c2a652bb8a4611542a652b9807a010424f52b78a6a43ea95ac2ff0c6e3fd292cc0f30da213741899259244b48942a752b3825204fa930d2610fe14ac6292854ca55f197c7fa52ad89f61072955c6bf0b4a127a954c5070a120b6a953c3db00414a9621a8433099614640a850a589d242928f7c2db23de0b52951d12f0e4d4a8637687028caf1c8c32b8724a53f1bfc04f8b0ca53b137c2a7529b8bb21e1e3f68786a533130426583c6a52f162c6a3908b030d4a562ba86c2a52708a40a8424385d6090a948ca23251f1aec4124afd8a422bf232cc65906bd4a363a78808a51710b423d5289887a0f3c210528783a60b52942c5170e4903f608080fca01711441e7837f20154a0e3188fd09cef095c73b52818c261bb4382527f8aea18ba93ec12507ba147293dc31f0e4d49e635b86ed05d64122280c501107943168628496a4ef1e0c3aa527589b214a435d91e50fba20e487352738c321c128b3c00722cd49c601e926f8b4e416a936c03f06f549ae27a854ea4d3149c24b52678b6e16d426752658a42125a931d26524c6137427284e113d5499626984d909aa27aa931ca0f09be3122930c7c907ed495e231840ca223495c93091111eb9498612d825f1d99495e77792571f352106420854c892b0d5c24a525fa1f2153292ec6a11b79496e04781c8a4b313dc27a82d6a4af095c7b3525583a60b6a929c0a71c85076e0ed8580a4a31ae435b8a10a49f11842a8524d8252487a853c36b01d6429a8f3d1e70781492e1ab8e06908321043f750e9a1d248d2924c3670c4a102a923d0c90ee949160048080a48716443a25241817210da836c60320d92be6038815f15f1489e36d923ea44b3f743f7520f88ce10ca8f3c03b06f52c8e1a9851c95f3483c57c8b231342268c4d489a71356148435a86e7165f3f8482487f12006))) (q (q (ReplayFast.packedGroup 6 0x11a408288370ab6401c1ed851d0e3210baa16c72b225550ae1aa86ab0a5950a606f90c4a84f1b6c1978726a6c7037c9b154258dce1bb45c351998a5646625b6c30b060e2db2a11c507282d508635a8702a2131eac27f9108a83f146409f513b8e4644ec394541d824e1472a0dc3cf0fa21f9c25590c0975b506c5bf830b1759506e181831117e550662b5857d0d7d505e28d813ea82b0beca09c14102c146362b1918ca82315a42bd86bea7d3158c9f4540f8ae215ec36f9398a6cf15ec2bb835326cd50362b485710bc915ce2b585730bcd502e21b8683086150260ff8630a80f0a2c14186d704950bee0ad82faa29701ac4c540418082452aa02c5650ada179aa01c03d20c950062cf932ca7ff185c33953fd877a17b29fdc03d27ad4fe62b285670df54fde06a824a85f7057c17d53f3855a4fca9fac3b51b0e0dda9f9c2ab132549fe2b3927e87f7180c0f043f587ea13cc1fd42fb85f60ab450c53f18ba23f0a9f7c4bf09820a229bbd37710754f869f585a10a3a1be431542fb8d6e0bea9edc5a91fad0bee0af82fa93d7135c89a42fba7c20bec9ed86130d8227ac1a48fd093d74f6c33183df13d54fb609486f505b50bee0af82faa7d71684300862aa043197c03b42fba7b6184c33183df06924f8417d8fd113d708e431842fb85f60f7c9ed86630c260d249f0819f091e40347488fbb027227ac7cb839327d63bb411c927093d70f7c3318e9108fe27ac7f3902093d70ab44f553eb806a16541b087bb0f0a0bd40ba53e98ada18aa9f3c03d01d94f6e19b93daa7bb15942ba86bea507029c20f4e91a7be42224c7c2ab131d1a7e34f86fb0aca22e23f2c04d00fd0bee0af87e5066e4f5430993dd07be3a4417d9282a7cb081c31852838d6e3a5474ec2651f353a463f2833727aa4f741ef834706823a7430986b71d2209947ca4e9d8e6218c49cd87311d3a4a0c9f0c2ad05562632941d3df0db60634141828b01fe092a909c65f08f50bee17d86b725051f96360815f0fc944460789212a04b1b6c3934b0f8dda2c2c58747e586920d0c19b93d50c264f741ef87e51d2609947cb47e58a6a121c9ef93e10c561afc30085ff208e1f9425184bb20ae14748129110a7c71a849e053e18b3e168425153df8ace15d431553dd866e198c9edc15f27a92c2e29f8b0a981b135c2708c0ca7b310f495e53d78b46416a9eac23707c14f4e30c82f50e014f462d39064a79f167c35e53cd863e3dca9e5c38d086d4f2629a851ca78f1b3455953c58a6a4aae9559046a7774e1421a93b1816e00829c3c26f1dc14ace17b92b2905313742918828a7033ffc87352278956107a8eec6b72776439a8ccc6ed2331105625f84148c8b1474322864f07b946de18891b6a3330bb493951638d6a4a7a5edc31d0e5a489a5e0c6b50c324662597c619013e0fda481c46b270d0f861f08153278920a635c900487c34ec45fb93c527622fb426e852314ea0f7c39d93c7052a2d2407d83e1178240145f2853509d603a49c98d8702310f869e3852309e20f845fc8b2f17ca355c9c085a50dce1b3426e89051206153c82488290fde1fcc1708b8121b61ffc094870d0dc6435c31b85c70dba0e1c8b14b2fa78e1b9c26e8523165d0f8627880fb120a240c2a286db220a2e0409083e1090e355c9c0907922be16941be838717b6438421e80a723b90f868828b8107c22f929e3c6b5278e13ac5f253c78d561ad49c08be4a78b4ec415689dea763056c9d853c38b4249b2802c44f06ae40142a653c18b4e1afa9d8d3b1142b0ab450a53bf8cbe4ef63948517276f10cc21b838508fd4ec69db93b0a77720cc18890db23154ee62a286db0dea405c03b93b38a3a18149d950178a8a1bd480b82daa76f14ac26e854f0fe20f7c15686b725864a7c11789a4a76b186438053b38cbe0f721f0c52b09ba153c24091970d6a1fc486487ef0a7e14ac09086ed0fce0f8437f529fa1921f242958619253d4ec6156815b143d4ebe35593ad89d64e0290dc0f101b6486a98fc4bf09821c22559c0f115652cfe1838303167d295e98f8a5714d14eae86493a985e21adc3814fef9fde0cea866c4ed08d243329d3c3cf014e050c8e7841e961b13d458653a584960a329d1c0e501d600829d0c6b7273f184c380539d8d9a14ac37386b70c260a1637182850dfd4e6e19486f51e713d8635b86b917d13ce609482f924a93c867908f391ec20af47b74f21a7363cb415c8f20a7370b0415d8f58a7330d4424484cea4fb0064246927ca72f185c33753958436085c39453939aae13ac8c29380a7230844107828aa71f03e402e538d824e0f6c04b4a578606295a9c5c59b06f54e2619490b7227601da9c3c65324152c2e0908b0aa6c7135c9b15169865e1b6c07d9168a70b02cc7fe5383913a227c010538181d2411a9bec30505ce4df294ac56525294dfe36d86d504914df636685270d6a42f224ac5270929295e180830514ad4d361aa852ca07707d481d52818a564a028bfc4d922fd4676079919c905f1aec417532d8c064d32187c16b26590c26184830ea5b300dc96c52fb84da4bea8cbc4d3232d126e2d2849a8ceb16cc33a52d18a5e4b42058c3db01614b2e01c92caa35f14dc8d751e589b247923f0c5450fc105d60b18174a31f134c290918ea68f139c9a351b58dde0c148da535d8c7a4ab438847a3858a) (ReplayFast.packedGroup 6 0x4b063bc902d0fae1fbc960527b8c9e49ea919c3d308ce48caa54c4710791529e29b8493092e0d5406d941fa83e1032a52d09317c9528e28b94389b03360476c81a31e154de62e89378a943424c5a2512d826244b4010549f96fa0c345a2549d8b420deaa4dc3e1179d5266094933aa62f457c98b8b4ea92f0ab41558982a92b40fc82180eb0945524e3c48186a9230a6c15989b896271b6c589449b807e126aa47c7730675523622d8552a9171e9c3c8548981f60cd2562c303158945462e89150893f127c8c29100a3070dfc97387ef0fa2460a45ec8bd0f5d521e01e903ea90b03cc1838148967f0c2c59f54839ba219c25c8c30306162e42a40c0c513cd51fe0b7816d05a951f601e93d0a8f703145e9514d8dc61b348a654798a920312a3bc3291fe951d62d0859f21f551ce3ec877d028551c62d0862ca8df0a840628b40a8db0dfc5bd4ad18ba2175c568546b8ada18b2a34d0f90f6615342498439246d519e89b8b34a8cb14a486251718a6e14648b89006a8c715e4316544985ea5122a14c2ed0e0942562949428935b0a544d6405780ae425286ac52521a95186348873aa8bf2c2c1e68410a8bb2de48be8bd4a19b1ad486651bb8a5646eaa2dd3770e0151663ca81d0974f03c407989be971f2e3c5d38b9a947b28f42065457a05e032aa18d431028d515629486b521d5514e2b48020a2771b6c197913aa8a31bd48ee5441a8821fc2a27c7b1067551360909034a8970bcc19d54498c2a1c023bdc3f128561bfa0a2c77b02891f0e3e1864f08da1414283842f09921c827f8c43b1fe106360c686db065e0a2aa23c4dd248d51161b28d56a47320cc41e8b0b0f660f3491c543585c62eaaa19c4c30a3950b629490eaa82b029c9bd539d8d8249ce28b850711720dbc939534d85fa4ca63138410a4e7167c20552478a4a153a8e6d105239a1cea8eec651287110ae21584ce961b186404f8b0d1621476e2a490a2a19b1144866516da1461cd2810c6db064a40828afc313265145361558ad697c70d5c5f150cd8a4e0d5c2e8875e85f70a545a640c585f60574062507985e24e825f1c4d70a4e124a40cc3cf28650fe61fc851c85f70a9c17d47db8dba45b217dc2fb248e031407d914d09e20bec40c8b7f21460bec83c8be3229a03145f8852b0a7e2fcc86686e709ae312c06d90c50fb60bd48ed8beca0f30bec8a680c501d2312c866481997e21adc29591dd21ce2fcc41985450db61f4440c8be30d82120458583cd079e2f648af87e10e76344a40cc48720f2457c1be881917b1453617d82ab159e4534923c295168d489e17c813ea29b0bec5f886b7177e114c270852b018a0f7c8a68be306ae124c3af87dd0ba220e45f693d323b708ec03851cd8e6a1a0c8e2c6db064a01da8a6c53509d603a49c98d872299458e2d083728ebf13843af514d81f60462866c2ab159d429e1ab8f7c9fd70c8479c4c4b81f601f48044b118a560bcc9394b0f8a5643aa413c6b70d72312a1f2c3e50ce520661e780a726991f4e3668818818b0bec06294148f9f116404f87cf28651efe27684690ab51d9636d832f28691d7e24987df200617bc413914c8c174e6c4cb43f98dea405c16d860b07b90fd61e5851c87e70c2c8c54285814e0f3c295853f02420c0c376814709561dd42568740818b0a9c06240c785e21c02062c2ad13c614ac06289df08b2184c1fc8feb13b6120435a80c700e20a144ec83cf014e2c3c4e0939b16222792142c531055a278c06289df07f23fac4ed80c700e213b4234855b0e66458c35a84810c2614ac587865f0ec9031e35a84d709da116404f83f5050a1f4c3af881d0b8e4d1431b87650f7e276405383f3083e031c1aa91da9fd70fe415689e3018a277c22c852b1fd601c485389d9079e029c86689c1273627948e6863d2389433689b88330fa2489c58550a7855a278c06289df07f23fac03890a7090e13b4295886710d611a44218733285e26bc8669163a7362702866d137248e47da7f5c459055a027c1fa82850ebe20742e393450c6e1efc4ec80a701911efe7fc90cd014642b23b2c3cd079e2764234920a87f30ab44f180c513be27542e8828500e213841fc89c1273a4e6c4f243f9855a278c06289df13aa174430984590a564ddc89b42858c2611641fa881d0ce5031615689e30a621efc276942d08ea27941fc89db22ba1ad426b86e70d9a14ac04f861917820a1441e85c70eca1ecc2498355078a3fac02f80c513b10fe615689e30f7e0fe48aec23100e10fe61568531285a2794373886710d6027c30c83f913b2029c22083f50ebe03221fcc4ed0a56240c8b183cd208e4d1c35583550dfe45741fc534d8882107a3dfc2ad13c608c43df516381ca03ac2368653254e02dc05993a28f7f0ab43df89d4a22b114c1e787ca8f7f114c03883f50f7e209c27086b7222a08d44c143f58f92027c30c929f22c60fd4355934d13b5510e395923d865248f2885c4e72215420e1a89082a883432438053b585e64ed2a1fc60f0e011f3e06487670f9d50f60948531027d50ee04f8e18a3cf11a41c284ed23ce43325d3c357174d50e636d832f0e5150de36d832f247d4eee1c293baa86b1cac91f543388b2027c30b83f6a86340bc06447c38e56193c23687c30ab512ae29f83cf014e11049d3814309561d043ba542f8db614c42a0915f070a)) (q (ReplayFast.packedGroup 6 0x2d242308abf09ba2d2423085530fe2432429b8b4d0a4a1adca3394490252489c0384abf81b603a4a5044938a42124a4e3c3d3286610da4dfc51d098a1c8c10f8720936f1bb430a9428933702744cd82a705f5266e15384dd248e1fc48648525013a266c4d6c29528cd266e094829509ba491c3f890030a4a05042a4809d02c214dc35b899b05c2099409f89eb01d22d124cdc4dd248e1fc486487ef20921c04375860f1686263e1e98467082121862a4938890bb0bcc824409d846e02722f1c5e307812166051885787a6483a1fac4870a860f4c233864b07e900ce26e92470fe61ffc3f890030fde1ad401948178a864512375c44b014e1ba63e8902d09fe13ec5824033853e00cc37146b387a6240a2e6c54307a6119c32585cb0c4a188488e409d82b602741568233131d08e61e984632955027604e815b055a173429284dd08c2154c3f987ff0fe243243f790db24561adc1558995047251244d545cd82b61732305c0a72401173611993f28b9302cc9d845ad8a6e450a256c53701b6266c8c740ef8992017204ec15b09ba027437a84ad248e1fbc81687d1055a03bc14a89bb162618dc32f8a050896029c59c85c88067149426e8481226a465c25b80330b1216b41ca85d906be0f463db880681df0ab426e84ad248e1fc404e815b08c21adc1e880ef052a26cc94f860a81df03bc243831902520bdc29a93b881df056c26e92470fe24324801852501de0a544d989b72742099489a40ef89ba1bd4923815b08c21fd440f80ee87a3137404e86f5063212b492387f30ffe056c3f787d10fe20ab435b8461219240b4292812905ee0adc2a2870b066e14dc37484870b9a14741e683d3052a216442b89b5014e108420f83d10d651ba60ad84dd248e11843fa881f05ee04a43748295136e424c06d92e48dd31bd40ad80ef866e2c4c31b934501dd1ace0a184b109fe2e7a356c34925a5173692682450dea2c4c36d853702520b6c99d8545090e405c28e8353044e0a2c260810527464f122e4c44b23f912b604e815b055a287c26e84610aa61fbc3e8902d02b612b414a89be895b056c37a8b130c6e197c50483f7814e47fa1f2c637272d03be9cd8af8813b056c26e85490a7e26b404e83f702420ab496185530fde1fc43fd87f5205a1d9c40f91f70b920c7c2e689fd137e148c32f94390db61b949de80a3028603bc256818d0e82264c2e983e50191173626e92c31885172619b93d513f10fde04e8417135a1c2c0ad854907ee0ab44e884dd08c2154c3fa881f0fe243244e2852310c2217430992c50dfe1bac3748673230e17242e68801102e190a1fbc33707ed02764d6815b066e13742a4809d02421ab49ea8c2113f2112c05380f1220d1ab6090815b09ba44c41568a09295a27f204ec3370a9202741fbd3d5172d027604e82ad13a1027626e84610aa61fc486487c90fde1f44816870b066e149455f885d10c227144e38613295a0f3c1e891d523fa13fc08f811d07ee0e0c1c086390dfe027435686b30e892afe26e84610aa61fcc15a85250ffe1fc486487ef0fa240b486180a704662afa861c0f1028613fc35b86ff0c262e4c8eb91fd09622e7a5b0c06923492ce625984229387486c08649ad9672056c5b089c30cbe0ab4a5b89ac9393185433949c38e160cdc15684dd08c2154c3f987ff0fe243243f787d1205a274442e8861138e149405383d1028622dc8ea91fd09fe270c2588b9f0d561ad424e89c887a3029c29284dd08c2154c3f987ff0fe243243f787d1096612d4079841f084613f427d83d10c76430c5cf83150d5a1acc40087a496c32ce41568b60a26313742308c438aa6305e3f890c929612e2e8b8813e96c3137423085530fde40b48fb87f12192056c5b094b1137d2d86a5d854916c20e4c23e84dd08c2154c3f890c902b62e2c2e884dd08c2154c3f987c10fde1f4429b80a706fe4bd41cf83cd246d2d8626e84610aa61fbc81691f702421fcc3ff87f121921f440ad8b61136a26fc4d880a70a4a1bb40a184b3096a108c5cf86ab0d6a12744db4b9fa2621b8a5b0c12109ba11842a987f121921fbc816815b16c2050c0538b8a96c3137423085530fe243240ad8b61171752c45044b61863e1b6c25984dd08c2154c3f787d1014e52e4211401980323fb259cc15b167210e4225845d16c22e7c5c58b718cbe52d25b0c4dd02422d841e9865f296a10cc4f68c17014603c48ca924696c313746218a052966491a59cc15b09ba154c3f9876d16c22dc44e680f102b6273426e831f0cbe52d45c582a100d22ce408686db2872036c393851b068e4b925b8c4dd0aa61fbc81691f716c21fc486494bb29622dc2a0bc4370992505c39454bb8cbe52de18f86db296d52d61e9846324152d8626e85530fde1f44816815b16c21b6c18e94b5139a2e7c07891fd297318dca5bc3490e4d52d626e85530fe24324a5994b1143d52ce09087f121921fbc81680f10286029c62194b18a4a44da5b0c7ef205a2d844e682a116712d8609091f7137644445b052bf8ef240b43eb87ef257e107aa57c5430c964472a56c44b0a4615343f7902d0fa252b2976c65f20490fd697683f4a38f119c1e9864b0a860e148e3911d0c4a0d9c2e5511d8b020f2c88e52b5814e40b43e88149256a47f2a56c3cf014e2c128cdc0a3233552ae29b8365081949ee91984c924f5) (q (ReplayFast.packedGroup 6 0x484143829f17a60beca5686db065e44ec5ef85170de2197c627872717d21cec41487e117890a7e26e8c1723290a1e8db94b117fd00ce26e91950fea207c2a480330e76526c1438395173e0a7c8b59169231d0a1e2a480330e760f945c291e1095a0c8414386c11ec23f241558bbb08fd0f962a4803329361cec26e91950fe61ffc3f890c90fde436c292829507ca12dc22a8b35170e43f490e44b7a4562f521f2c52509ba46543f987ff0fe243243f790db24562d3a019c54907ca00cc5c293890db60bea019c3e50cc600cc8b491dd0dea463a019c52509ba46543f890c90a9226b49c4939b0d921b540388c4f00663d849e943e589ba46543f890c907ca12dc5c291e106420a1c5f4882905562f145ddcc4b15a90a1e07d8c4f0dae091414344b789ba46543f890c907ca152439a8295096e2eec22b8b34977703ec26e91950fe243243f790db170e2eec3669125275a313c17f86d70d420a1a59ac321166a1b047b08e95253e01c417c8e9c966b4eb462786ab0dee4a7c27ccf3900e112de86483e50d6e115c8b8915c87cb2f4c5ea85250d6e4054854439597a612b45c286f527360ca403883e50e490a7e26e91950fea207c3f987ff0fe243243e487ef205a1524a4d873b0a7e14945cf84550c2645ac87e8b350dfe46ec07986d1053e13fc27c8355157a45dc25b8d57072a527a8b5c5490dea4e6c19486310e4a484c8b54b9f96f2118437a939b06522e7c03840338a7e2d045e580f300652eee5c28bbb170e2de42928bc122b947865ff925916994656923854f0a462f4a8b8cb41253e2d328a6c3d7012d450e29b86290822104c1b3847ca18714949d44c4f89d64f12591c48916452f967f0855308c2313a02dc2a700b527ae06d8b6680b7137402d85531fc2491c04e914313372fa422e861b9aae0d945e244ad88c22fda1c8c44b17ad0b36209840f07a611f2100ceb31dda07bc6e4405b859a12b48a187f12192400c4cd8537013a13742a4820100b61b047b085cb0a42124c93283550722529c74e80db027e1cec34585ac872313743f8900309260d5493283930a920bf41c8873b08ba3f24134847d1dde0f4c10584128723189c1c845cb97d214945f243918fe2400c3f787d109ba124c1aa85cb08260f341c8946d13d50e4629084810fde14fc09090c30fce1bac5ef405b8db6151407d8537090e4eb42758d5701d24dac1b78371231a4f1426788b90afa1a841c8900700b60a221c8c5450a3a0f4c1c8920684030b34256839322861fc486490030fde436c4cd8537013a13742a48735229a1b047b08bbb092649941aa835906b609a41328eef1f360bf40f182e11c3a0f7c2a4820104163d3c7e88413081e02342fa83d3014211f48b887590cc6186a8a6d3ad09d603a49e282ab0dae1a848838abd236e2b5a883c0fb267d2b461748b84859b266c04e8549214604a425691430fe61ffc3f890c920061fbc86d809d09ba465422e91070d823d8456882cd01b64994a528be917d6149490e4ad195a24532883c53709ba4eb407491070d5604fc2e882e117ee46945fc5195813a04a425691430fe2432480187ef133614dc8ca86c11ec2475409f82e105560b3456a91a515ad475604e8f610d82152439a84dd01b604e49328f9b17d2405617a915c859b152439a8e1d1a2634540948537027e2d9c74a807104a609a47b38eef05960b347a781ef1fa206f40df8771202a3f3a8d2c5252151465609480fb0a6e4eb427580e926d61aac9e2813f0afa1b5c17083f522e20aac3848ad49fcb099474a4bbb97d646dc5be49eb96f6029c225841e895b450c3f890c920061fbc4cd809d09ba2eec7b084ad178a2fa4290849701b6312c1558ad4895b02744cd87ef0fe243248a18bbb1ec2400c29b85490a4a3f9439d84ad220a2f944f590c301b62ddc625918f85562af2256c09d13361fbc3f890c922862eec7b08525200614dc25694250dfe412430782e117ca27ac8cb80db06aa16b409f4be5a1ce2df2256c09d13361fbc3f890c922862eec3608f610a923f9439d8d131a2a1494801853702522f941e9851d0dca1bfc824860f05c2104409f843908c612b25f2ce1d0a4a1f44816809d09ba45c4170813f01b6044c89a8d9517d62f945eb80c30c153f96292809d13361fbc3f890c922862eec7b0918f23b63f928c7c525013a266c3f787f12192450c5dd8f61231e3f968738b771fca2df28c7c09d0a4a266c3f787f12192450c5dd8f610a6e04a48c786e50a2e1bfc824860f05c2104409f843908e212b62568bbca31f02744cd87ef0fe243248a18bbb0d823d842a487351a26345429290030a6e137428e83d31c3a45c48a280db022644d46ca8bbd018611c47e451718a4a42a482486eb17c12eee2a493ad1aae03a435585a506ca22e45e2852521ce2ddc0949145215241245e386eb220a2c4c5dd864f0e75451617092e4a28702742a49412a2630ab44e051078f821ffc27591e0a1fb1aac35a93ad16f9430e37685250fe243243f784810d6a465c58586ff06aa43f27f2c4711fc9424e1e984329fcb1484864900309ba1ad48cb94a706aa0b84a1f840e93370a544cd4b9f8e4a18dc9a2439586fa137435a91970dc60d541ca85c716ee13c47f249bf87a626fa5b3c129244d2c167ff870493370a9c4cd4abf8d6e1ae45b3499b8282152404e81611336) (ReplayFast.packedGroup 6 0x26b64e789ad04662b0a59cc0a7024240d40a18afd81e22892577cb8d00d2273a4dfcba1188e4c8462248d9814e112c2e587ef205a1f4494184b3028604844e782931675200e7d28fa30cca3e82356c0f31689193ea228c0a8c4b029c225918f0aa613dc27984a5028e473c94144af895212ba2efcbe7288a2f0a25bc4f70aa112be053947308410fd632f807687230e4401986ad02b60fd437a8545025214dc2a4873b220a12bc62f8bfb16e6118489880f3060e1fbc8168b1d02923114051865f138d12be2a4873b220a1bd40948537095e177c312864f01e60c1c25b8c41187243a427f91448c9f441437a8545025214dc4df8b628bbf152439d86f517ba12de40b84c5216d12be29285490e761bd4053844b231e154417f87ef0e4a1f4495a863716710fd61c886ad02b600cc1fa853702521bd425b8c4517f6112c257830715dd0fd629283f507221bd4356815b00664774292853702521bd425b85df0c4a2d8c40183070ff61ec4a25939b163d12de32784b68c4b1bd40948537090e205c1478b628bbf14dc09485450dea2c8c2a4918f014e112c183855111b21fbc3fd93890fa21d9c25f84c50992147406583cd07aa017c97a912f16a6177ca5443f587221bd4356815b00660fd48ee8b4a87eb00cc356815b120e14dc09483910a8a1bd4591854901e64e248b884c50daa1b645ee851d10620f545e1858108e218941b3840e87231ab40ad803307ea0e44094853718c231945fe84610a4a15443f787f10ff643243d88afd05fe0c1c5ba80fb1d3a1b943758f39188e205c2628709047d3a7663285251d3a20bc6294e9da75a1aac178870295fb0bc419d439187223a7462f8bfb188a118418591310ff61ec419d8fdd18a2134c132826715f944c67f092e718a2511460d4e9d87223a74898830b0dce20bc2928c4d249e0bc48bbd44f0ff545164178c38a2634eb435591769d3b14940948bf517ba11842a887f121923a747eec1290a6e121c9d68d57102e191e1b788b88b9b3f748984391872217321fac03307ea191c63248c586fe4afa323c8c507ea04a429b803312ae255462283d308ce191ca578625082123161fa86ad02b600cc2e6464b8c4e104a2e6cbfb08960c2c257d18f163a1b4c3f7944525ce306a1fad1b70d5a056c01984af118a04a429b895b12b2311c2a183d308ce191c32583f5238e173488e8c53183a169422e86bb1f9123162928bfd089615443f787f10dd643241188b3305e61c0c35593ad0d76314a257c0330d5a056c1c886e7025214dc46288030fe24324257852502b63a765f3919522890e4620b852502523a741c8830b231d0e462928be707224a3c3f880db2192451274ec525025214dc9d680e908961aac2a8813f0fe20b849b644af905e12ba401cfe1248e24ec49c8c3909b6200a462c1290a6e123c9d680e926d61aac8c08e9d21a60bcc58f88c507e946de356815b0a921cd285cc30b21712c7622586a890b3117497344af84620c2c37387ef0ff640b486d87b1095e1c4458e81490c6e21628cac0db251d451635d91452151463e22585510d521fba58ed44b1639460609482f925c945de17890d287233f841c88550a2e3194c25b516b8cba10da87ec293169920c622580a709b61fdc1bf87ef257e1f444184077865201da577d1dd16e51ab60948aef0dea15240a0816105ee0c6435682da95df1524577833728251c4e81690db0e221c4c27f93568a730c2c3d487af0a72436c87c926b095d2bbe57790fd0066278287ecaef046e43f28aec6bb289143f601990fd01b6182c9488a0e8c1700cc50e8461144a15243988b130fde40b43e8860b140e08e411989ef132217b4042806b226b17546c851318fde1542892c0d527cd2b6e0348ada95df2bbc892510fa21e0432892c1410a92058401982a904662bc287ec53725652bbe0a0854902c2137c92387f121921494682803305522bba871c353069e104a579c6ff04ce1c12577c22f04662bbc4be8af30c2a0bd480ac6e70e0931062308c409d3b241c5f383f517b934160a08549046e0582625c48d09160922607d3871f112f9638984b126b92eee87c9246973f0f4c9e546d38a4a148462842d789be03c418986d3244a4d0c27b82d6968b1b4c16b4b35a48e2f92589c5cb08c228724e1c0f10fe61db43f7902d138526b605384df01e21fcc3b687ef205a019c4e14803a38e0fd460746478df2191c25b46a98fa240b40538149028e12cc8c0464581e205222e5c5530aa2137c2928a22896f150c1e9846728661b1a14fc461053d12b603e805a87cb0ab41cac295135d0a7e8718552850f0acc158898680b713c494c811880670a7c019805b013a0a9c14342fb817a35e2143c0db09ba46545e987f120060ab44f180e9050e49a45f4429f854e0a7c29284dd0066036c92387f1200644d4864809d05f603a414385ca85f7137492387f12192149489b9130853f0a9c04e80330a4a137406d92470fe2400c89a90c9026a04e409d805b0a9205040b080e9050e1b0414a8bcb27a62d1422b8071053e151437a86db220a0c948e6924d16260b6c354873b1a0a200c322429f806603a404e82870a4a137406d92470fe2400c89a87f30ffe43243f790db00b615245f5921d23aa526a143c6ab275a3d82019c1410a9202740b0805b054e13742a491950fde1fc486d90c90066))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc252841c8e2b14ec291919289ff3a541348eee896f121c24586c48843108c21084b1239512be22583f70fde12dc25744258292051c25984b509fa13fc21291270e292366012858507de1f6e1cd835e8f4b431425390bc8c370484181814689431e94250815b072221647f087db11b248a42928fe11336186a46ccbc7288a2faa3edcb77288a2df23d2c7a502b61fec3b387ef205a04741c880330a922e0c8fb8b4b0fb61b6c32f9169065e52d43938ad31786117439d8857014648ea3edc39100662e0c2e58bfc8f4b1fbc816811d000a00cc2a4814102c212843d291f7297626f23d2c005072200cc4e7461ba46a154442c85250c362fa2392c72506220c0c5f0472596f60c2c5d1464f970e18f45c043f78fa240b41fb44af8aa2154c27984ae8c4b14942a8431f814e40b43e886a905fe1c9c31b91fe823b193c08e815b00660c7c225845d17ba311460586ed288a451218fc64f024204740ad8033063e2f7462283030bbf1494173948e863f20c43278625023a056c01985490a6e0c0c5fd8525063e48d43fb85de863f0c0c1868b4b2276145c289916915a61b6c07d890712120bfc05385450fde1fec81687d10ece0c7c25984230c6e1c9c39d923b178613c43ed847124924382327c625023a0e440198ba1014e112c1c8815b00662e0c5da8525231e154418387ef0ff62cec375876722d22b0c065806b171a51144178ba48c4b04740ad839100662364327844b0c49193e019811d02b60e4446c872502422f7462386ef21ca42e429087ef1872216432746258066056c39287a50c4923665db8b8317420c2c462c44b10631aa4312c7ef0c491c9618887248f4b40b4a2686a90e4b0c0c5fe431f8242050c8639030823b00140198a0708960e444e784a10a9205040b08a23023a1c9428b86f10f4a149443d88790a920c7c91f8727143a43bc8a18551134e1fc486486d28f4b00cc36d824313791c96002803314460e444e784a10a9205040b08525063e1c8c36d918f061a26f2369c525136d001608480048c6b2cfc52b449389a6124a305c4dd181917e620093ea892b135424a45e188b644e220dc44d0ce10df606090f2868317d42fc431589aa469a11cc1670c69047e295937280c751c4206400589be03c425081410a920584002812100c6047c11c8ffb1626028c0a1902d0fde2cd208fc005094205042a481610066047408f8d05062a112c6204315a05a1fbc26f91750a4a311405392c10c6e0c7c14987270db62dca08fc12109be03c42a4814123ee454c0a1811f05fe029c8158c45126624c46208b630a4a1b6c2a687230e4e1fd428b86f10de618dc32d881f0b024d148a18b1e80c7001426f80f1094205042a481610066047418a8b1300c60d043bb902d0eda1fbc8ba85250da6306c034810d01b60c7c32f87250e4e1bc425f93c486830f4c09080f122a6050c17f80a316e90c5609080f10a920c540a1811f014e018c23e8c0b00d234f41198084862b40b43f783151816311429287f6862b40b43f784df089623148ba85251835047e09091f70286029ca1b8b62823b05042a4834902c1018e230845d1829001626f84a1072200cc5da8525068200145b88ba100c6112c904406391e623bc26f80f10a8a14dc5d080a70896050c0a4854d02360bfc3f787fb0fa21d9c8eb91fd06fa18dc39287270a26145c37886f3097e133436d86d9201e2cec1b3829d1586178485683c6800b0e440198bb50a4a0d04250870b028215240b083370e5a0d1c3058baf000a2dc45d040058fde1f448168461176a149447888ed09be03c429b80a7231e475c8fe814313860e0c20d811f023a018c00287a5062a09dc46c434189be03c425081410a9205841c88033171a2bbc22e87f710621fcc3fd8ba10eda1d9c1e989ad01b60d0406580a3063e2dd632f8b39a3e61c9a1a0c3d30a6e0d041a389c30146197ca0b4b138e5a49ea57ec4b10e29231622e80a711892be62929381248d2bce88f90a8937f14943f888b7a1922bca310c6bb2151182e4e78fdb175d172e09090db205a1bbc9ad44a18066128430586d30b961fbc94e8b128b9700cc30586d3072212842e589bf205a18847fd80a315fa273c5da8ba5253a1fc480191e48c4300cc2a49263166a1fc486486d30e6205040b08337116e48a46328c61136e08bc57c460b80660e4425085cb137e08e430587ef162621647ed8c148c1700cc1c884a10b9626fc11c902d0c4221643f890c90a921cc40a08161116e182c8f88c6518c214944db822f166522de8168621175e2bbc11980850bda44d456145cb814e112c2e587ef205a2ce45da8bb723f62eba250c391006622dc1e984670942240c369854924c6153c3f7902d16ea273c5da8aef174a03c48bf44a1916e0e440198239094240b43f78859183630749908b8c894322dc11c81410a9205841c880330c4211741a184a08c4330744f791f1171912860198391116e08e423383d30b961fcc3b686210942036c4d68b75a3362bf6090814702860c4457e49ad939e2bbc07884df021912862339273094212f48f64621890e0f4c2338537102e049c206841106e2188431381e127ae4b7c4d38aff23e22cca45bc1410a9205841c88537006626fc22585cb0fde1fc481687d121922ce44e78bb5176e03c429289ad116e0b8409c8b8d215242945a2c6bb1749) (ReplayFast.packedGroup 6 0x318220dc5d10835192e29b834f06a6192a2f1c34f06a213b423a85e298c3055c4454afd824203c49d3471580d2019c455463b89a6401231cc87f00d22462242c0a70dde113457e448382424442055d2e704aa4b22054c613205a149437684490a7604840a180a901561c54a0d8c610906121467d86390c7600c49214ddba6aa376a4e1c9c304ce463a255c0f109552bf63be884b0ef21f5c31e831115fa108a3d0d05926490b163d084a9248e1fbc3f8879f05891e8629282e70dda0c0c09090c70eea1e84162d0c9058a09548755301869e0d4c29b840aa12b1bd4499c5410a6204a4591489189b20bc484a4871926622441568870925f4324a164891912205744974891926600cc0a98890a5ff1b9c41752f58a8e04bc59152e7a592094c9b0499b8382266a96ac5130a1a133a969c30317654b161029038a58714bc2ad52bd9af643fa95cc1fb1e294ad62fb8642974714945d192308c4b43e431252ada48e129c8c4512d85320a6c4d34b3186fe111431e92ad23812caea4c912c948f2cc495e8a47257201c2523c9a902be2caa4d4ca4700e24af415289a8948f055495a8a468f871cac3e152c189d603a49e252bd82a6291c598815d25794afe0ad8070a57b00cc59552b993520cdc1598070a29f172c8a75299889a4a6294ad29526312f9686d87d10c7a11345f252b580662cc2959c15f00e14a6618584208a0310fc30986e7202a18f48608832884b140494044218c7a10840538424a52b422c97c50f189c643c2949c331204949be95c926ea5230ef423f44d58a5213523edc02b0fb5135626a84968ed71dac24a528fa0725252317c5fd0cf618ba946c10b004e01ba915c5ab0bb248ac40252858ffa190293dc2b7049949ce27590faa4d71a5439d5269835616bc1cd802b0b1a2cd43fc861725fd49960f1903ea4c71a5411f526183c6181a92cc1e3007240fa924c1e3259548fe0d285af00964c0288dc1bb22351d36037874d0ea21edc3f6835f0c2e176284ec68921393c5601c8f14a3f300ec8fc52378aea167c17e86c50a6a04a46bd522f8bb64a34037522b8f121fe2913d3dd0c6548961c98080a4371a9c1255213856627fc9098c2f02a600cc5495213856605744ff520f89b24252389c30b0e2548269c9837488431df442587790fae029c31e8420a40f03f426752018616172c173914ea3ff04841738144a3fb03a42758118a3f70f3c59751bf825e1472620c2d1237d2ce69428b3896df14bc232840c96d3111c8d54b4998821542529c65f201d26ee52989bb16de0a945a44a5382a605745b48a52a1cf439c419883d205a43e486384a9248d2dbe0aa8a5302be2da65b4803316dd392e0b7816b05051f6e2c487da902b04bc37a832b05b5000e2d885f70005157e3c4904f2066157c40a4d819c963a6c0d58d809c9705c40d88d809a6f34dc1cd8e4a9abf3cf41cd8d5e9a4700ac69151f3806603128f6c5970c55271e2a18537138d478619980b90e52145c28d84370996054285ac5290d6a42d2049c0950c06024c0f051dd860e0c0c59d51d58bea44d40469090968b2d145da51d185c60bc453351cd85de0bc452351cb805e47262fa808d0142471e82c81cca377122c125439f87e219941cf45fb80a217ea8dbc0c517e946669b89198a35b4d2447c5045a08a02828d3c54526a1467e2b1946aa3374a548d04f619ec22fec35d8be6a33324ec35d8956a023151438c93b28c0b181421383dc9fc716d480885ec9f0b3e147f18f810cca3e0a7c2cf851f1a19ac7c951959d9a068478251939f361b847c8518f84aa09ac75a5171837e41428a5c44d07ed0f460138587073612441b083d10bb5451601493132116351a8a1c205259544e6165824aa26b163c0fa92f6a26318f422686e7230e206c860c7d121b64304258870c905b1b344164bbb977620f2227c4db089e4664893cfff25791e8e377812106221e8a879c0b907b943a626e91ac917b22f419d50e5a33e1602807c46521251dce078900e8a731ea429c877321b6129c8e45035865a40d286ec4db08b619cc41190f92919431608780d101d942f69178728a1730c2c389914ea1433fbc08f506f9b0e127a7adc43d257a1c543f74ebba0de2052306c48909161444289860c95b73aec0338ada9d77452c4f44eaf83c618ba73cc56d0bd1073e2fa81ce84b71a24850425784b63abc7ad827104ae39e212dc25b1d763b2c1308eb49d7709641398eba84b73994733825b1cd93d6e7578e7504be3a1a757c27504de09747ad4ddb9d5e376c0fb81ed1b6942c63339322a15b1f9402681530175000e0c38003039940ee276855aa06b040c05c903182460542807c121028939ee13482511cf53fee01a87810f6e05d430b835e87b30f6421b4fdd87de40ea7d2d3e921413a7682190650b3a0f1a682d0c9250131861e7843d0c2649842a84c4788ae027c4788c41a5aa0322606d0b12215302e195812f23a23fd42669292905b13742e8854b105a1b8a5d1c83d21f248d25bac16928a64192079c12101e60c340a54b3f8a6e0f4c2339328966b16243fc8b1386be2bbe3db878a94af12a425983a48c1318240f049c393863aec1318f5a9387093c1288eca937b151c0918b22936f26b486e91b4935b13742a9499b807205fa498c337054e3f7a478c52308ae1542476c81b10461f4487c85510aa6)) (q (ReplayFast.packedGroup 6 0x256c185815b121103ce37a832b025e15ec00f81d32276092416f40a98c1603cc44280a90c161b444a4895701e621c40908525069621ec91490d512b60c34441434b869e355c2258ba3127502a630586d11292255c376884d10e20d3c1a585770ad2254422489250c56223409080a910f6355c49d848109a63d6a054c6130a4a1bb494e80f10fde1fc4054936e911b182c44280f2889321c430586d1129225442248956910b055444d44498a6e112429286ed0aa2438c30789be91072f6c46d486d8a5612aa325c6b5126910ee1a7886f10da21fc439843b0d6a0d5c7da460b8c161b443258877855a21d2305c0330c15216e42d85d10bae22c242dc9150ba622aa429c8730d6a21fa418c9430d6a257a38ac9370d6a254a37dc6b512311b460af80f28c97056c079460b81e621c4305864b02be2254225834f1aae224c0af88951746227a325c60b0da203cc44f864b110a0bb489f815f1129192e427864b111e1bec44a8c171fb11bee427834f001e15ec2b4801708ea108c446808111261af41ab80690d6a35f2368c0f302be21c43058895112e112426e8c43113d182e0aa80f28bc70acc43b453b85660a6c42d44438a920582079c0f3054e110a272c6b5083511d61a7800f06a2005c27685e308ea1392221c53b129221c4225853b1292110c368893b1746255a29dc53b02ba21ea29dc0f3088621c4368893b12ae14a429d8833205a43dc0ab889a8a7714c44ab82e70dda0d3c1a987050c1e055c452846f0815113e44a80c512410e7e22492350fe61f043f887c90a42136c1bf83cf06ae0e7c8c144438df6113c07988710a76110c305894912ae24ec2248ba28c1715ec2b486fb01e6113c39d853b0d7a503430592db129a3a8449a460b8af615a437d887101e6113c39d853b08861af4a06860b123217448cc8fce8c1721c4079844f0df614ec22184490c1614942a687f1219246648754443922a25444a28953126e110c91a86b5125e1fc229dc8710a7624544a8894512a6110c376852525d217869d587f08a7721c41a783530a76252448b895708924ba437682e70a4a1fc4864811f0e0a2494307853308fa102a29dc53505664dac43a886d0bc221fa212c6ed0a760f3c21246fb81e61c5422786fb01e51de67768e1903ce3d3237dc15702ba003c00b8081281a21c42bd801d0ad202ec21186bd0df61de444d889f112e224c03485d10d6a363a3bcd0f70ef21d8c223806921651bee2bd85690d7a503443f887b109e21dc43980a71dca1ad472d444f81e621c400e8017089e20c437d815701760574395857b0ad2108c35e885310fe21ec439884f0d6a029c730485388464d94007801702ba02041a782b31136214c223806901e2029c2398d3723711bee2988871056e15dc2bd84230df626f444188a50566228a452c92512ae0a1444d48a38a6215ec15b85770df626f42a4800f003e007400b88a3125203149c148a38a6215ec15b85770df626f4452888f11464df444948a58a9203140ae886e910714c41a7835308e61032429c37f124a226c21d8afc9063113c0798715922e0574159886c889f03cc2278913122e450448c444f9062229443884db27b21fbc3e887f30f820f3c1ef8443001e005c23b844f010622cc1bf92832292220c69e81530e2a214a459c8b30c7301ac69e444f89b64f643f787d10fe243241e7844306fe18e422788cf0476231a467d4b10c73003c00b9283113e054c04086391a7922be0819030914b20c445288590fe243244948525115d229643880f31062110c26d864b119e154c45287f3118e1f048a4823512f9229617288710886136c2a987f30ff61f043d8823511ae0ceca1b830111b6452445248d78d2a1a3498048cf856e192c39a88cf05ca0bf429b834f091233ac7c493670d1e16b2467c8c7136e232a457d137124920c607988cf10e225244188153112a0c0c090814705621df414d88af1096235c8da9169129d20c60538830919f25241598874915314cc9b5483182a62252272c07f078503ce48480f31152139415a886a89cb054c07988a9121221c444582b510d613940ae890089cb0ad4435848906a2112c41884e506220c343f9890d119e1f048d3914909e223e2368c4e926d119b635a88fc89cb0d3c91a8d5711f9052e9a392710a5903ce4388235120a052c2a280f302ba21ac484834f06a2242c376842311fa13942e385d111f213b41e0846f11f6184c9b144e59212242c21188fd0d6a14a437684e5089a1b44381866d107a20e427687c50ffe2d8447c46d185d6242a336c4e50e06106c41986c909621b4481687d12732475c46781031115108e273936888371c0c864915481e708d44828901029621c41a7841b0c6e03cc47e8d5710d63f6c3f7902d0906222c199873b26d212fc39340f3920a2424480844d246a1fbc81680f310d6120c44583330e760a8481288ce81e745a40a988cf1116029c079441b920a24244808871089a0d3c1a8842311fa48d43fa881f083623e4476886b00fa13c49af83c30b8e11ec33685370c1e438a476c871121224142268901084646cc47e44239212240422688ed08364da427488f8829721c4482844d12122434377863d2382212487c814b135a24020a5c90510e22424486863d0dde470442387d7109242bc2268423096631840908311014e052a211c423014e) (ReplayFast.packedGroup 6 0x9e46d8ca907a240e44888c6911b632a41e89271193a009c0cf81b5037e32c466080490b5e161c65f839b09f21d2c3c4818904ee09e40c08cba8b0f236c3038ca887a3244446d8ca9198e0f44306819f036a06fc6588cc10b0e1b849ed8cc10b5e31a40248cbf00560e6c2ed880510121e243a78189123b0a4c037460d91b6521c65443d1922231a464e802711b632a424384c70972042c08c860d033e06d40df8cb1198201242d785870dc20f4465f9055072648ba306c91118d2042c46d8ca902d2144c28884870986131481e8cbf0922262c0d381b3196233042ce82190b72086c9ca860d198a10dc5098a0d0c7a2802488c8db195214442438503037a320448e8c9d12223c54999903d0b46169c6608cbf0826330c66386e109220fbc613491191b632a448e85150a06244248ec8db1952247402681bd25b1247646d8ca92596236c65481bd123a51f4663820504ce32f248ec8db195214542818911193a325446d8ca9037a145428884870986131c78a9333207a169c6608cbf198e12443708ae7035232c410d8437042e30e40a880a715392446102813e9203162c0d285af0bb123b61c980848c1b1a24340860c902b0e6c40a48e98a2a140c09f48db84c609a446d8cbc91c300dc08980ec91bf122c24682c90495236e09c8c9c91af02f410e8c9491a7068c46548cf8a6e1042465c5b1261e231ea458640918321cc5ea48bf89b2456a459c2f121a122c634a847e91570fbc67b44b78b3e12da452c3eb19f9228e22e84611809227e24393c891233c747e781ab1b2922365df8bc3006629aa445c5371479221622c84611805220e152887f854e287243bc8771c0e3edc1f58fba90ef21dc7e283e91c3121de1f383ef1c1d21ce9098c3490df21bc97d8e6704d63a1a438c2cd08fd21be97d826304ce39b2435c5b12289218e2fb93190f2a073242ec6d721092156097921e909b1ad45f1484187360d82418c687251514e61858538902b00ac59a480b8b2a3fea224c03508910e0e29583828c77148c31d423983de08e2254c5950951080e101906c88eb057423a47eb80be348a38bc69d22f11bee8ab801c8da3134ca3446c989da50ba33ec45927fd19660999016847317d411c464b8a5248c2305c2a7292d1786185915e895300d41b1429f828a0cec254829e8bbf04842ef453b832e0a2a27cc10b00dd13be29b853506f5122604690448893165432c8174887b13bc39d443b82f640fc2b2800903c1107e2c792f8870711048fd40f394f229c435a8a768153159c8b0409d8666197c05c8b3923c21c5c85e401f8c96253200ec01d01e6007c0af815b013a21da00ec0a901e6050400f88710af600742b480170876112448589011266108c37a86bd11fa1ad406280bb11f6029c730873308e6057472a8475088e23e2054c0a90876107c00f88e911c205741c1443b803e00cc079441f82be02a400f88e9013a03ca1c0c48926cd03ce3058155083e03cc00f838110ea0acc480441f82ae182a079c60b02aa182c00f80a901e623841c083838566218a1c0c1530c1503ce00f834f01e60e046ab82ad10d50e06079801f10e214d44de86e5069e355c26e844b0aa61fc486482b3218621fa079c01f10e20e04079843b070624fc0a9841f10fd0e0e00f838302a60acc4394383a5ea1b941c1443b803e21c447e815310d6107e22591b28707007c35a90e906724122079c381003e03cc48689431062257c97a86e5003e21c41c1921308961fac82480db05e6460446543838a42257c97a86e5003e137443885e127b10e0607985070a6e107c1c084c10a0e04bc21d8383064e3ce40a889a90146311a1c1c871003e137421d93d90fe243243f790db0a3e141c373918b05fe054c79c843d070623f221ecbc100e20acc42a443b803e14dc283892911f6247437386b5064e3ce442e88be8703141c07985370702107e486892b10e2007c26e93d90fe243244af883105364ed446f88cb06463ce21c0c5370a3e141c079801f09ba21c4366838111f623f4485843d27b21b9c3f8884121920bfc5e084f887072c444604381803e141c09783810646451c09e821305b50e062a3940f01ee14ea1aec6fb122103ce37a92f50a6a0d2c2bd801f0ad21af48ed854910e20d3c1a881530da210f407984c1099a474c881873b0c6e1a0c33e9183078210ec15088d081e721c400f86f525ea147c26e854f0fde1f448ed832b0a92054c368843d079e15ec2b486bd0fe61ffc3f890c90f921c2c097857702a204f4051881501e64e2460582250c661b2439d866326ea4a2420f838107060d7462389a886bb0d7447e8b0d11810d7626e91970d6a202c1ae86e30bb220143c487fd261618fc2f98f188da3234c150886e8c17007c30582a71115182e0ad884f055a007a224c2a7003d1086226842087ef027c705434b8dea15141a984890252484200fc01f02be0d2a00fc34b015223cc00f887b121224cc37289570846224449d434b8696226c00f887b054a0554484434b803e21c405488f3129205040b084af10f60d2c4ad863d046e25421a5c1290896151437a8b2312ae147c29b9175124a1fc41e787c9165e4e6c463401f815223cc438834f003e054c44d80a702ba25242258d57127648d43f7902d07ee2c7431b82ff0696236c189948512b6242403b82f726fe49321a5c637238a))) (q (q (ReplayFast.packedGroup 6 0x29f65558a7c976743045ff4aaba28a185c30a915e94fb2aac67b8f73176608b453e4bb3948e184c5ce8a4094fb02146ba8bb314fa184c541806912f129f653e806912d92ece5ce861321822ffc1528a26973b315c5ea830317392aae29887bf1b1e2aac7b9821d19ee390c8a2914f056640aa555ca630e4a30c48ba8bf917660a146314a6394ea2aac1828a62a2eb0c2c1888b809863315c6184d8fa2ee363c309861522ea33dc7b95177847e078c67b8f7322ea184c8bb8aad14f20acc4bc5177818a430463251759182315c52e830514d9363e6c791450c2e457e4398b9b1eb62a42558ca6714f20c1455850c186220c2c5c24cf7866a084410f821d042e09dc7998f991c863c14993909698af0c2c1888b789857057c415c161105608bc318482b9f2e33dc5508c57185e2e544fb882b18552a865508613151533de50c8aa518ba2eac078917d18b1315e30980c518a92c6658c8c5719ee30b2593c0c5142d2c668af8b270c262c6284dc5672135139636686e709c9193e5c08b7b0c9e10fc860516193b61ad44f0515f8c2a1864614515ba8ea3f6a8abc6e7241d4556275860724de49ca29dc6dd0a75453e8a78a1f0c3227e28a7c6150c2e27f28a4c6bb24a2288a7accec704a23d628a2d1450c2a185c5e9514597ee18645e74f2f9d9237cc0f38f2ea283186470c50b789d642dc880513f86261ab2896c52f041239ea893c06900ce2b1a327c64f16f5076e1e581da8ef710fc3bd511b88be2cc288bc99b1ae944465fa861317a122ae09788aaa20717dc02490f78b62061ca45863ea1df0fbc7cb50eb93620d5c4d94b318ba22cc2874c6b50ba2117c3af83550816183ca2d4b318c7a19c440d87d121b62cc20edc1db05b54396034806b13292606034806b1301177e18185de8a0314ac28046058a22181286ccc9d254d32c619b8cb0978316145e050d583d24752420c58910813fa63348fe88c930d44324432b8dea0caa5b0c02916c12e8e1f78ba28da3148436850d1835648aa302c5050c09432e64e93ba95fb110457e50c78b1648fa861c59f244d360602f8d8092cb0a6c1598964a16f1a844a1428383220a0a4e9c9d3060625ea099c13307ae44720a5c607029542ae3b8852ca11b360469e5085854a288a808d10520224712836c2a5144941967b88aae8c9315a42bd86489513288c14c8b728de70d441a98a888caf1bcc32b5059860605127fdc6130f9243241f8942b273d26367fd898ca07f0cd431a8f729cab395403b502188be445a80bc3cb21c9401624394751b093fee14c82af157119be309866e9fb735ec3164fd9854a25da7ebc6531e6d3dc6182830b14c93d6e185914e9eaf0a3c1518ab88c9319241a9924100392d5e22b844b16ad3cde23286c69e3b04bc19392549e33084c7994ee58b2e446a75ec6bb18b13a8631493069d0f2dac1808ba89cf711948b24e6d825609224dcc6db06624d3a195c32b025e0b7a4c6c98d1371396e8659246931b0a5c4c64e558cbe00748774d8f845a291a337c4550cdd35f68108a049a6f1cec9494d23a16e12fc9614d0da1f223c267dd115239e513267bc617148d331e9db847a998b145c28c82d899871214a264c27861a4f324d6c5250dda0bac4d64c25a2ee493a5e5c5070a2e1032544c43700391896312883c931710dc26591bc930b309c6128985179605544c58a88984f26140af8bca931700cc6134985854e309a45bc98b1309211642288b71d8a07dc6e048b783e607d46f748459c223b8c0f88f8a8f8f1b9c86c88b710891dee31e86e70a56184c1e790c10f8e20cc3bd4cc18a5e205a625c5470492091c62586a7237d095e0b7816904ad32fe6d68e8503de39c265ecd751d9a06c47c84cbb9bee3e5c0f78f329963182c15282a3132132ae3058fde97c72f8c75e826b1ecd32a625e84bf0b8932761a88353085e0072324c653003a192264ac56f0dba4e92640c4dd0a992c0e73d8b031cdd31f61348c7c89ff13fc135826d1cdd31a609482da98c311843394c5185aa423416d4795a4b61e549864c47807a4fdc2b390649887118492f4c399d7e30e413582691ee21e4c73e4c399d7e09447a8498b930e0d5c4c5471f8a2e1c7c21b4c358a4a047c22a91b08dc71fcc3ff87f12006136c249839b0dc5305e37a82de8f5f0cec3d487af1817436c87c92ac980b42ac8c54c03a3ba29541808a6497c7094412a8eee8c1b18348968afa90ab0cac42a4bc18cca4c8a5d1c58d00620d7a4bfc97f15752d962d182071e2a10141039055207a06fc1e44b618b1606c46a34b3983ce07ac6554b35811a068c0f38862965f16740df85e88417168c1058fd69647359c6ae82c11ac51bce37886f321de4a8a58ec86f27ee270a582cf731eba0b047994b0384a63af2573c455224e4a02509d4750c5526de7488b02935b2c142a649a99ffe1bfa4adc4dd09a631424a7c4e72555250e27592aa926b3cdc7ab49338d6e1aec5b2417f807a05fa497c5a30b3e21ba031c0630c61244624691ba91b7184c9bb811e91af4d5c8c448ab864e22ea27cc4f91156340a452c3b523511d2e6518d0f092233f2306c2b3225a265a2c3c6fd1a1913e61f488a487a319e49774189834e218a0c0c6fd18d9009e46d8ca9091612340138205197a0604125824f197506064888c6911b632a40138c81040a145428988d705b5) (ReplayFast.packedGroup 6 0x4147b98285031e1bd41fc42859ee6055c0ae92af031f1ab418582a720d9041610e821f042e08447218f991e0a3ccc2fb930f011e5162079c59b205204fa056c2a72039021e13b819f000e0114082818f071a3c1402e81c3037a3e44766917b0f161e040ba8f7f04d646147cd406d810e01b40a98155063608d4658408780da006405692f3010d02b600c806d0ee6021c09483270172074c0958c5080db0064056923d046e03cc1428f7300da0c2c1bf42858cc60adc10e821f0422085c7218f991e663c1404785f70b6207443cd87a7014e1902079c237046a29cc51882b1154502b600c877303a63ccc043841703c604a415b822f02c203cc7b9947f255202b405980b7044208647cc8f050b624cdc3cd87a7256a0a14185806c850b2254867813e815b1dcc0798f390a2e074c7b9822f045a3ccc9cd8087082e078c15b8e43276e023c92d821b0cba1e5c3cc8f050e861d6c02580ad050a09dc3ca818b0b5e3e442f3859d23290a165b68bf306262d1a079c77303a63ccc0f182b7043a087c10b8e431f323c1492d85b10bee012c3cb8ebb0e860a440c540198032055c00c828501e61f4c1968f7302a6055418d886d046a21cc18282af158121ce1578aec90db272c1828a1a863708c418d47d380320a141188235046e054c4c6831b979a0c6c03840f3850a50dc00c815306663dcc0aa80f329223a1a212c1e3047d0c7e7bf90ef1bed0a1600c8157010e00640aa828502a640d415ac2b529220a645b542b5a922285a142c153206a03ce5a3829313b90276091809c810f11ec7c480871852110461d408788f63e2422c831e8033006404382b5050a109407982a50a6244ac0ae870502420c0c43689650fa6281c4fd8cfb14491f4e06288730fa627d24b2d48113dd21b623686530ab612f421a80a326f503ce298912b02ba20ac07889af17a22e0c5e180f308a611b47c444258a6244ac0ae842502ba1ab635682b31fb11ab61538976884b25a411a84248637027c6fb4285850a1d9415a4285850a40fc4e98980850b0ad43e185312256057418d86ad050a1c14153829916751c164e780c513890a16090828505662a2414c86ed16b621b45b142858e0a281c4fd828514451c16062829b13651ab6415946f170603ce5e88bc301e62f72212c085224e35d218dc15d06361094159829914a910960ae831b12ca25da18dc96914ee0a8452642b586360ad4382806d1eb60dfe61780c518b50c6e15a943700da0a3c5ac80c516d50ad655182a714e503ce1bf8afc810f057c18d82b50e0a04840ad80f318b60c4437786ad010d0ad6551815b046625cc15a8a308637057c00c815b13ee0c6c3828bdb084a309c5b54425818a10924fbc15b12e62a8c5ed82a114a1274e19a93171ee526de0909058935f0314a2e498194f60cd452683091ee5236e8db8bce9057275c06289e086372c9c4fb40f3a3e630bc5ca93c713ed021e7b9831b16d50066043815b0031021e00c808702ba2a945508f97136e2a8a043c82b0032057404380c518aa2fbc62c8ba906064282043cbcd01e63dcc1478086905700640ae8bad1ee61dcc0f18cf6803300640af822f0ee718c458c8f968e4b30b40628c588e0b2e540628ba8884b0a845ac431f88f6307c2268f88810f0cbc5ac406d979a03145f7401980da0064043831f054e2a9a18fc31f084a193c38286131f2e18c422c82b312ce236c2e9822d12c11c1617f8a651806047c812883b0c6e207c8c34425863e0584212864f92f20acc55644258c2614ac19d87ab2192047c9cf870514ca1ad427d84591ff6298218fc96d05662a3a043c087018a0c7c2128a1f0c9e2ec2212c42506062eba212cbaf1ee6090c212431f810e0c7c392830317691c967b9872513a20cbc14c8b3c8e4b04840a2832f174d0c7e39282ff0606477436d902508b218dc32f918717420c7c40d47258a56184c85089cf01e20cec88481448c9f0c0c14c8f73084b0cbc4dd408781e6021c4fe8773173503ce17f8303060e2cdc812865f0442494c5c940879ee6021c4e2832f05322cda043c087051e0cbc4d9408781e247fa00cc1610a623394674801914ea0b0c5368a7914b225a47cb852b08b21bb49408f8910661554043811b084a1f9c6fb8a6f07c611a47bf8a6b0b420ddc034803b1ae9021e53a82c31f2e339c6758d85200a167c0798f9a8033058400c80c517ea14c40438bfb05fe3394327872517060c349768b4a8e4b302423c8f888c9f1efc5c1852b024210945ee408797f63dcc5c19281106640b48a991f7065e26ba00cc16119ce33ac5e78b790c9e0bfc1868b410db64094391865f179211340538f891c86155423c8087045202ec00c8b048c9f275c7b9832f16820a845e8406d985601b441545018a564052161ca6d0c2629e2036ca7d1f2e18c40f18cf700da298c7b9406d9f2e5024799863103c614c4672822d19ee3dcc16180851aea01b4280864f060a28dc03389d28c9f260452d4501a24e25a2036c501158a2e44185806d13a5140689389e506222702161c7bf0c9e2ac43928a930a56140454c8a6905861092280c501060a297a549d32f15251c965368a7b226229ba327cb9d0e4a0f3c585864f17652c2e562830b055e274a327c52b284a1c144198b0b0c9e2e1a53eca7d14c63dcc1088cf715573ccc0f78df694c7298c8ba92d317f1)) (q (ReplayFast.packedGroup 6 0x19945e0880d101e413c3fe87b9000602846ba81bd0072163c7999097262219047218089082e42b22c7c1bd257207ec2d385a91f363dfc83594871d1102867cc801907be2f044088757101a1e2405087f91e09028600c83df041e3ccc6fb808d004a0282001cf9900320f7c5e0880d209e1e24766858f1e66425c72182191e0a06940014607805e42022c7c01907be2f0440787831d9a083c78281a5226a37da1eecf9707ba445c6fb801907be00942c781bf03f641421eecf9700320f7c7668df7005e0f742c7d1c91e6510663d080a087bb00647cc8f9707ba35d4766858f0be60f7c109820f1c863c142d884771f12199c8588419250a203223bc1c30d264ff21eececd0b1e3e646fb83dd03464a520e0c3bd03810a16041805103523c120e0c67f038108ee6e892ba831f19e48fa41058d264a42079c4571145021e405878a803303cc7bf818f0b42041414280f31efe04147528f91010e0ed47c4818f0b420e4c6fb8ecd0032078c0f3862f1e663e6410986691c86083c8638f04803303cc7bf81051d4a3e4404383b51f1200642c58df7005e0c4c11d87550f0606bc6a3423b88ae0282082c0f31efe04140c782070c0d04160c78ecd1bee35d411d80c3020a3e2211dcecd0d0e35d20c7c0f31efe021c1c9818f076a3a9411d81bd20850fae04685f51d121874016904a84773e447cb8f890cd637dc76683eb1e0a02fc11d43eb834a24043c39134831f3e5c0798f7f1bee021c0c78d75072600642a483eb1f120ecc7c8858508ee390c4188f990cca434478281b5208511de05e8df687d70fac6fb418f9d9a07d46ba8393003215241f58f8907663e4465e80bd1c8620c47cc8665253503ce0c7847701e63e5c358c5a3050b081c78a40f3831e11dc04383931bee0a140798f89077a3e449248ba30f7620442c680190a921e545e0808b1f3220c472140f381e607bc7998213075f02fc72140f397461eec408858d0f2a42c4046808b1f3203cc799418f9bee021c23b875b1f2e3b340c781e71e66084c72180bf1f121a3ca04418f9bee021c23b875b1f2e0c4c7668595072600642a4879507d23e2434783af077a11ec7c894091e6621b47cc85ab0d6220040d2818e900317dc84881748d633e642fb859502c637dc018834d1c8610dc84b85050a321e5c09f87b91002036c1b086b1104921b6418821b1c863c140d287d38abe1dfc0ba4795806241141af475b9d9a00c41c98285174607d43de87590626028223bc08708ee1d6c3ca868f27c91e5610387948eb711dc6ba8df70062021c1c98f970b1a0fbc5d187bb0f7a20243ac875b03c607bc799820f1e0a45c47c881ab0b5e02f42ec8e430cca08a47cc479586aa45c41e2475b817a0284721808d1e3111de6ba8df7010e0e4c76684771f2e030c7c481050d0f079c799865d8426183605e8e42820b0c4c00c8549020a3e445b0877f209e02f4721883104263e649888f32820b1a3c00c85490b2e4cb479980bd08f6390c216810488ef3b346ba83ef03ea11240d183dd9e0a0c6e05e823b8432390a0e0c5b303824562043c3dd010e47e47bf83dd1bee1974043868f1f120c6c3448f91062619ec00c8031072e162405f844b06be390c60087bd04261f4c3ac8f331d9a079c05040878cba198c1ee8df7003215247cb875b1f121a4c34384771f223e642f987d31d9a07d43ca8f7f0076482404291d923be08ec11e80870c1a01c23e9c1bd007202140418053009a10dc2828519022604fa3cacdf7035e3f723adc4390eb61a5c05f87738442390a3adc01903860c6c05f845d1c862b640268219010600e48ca465d87ba37dc00c854908fe3e2418d88a287bb37dc1ee865d1f2e35d4347837e8cbb198c6ba80190a92030c7c486930d0e3e6432e841708ed19762f98f910b5635d432e8f7f20ae3b3465e81f5083e4a143bf465d8b5616141cd88d90f7620240d985d887f3078c3184313811a022c18943eb818635d21eecd751bee00642a4847f06ff030c7c4431b87d60fa47cb91f91efd0c4e78c8e42850b0fac1f78f8904730ed47bf418f84323c12082c2191f322cd478240f38452390a036c27b22f500660368019020a0a14118815d0a6244ac0428d750252339c675823701e61a3c3448d7b10863e247c89163073a3dfc0c782391979063e45b8add05662b1a079c23102ba14c489580851aea198c09482b71f2e0c4c18d8f050432086c1078e431f323ccc04785f303a21e6c3a380f3207a063a079c6631d9a32f42c781e90d2603cc30e8f8907ce3dfa18dc1a31d9a521c09f43139aea25f4555897d0cc6339c67581df03ba083c10982151e0a390c7cc85f31196105c20c83dd1f12147434982d31f223d749348f7f207a09447664285850a057c11f428583a63ccc0f1815d0a6204a415b8ce719d60a141038d7b1bee04fc766808d03921e5c3c183131aea021496c84ed00a2156c78283bd076a3e447bf81a502e90c4e15b81d31e66078c6fb808d03921e5c3c182071d9a2d848f68f90850b3ccc0f1815d1f2e1c3c3cb87990f061ee43ab8285072608346fb8ba320863dfa142c1e3010a35d41428ecd083e17b465e428583c6415c6fb8f7f011a00941f780a0820b08d408242398b4618ca0c7cf7f047237da082c06d0032057c082822d00e218c48a28f96820b055c0cf815d0a6204a415b8ce719d6) (q (ReplayFast.packedGroup 6 0x57439582a720da259c153815d02ae04e441f8621054a1b9c170897713f61ec42958c0c907f04e40ab815d107e0a9488586ab214a1b9c29882e112ee27bc18587b1181a1c0427b84f30c1e263c50380a7160e2da241fc15702ba188615282e112ee283c29486210f630c2c419883f0b961ec44e7944b05f2269a4b3c15d054e421242bc6ed241d13962728305216a0acc4b844e58566259a0acc4e50e5e1cac42b81590aae05745fe815713c229dc11880a317f61b9c8ce8b4b027204dc10e82e105fa483c5f393c50dee091410982de91a729ec0628bd4905720ac4b4485782ba1cbc407c2350c15139611a84e482b308d40ac46858a5250820acc4e50d2a1cbc342868d0d2205644698d3d101e2f0c2f9844710ae2f72469cff9078a055c1188071207a203c5ee8a77014e34e469681f51a2d203e0ae860a900b0ab44ec45f39786114c5e8415982b213960ae8cb08637297c712415984621a54348872b0e5e0b840ac92c5290e40f488583c50be60c6c56a8ad315ae2b3456384e10a52139218dc80f00d62ef45e3831b178517ce0d9933d158e0e741cd8fb4863714a426b84e482b31cbc34686910d2a08c44e9866300e2056418d85f30182368c0fa8e588be73f040fa8e088637389c0608ed882b316ac52a8a31135e083c534858b02b20c6c72881f51b410c6e1ce80c30bb2366440280492925056606080bd1c1637342f988d3218e029c1c98a2d02b20c6a534ca691c4a030c6cb4a698182297e05e8dbe946328c40f381e91b4a03047054a55836206ac5188a55018238841078e1e94ab3aac1078d80946328c40608d9703de38a2518cdbf03de3b6a4fbca3103d2079c70a49d38d2a1a144fb86850d2a274a528cf4b1bba07d47584a319dd207bc6e24a1b93a627de72980c31b4d274e06080bd1c19169e2c285a6935f26bc6eb80c11b3526be05e80c31c6917ae1c985ea8ee71dcc4d749c59c66079c711498d931a347a420c02b1081035e06b8246935f3e046b5839b1ee926366ae81e71a8926066e58def1a3e20546f549738a6e507a4b2c0112489240629b8b8a91c3131c08c48d9804e2ce464248cb9d8a37bc0f38f2a918f3afc79281e71bd122de22b8ac891470ef404248958d3a4f022afc1e90abd22162f990f681df133407748739e524b746f6477f872611fa2afc55f0efe107a436c04f1ac9204601c93d0901f01ac5e245078a0e41a2406c50723c514262849132901711f45cf847e9003167483047fd9aba35bc0f78d1e8f4332cc13c8cca8f0f09ac7c3478588be22123b9c7731eee0e746b44781811a1e523b9c397073235b233fc67f1f151d6e36f8eb504a6399a36fc25104d239d233ac6751f051ac63588ec503663512358c1ad035e35b2351c60b19620aa44f046879c8236740fa8e228d0307d46f4467f9d8a07a479546799f063b0c0fa8dec8ceb3ca40f48ec28cbb1a8c36f460d8a8e481a303c0fd02a1163e5778362883309846f0424d85a61a9c12643eb9e6e12f4968437781760ddc831437f81e201a488f437780aa02ea18dd12713050c4e1c98478847316ac2d88efc83730e4c1bb40198b62231c98c4003837208e43588d75003237dc1bf801907be000c0dc8239040e1ac46ba91711f22086c20c8f048473000c0dc8ecd0472067c10d8f05034a19d47c8428583ce181a11ccecd0372000c00c83df047235d41898f331bee00bc0f386070eaa1e0c6a381750b163dfc7c881c3077641da11cc00304723e24060877284733b340dc801907be10147bf8df70b2a0c4c79981e70c0e49dc97c41b980320f7c7cb81b91f2216146fb831b0c1a067c2c78d7504723e24207866b0b5240f495c940303c60fac79942398006163c6ba831b007218340cf80191f2e06e47c88df707be088410a8e431e66022c0f793250f321d5c820803104720a12306c0031f2e06e47c88df704363c142d7821b1e0a088472182151e6617d40f78eba8b1f37dc2c7860c8c831d0c3fc458f8442000a20cc8151efd06e67cb800300321a042d98df706362cbc0dc8003042a3ccc0f7808d00320f7c0128418863700646fb8f9707be3b340fa831323963cca189c215000506e66ba81c10776103a001c01907be000c0dc86b11aea0c4c7c8831b1e0a37dc40a8f7f06ff10141bf431b800606e43588d75063637da189c0030372081c8b841b99d9a06e41898e4304264b3a189cecd0b1e3e4432e8f05034a058c0018f9900320f7c025930f0f161edc6fb8313005e190405f8f89080a3dfc1a684a90e7e123c06780dd11c23a2232ececd0372083c9674641817a35d22c7c1b91d9a163c967462f8b2a00d40d1804907322c4c985461d88c22b8a0dccecd00320f7c30e8f910b16190479981b91e0a06946fb83dd8c0e49dc97b41b98c5e35d41ee81b9035e25f2317c01907be2d8431787848c833b3430e8f910b163e641098e43041e3c140d2930f0f161e0497b8df68c3b3b341ee858f1e6618748ca8f9900320f7c10c8e43212e1e64317c7570c0e37da30ecf331f3225f40e181bb1aea3c1459a8df68b1f000c3448ecd07ba180c87f43dd80063e6400c83df03c607fc6fb8f33062617dc8e386068007000c2c781e325960f722c7c0031f2e163c55545a7873a43422c7cd750cba37da1eecf971d9a02860fa8df680073e647cb85f300320f7c1ee8f910b56) (ReplayFast.packedGroup 6 0x253a1fec0530a82210c27381370272227c1fe9352858f0b1c1528b1881ff014c07f441ba20a24c21f5c2ad17850b1e02982c708e6444c25f8d230a5e4d3428b90ec8707029c2238d891cae259497e42c7858e220c58c42c7858e014c239884307060b8415286ce87070a9432543098c6a0c22163c2a50ac1056620d8f708297014c96884bd1fad03fe32f83ea81b301a422f8d8880a7057402980d909ca0d1c2a481571055014e2728531068e052c163815d00a603641a384e502ba03fc4f1853105c205644e085590839056606c834709ca05744f189e10d6e052c07f815913be017c17c85e100e227642799448858f12040acc0d909ca0d1c0ae880f13c103fe0ab896881b3188408484e50a620d1c0a5805f0a92036407f815901e20e0c46d82c70a560314483890922fe2f9c24384e71b0e10845c186ed0242090c2558b4b17ba1b6c364853c88430be4272834700e218c431e438381b2120207fc0d902121394298834702961ccc1c1805389ce361c07f808100a61b6c1f2438382b203c431084e5068e052c02f82ad22fe2f9a0acc15709ca0d1c59340ff8272429206cc62109ca0d1c0a5805f0a920b8439581570842234c0ac8b2701e20ab45e8852b01b22e0c34e8ab30ed220cc2538af281b313941a38bd10a56241c29884e70296361c170812905f201c430c87c70a022d2c41e87cd07062f742368653027241bc88593c521961a8407f80d882b3234c0ac86cb018a2c1a210c1090e561884272834705c2108432586cf855a1b2e8ab8be68d3b03142e58b828c970ab45fe463d8ab20fda0a4c4650a62052218ac483205e0c52310c34709ca15865fd8109107d13962b0815702ba18842a482e109ca0a9431e82a712ee1c1417c8559133918f652f8a2289cb13942b0815702ba1884152896715460b8455545e185f2235a2b0c15d0c42220a29ec053010113ce2b0831489cb188424044218296139c09c910b26a64f14852842123bd13861538a2489af0a9450e44b58c2a186454644b183aa4e32240c3470e65052609b87ac828b0c2c373944b0f52436c29e84b5028a052455044218d3a014a20dc30b09c9014e027805320250f3618590b486b31b9416f4315889a42ca163c2ad17a105665ea91571309052e0a587ab02b20d1c0ae8b2e829704e409b815702ba155c2ac83470a621eac0ac85410a920b8452a814b062a20ac1e682f906b20ab45e8885708b2401416343cd8a9220ac0388631228a0fdc1638bd1089a106c1508805070a2d0411fc65f294610ba0a5ca55027204dc0ab815d0aae15641a387ab02b20b841f283cd05f2235c8e280710c6e108459384810296442c852823f1fce4832240cf6115fa18543808833107a452c3d98a50884327844f1896913b2185435b914b10661c021e6c3cd0842121c88590a5055a28c2210cafd055a215a1e6c5310a8227844e089e312d21adc20e848726a6442c852835506de22e44ea8817113e117c8f489d9079a1f543e5441d93b6107424085290c96183ca2f8832883b27848b089db0e02120426b85292471106e22c845f17710b1e6c1810b1d15024656c85e1058e0242070c0e114f62f845f580a7089a457490786e910650386070844d16290d661569110868314ac09084aa862b283c5fd42c7a84a18f42f08711109242bc1638a6f23e22dea163caed14e2120c5be40e18dce185431e9345103620743e890db21921c3480a84b109e614a420e8bd681232ffc53c842117bd018635b86ed09c2174422f84810a52192ca32875f083620cc41c80e104a603741ac86cf0d961e7c3f38315058e01841a080910e892cbe58c89de93ff25ec06289fe87cb0f947ef4b27855a29da58cc2ad17e92bf67b086c117d2037c6d78d3f01863a3242bcb8310ae2f9a528d1e517ad27de4fb8a508c7b18f457e4b15a2ae2f5a589d0fd13c5234e4698bfc961728b498d8abc960f455c5384afd93b22f5c8ab8bde86130c249958b4e95df121c8ad4a55868e295256ccbff17d62bb44f245e195b2178457690c114f12bb6a12920e8bc329c41888b7c861317841844ad993820c444b44acd93a20c444bc4685a1921a12184c30914992b068e291470c6e4642558c52921d1051630a944b028a13dc8844a698d6a26123d6c54107a639ec03185fd14d235ea3d5c15702ba1eb44b3833702b20b8439987ab054a2a8c555c6ad054e294e4e7812106064deca0a80a314a6281a551c3370e660be446b86ad054e29f64d38a07089a24c48e28637268a452c40d47ab92ce05643d6854905c21564152899d05f21ab4382c70506060a9c19d89fb1a0a1eaa4cec63114fa26744b14a7d87ee0a9c4fd499d934e47cc4ce47ad82ba1eb24fcc9f91439235e09485310a8211941e99165081a018c1a7857914f91eb60ac88828e07184c28041498dce42e419d86370f521eac3d6902d21b643243b6918911ae12d425384f70292405438180a3201e3fe45518b1506fe2692551c2a5229d2a8681690db231212d40a480a7054a2812354c44d0d512a4e1948c169513078c17e4a7d87a64594206909b233e018c2d090170bfa29a626186c693f325d406289f887ef116430b83f694bf27f4062897894ab056439949b781e226da33bc677193928c65e18069273a33045ee84471a79283ea3d8a7893a715244c7c2ad105520fe15689e28c43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291c3d6d27914891dde0aa80710eee054c15389a68eef05543bb47ab8e5614943cf87250ecb1d949d6453b864214ec86b479f8f3e01c439592ff148d1e163c28a388f3f123c19b93408ed714843b5929c8f0b0a54522476b8fe2400c8f28a468ebf087c86c472b8ebe1cac3af876b00e2057415289a68eef0a94038476b82be1d7e91189a302b61d7a3b2c6ab21bd1d7e03882a716511d2617389b68e8b398437e8e5e8e570a9c95947258e4a2c849598725164205743a247258e5601c4392815514851cae395874593420acc592472b8e4a054c521472580662c92391d279148d1c466c881a31e2d1c363868d3c8ccf19a43338ee31e26068c6c5470d9e8a3b847888fc7166a383a383c55911611c16536803317a11c0e6648cae8ddf1bbc6cb81f71c511bbe0f981f11b491ba66da81af1bb11b7e1ea84108dab085410986f28d9f3bbc7e881f51c391b2e26f85250bde099413683a089eb137c95844e389c609941278e64890b12148a9445389ea44fa079c0f308a51916a2b864488a71e14608845318511b2635d80df117d1ab66ad81ad1d451a8e77081a11e211a7e4138ebd18911a766898d0109223292325c64b09960e34096464b9ffa10dc28c86068c9306846a846479dce06b46c8463d88be48ea31ac5230a42261212bd41904ad18c67b68f628c4b27fc512449789b2125a310c7251549181670c86fd1c39097675f825d1ea117ce12489c28bdf137c078910f253914f629e87028a9f17f4330445ba906153a1d2c46100d6175422d92eb0749178696a87288aff11845a4454b9f4e0aec7a2445b8a96116c2ea94828ac334ac0d98e128abf12fc36a92aa8a7b115431245399c261b8470e4501833e1a8a056c337015913ce9fa88a487cb24c41f244e58346157a271c2630dbd1386029873a89af15fc3244133803604ca244c1ef091112ce25b923689572d9402044a7834621aa05ac0b9003a02d224fc6f924291076185841c890300cc5db44738d6a0e52213c833181620f2210cddf03ea3aca20ec33b0f5214e481690db09ee13d49ac441b94920ff60198b32879b1aac1ca43a18a4a396a1cac52517764a821c1c8f11ffe23c422b87f10f922c32188c331115d05662928c430da504de30c8e1680a7057c029409180d203c406f876b2241018632f942680a70564298805302ba02440308541090e210c2738157026e04e49e293530aea1b5437887210e461474213860524fa0044004849f0752404c197810682b3014c0ae809100c20b840ac831107063d845f38bf517f62f444f0852723ca184c14987dd169620e488287070dda2e0a1c1c1570622014c0ae8159012201841708383220a3f7a1c1c549210a135c152870512ed0c460ab815d00c21524153898e82b3057404881590eca3f7a0acc15d02b20a9c1f242c786524aba0acc7650121052e8a38e6c8293340468883ef192105166bf8d2b07de364a07fc09f228103860d28d5a8123057c0ae806100a603840a280ff13c22ff45c186ef012217cc5e180690292138c0ab813914ee4d1c8f8831106aa1ddc3be87c110964c0c1d04149828a03fc4f0805301c202445e1806900c217cc5e88be709b20d5c06f84950fbe1f8c2f78749074212cc89040918a6244ac3df815717ea02445ee40ff81fe051607082a7054a273c5128a2302ae48044bb40e181c201840a28bd113c22ff417c8bfb00e2027c0308bd100e2186402982e10d9604e470c90c32215051607080ff80c2055c4e940e1854e0be40309085054a27ec51289a70dce2c443d8815712ed02465c18bfd198629da030c15d02be024407080ff028a055c4b480531fe6275429f89e110ca21a417089e302922704090841d00c2276a0a4c05313c244141ca414581fe038404889e113ca014c7f989d50cc6446c0a489d881ff0384048805313be11cc0a589d91086276c7f9842113a90386070809105c205140ab80ff054e288c4bb8a5305f229f20a2c0e10cc602440298ff305c2055c0a282c7070605240ac8a06829344b40a441599412056450543838a5e25dc4bc896f08ca0f4c4218ab112e10b1e4f989f112d627bc0acc30b1809051622680531fe605140ac929909c105664bd8b3112ed05164f9929912d503860708091058e21fc029815701fe3fcc0a2838308e6210c0ac8a0705361d944da438393da27bc14d876513610b1e029841b01c105160298ff312f225dc4b5897512de11cc2238843234625c2070c2e100a6024416380e108ca210c0a58a1f144228741e68a0c81c3038427383fd02724d4c323910a81c3024416382e101c2281c5048a0b079a2802070c091058e0b840ab80e1028a05642398a1f1442287453190b51419056622380a700a63fcc17083831cae01ac10c8213043a08847888f451f4e3f1c88181591599051607082c705c2014c0ab8ff305f205142398383084208d456d4145943e28840a289a488431b04223805322923f22163c1570d5903860298ff305c227cc4f6847313de210c0ab89e912d60c2c85a89f081230a9416380531fe61084034845f01c2024420e86c11ec2365404283e5220a08b417e40e18a5e014c7f9846507a6210c6c4840d0076222a048c2c7054a055c2b082e101c202441fe81390d3e442a070c2e105f201c4070852f07fa04e437b894e8843014c7f983ea883b14bc1fe81390de2) (ReplayFast.packedGroup 6 0x223a213c1cb003e04dc00e865306a6240c1a5857b0ad21af4213873505370a6c49d863b122d109e1a78fbf07de38720e5c01f03962544019889702a6178a20dca691249072e36a81370e7615a406385770c560d2c00f82430af61af4230924f0ff61fd43b3881f0836078c11684270c26461c61a8c611e9a18dc2fb86f30396086405187971e3619040654427924a0ac4456441b88c201c4461838313923f4437089248697031c09b85690aee24a41a5862b0e76106c1168071119250ea20dc957056222d21a5c0c7125224fc00f801d06a6240c48c91990c750a6e00f824309ba327421c854d0fe24324587829b069618ec47391c511a90d2e47191c511a108ee11d866e818f0bdc2bb8569083618b430783df003e04dc00783530a6e109c51e843923320d2c49d895712121b4441e80c6869715ec2b486bd0ae2179409b873b1f9e387400f824309ba216c2a6819f0fe2400c864834b120a254c49b891528aa13544f588ea86970d3c7df858903c617443ca8449011a3bbc0fd8f4e84871484292893e803f090c20d81370696252400f857b0ad21af439d82430aee15c431681ff0412109c41a92db1f9d0d2e17b8243889e135c4908949003e253409b857b0ad21af42bb89450c561cec8864137826e05644a4801f045e15ec2b486bd003a15dc2b8824305ee18b498084631f95090e09b81591292007c11780710af615a435e8577124218cc04f8e1682b3253411780710c2a18644a282f7124104de11785770ad204dc316824302b21cc41a588c302f90d2e2bb85690c5a106a1a2c5d106b908f638a895082b308bc2bb8569026e18b41218071003a08f4980834b0872118c0ac861512a224dc47592350dda0bb434287f082b314940ac8951126e23ac38a92350dda26a20acc3451276056447943458a4a13742a687f121921b4c9bc88e2847b04dc11785770ad218b40078243118605f41a283a482fb15ec2b486bd23323f4209bc243045e01c42bd85690d7a0074007857706a204dc919872d0c6608f40be91990d9d04de00e835312060bdc09b822f00e215dc2b4863308ce11ae1a7893b095e2492233c22f001e4d9429280710af615a435e801708ba15343f890c908ce261449586b50dce1b348d286e30dfe07dc694815b0101119e117807123324a7a09bc22f00e215ec2b486bd0aee245c1ae82f70c66243c04f81368487119c49f8957003a0bdc494824308d620a448c424384860072233c46712be24fc2908957045e01c400e85770ad218b44a9855108c248d43fa881f09b64c042318919233220b22a8c5770ad218b42af4467927e08bc03885770ad2119c31685510abf027c20d89288aa324fc2338953045e15dc2b4862d0a42255c00e8461246a1fd440f84db2602118c48c91510c6e1bcc051857e89b708bc2bb85690c5a15ec35e88c91c2e1b8433944678e1608bc038801d069e0d4c23387e10e5a24a448c809f249512be04f8d8c893b15647dc4483803a0ff62368242874b0ff41d2444f889e2522233c01d06a248cc4af4427803a0d3c1a9853724ad106e29b90e287fb08cc0be43f5a73601c21d2c6d502850dfe00e834f06a62dba0acc4d302b10bf631a855085ef007423382438ca63272106cb7d16ee0d5c5bc4143841a376c038c071257e01c4147814302a6090a0a1c071084e1cac0a9841b0e56050c19b91db05f9090e3958afb00661e12038c14300e20bf4038872b148e090c1d289a68487291c39582f706fe49e4121921886ff01c41fe42f78e5601c40aa82f715fe00cc51d42f782aa050c523872b09be491c3f8900323ca1c943f9876d05c2109c93c8af9148a2ccc3558bdb165a2b9c58d849d06fe2c5a038c07107ea050c523872b09be491c3f890030a924794392853505ee4e2409c855e87eb01c40a182f70e5615244d382952146265a038c14305ee01c421382a513550c7629290e68287050c213831d07ea054c4d543f5863a054c0a189a702860fd414a899687eb050c523831d0e562ad41d2d27913310c760a1872b063a0fd424186db238a18dc26d86cb095e056c1d246cb82b6258a26dc3f5063a120c36d88610e55120e241872b0f0a2bec18e83f509b601c418388c5163e152414b897d058e196611a873a89b7050c0ad89a689071f1c3c243f58e560fd43d88a3a8487090c57d43fd8eee2bd21fac3f50e561d94523815b00e2177c39543f582861cac4d3872313310e961fa899e863b109c18e41438286109c1568b32863b29241fe872a8287050c09484db0e560c9455a831d090e14d432c9011000a1b2a18ec72b0ed61c920a1c2a500e2050c0aa879f1475050e26d82a500e21eac39584df148e491c3f987c10fde40b43d680f1090604843e3814301462f6c3958a470a4a1b6c18e8549163e2cb49df823316e20f4c4be83a5162d1f1e019872a8f5b1cac52381550f591eae2138b01084e1cac3918b328f3f1cac3b2c03315fd136e26d807105321d923bbc29515fd1d961568afa89b7485c395803305262bea213c777084e136c4b186cb855a291226dc777084e1e7c392872b275a056c3558071148e473437387ab074220f426d90f9147e23c4a228a40884f291c213807102b61cac29286e70066269c00286cb253a2c6c03389bf0c2625f411e8b2c884f1cac29287770f3e1c942a483370616058421387648f63)) (q (ReplayFast.packedGroup 6 0xbde7a78e7309223cfa16bd47515de18b4301870284fb31f463d42578d5a069c32442439d6207c46ee40a181423b346e481f71dd9028612180a11f2d090e0f981f11c3108f676d81f11c1508ee25a823a839708bc0e5423b9552185c54841cb846610ea09bc1cb026e11042258c288397113422c8461183d04de61d84571841031e2598d48815702ac0638907018e02ac09b82ad10cd04de0a980c7015622240198136815709f4121823b05c204dc0e5823d01560bfc12b913d054a21e40a9889884af228409181531102137c12b86b712b1095e0b6816f072a0e841ac88f6815708f409b8243047605a40b782a504ae02ac26982d7128102ae05588b285af08f42be8c4f1101095e29282e1117908f609b82430afa08f43769279105e0bf46278938847b072c11e888702520bda11ec16d02de0cac11e41cb8afa05a42b5816f04ae05bc0b4813704860b5c11d82e1054e0c5c0e582f911dd0c5e86980ab8d5602aa17cc2f902de05b40948c17064a031c1f242f98a6a15f44a1427d827208ea121c243054a21f2121c57d0486313c2be81690ad605bc12bc6c50155090e09b80db01d224f48948954847715f40b4856b02de095c11d82a510fa03a436289c2847708ec09b827d0486054c09b823b05f20bf693c82a510f10be642f82ad11dd09f60b4816f05ae08f2121c27d110d08ee09b823b048651fc17f82f9113a0e44493852308ae173419088dc85f30bc43d74243a9321b94121895d105e0a9412b894101d2220217bc16d02de2a4a16bc2e7063a1aac8c7829b827202aa13ed279113108f615388ee826f08f409b42438dea526211ec0530afa05a42b5816f0d7e270a11dc32728fd08b634a873283970a9c4ac4137818e04dc47f415989c61d6a09bc2a7128d031e1a1822f00e205b40b781cb05aa08b42bc81690ad605640638137160a3ad40f4905f1e4108b617a82e911e9072e0af822f00e20cfc0e582f505d2252c47a815b02aa0c6418b887d113a257416b88dc839705a40b78ecd04a23d720acc15902da05bc16a822f00e205a40b58233114e05cc75f8e9904fa392c466415982da05bc16a822f00e205a475a81730466229a09bc0c7045e01c4174816d02de0b540b482c11871031e117807105d205b40b4816f1e3e0944753401f9e7201c200ec1f11d59005e17c8070801f003c26b801f069e355c211813702c1003e00f834f1aae007c2118569003a04dc063801f0ae21cec9b484e9001e03cc2f2847f12324fc44a9400f803e0d3c00785710ad2005c26884e9010203cc2f2847f1f863edc6c48c9d25b60e6c31b890f0476245200ec137003e0074454842302c202e400f8533003a04dc454842302c226f409193690982150c1a881510e3e0c9c1c04137826e08bc00f834f001e15dc2b88569002e355c9b4842302aa056443a84e9089e244c17b80810c5a179496d80691b1504de063801f069e355c0aa81370066213a09bc2ad018f255c00f8423129214949b484e9122e0d3c6ab887b0a6a504425180db018e24240aa889b00d217ba063c01f069e355c152887a803f007400f813702ba003c00b85310f7e02042b4857104861794063823d045a0a6c03481cb1b220d144ab429b826e007400f85310f7e0d7448b41cb818e08b4121823d08be01a40e5422d803e0574429887a8397031c00e801f026e057400780170a621efc040824300a615dc2b48d891aea119437e862b1b25031e00e801f026e057400780170a621efc04085690ae2090c2f280c700a615ec35e834f1f9e36547df8f9b0736245c48c885b05e605f61168070826f007c00e817d026e11b433b413782fa15a42bb81370c5505f6121817d039650320bec0c7066e090c399801f0df6014c2bd85690d7a00748f3817d0536245448b89190c260d7484a8f9505ce238a14dc01f0df6090c06383370e6605f41a790950536255c49f89530ba20d5c228849d1f610a6e063801f00a60d3c14d82e705fa184c8918f7906ae24ea17ec01f00a615ec2b486bd069e24dc11e90a6853723ac47990cd11cd05f62b4801f003a479c06380530af61af4494841b124a248c48785d11f1e0b9c84a88e4818f007c00e834f0aee15a4063890b127e08bc038829b0c6624a40be872f12a6232404f83f71c0a11a41ab89188537007c2bb85690df6120c316417d803e00741a9835102fa11b48f5417d818e242c117801f0aee15a431686fb119205f2063c0c70536090c00f822f0aee15a431686fb083608f4038801d05fa11ac1fb8469122d0bf600f85490d6a03140ab88928537031c33689088487120c00f40c7803e00741fe80c7003e014c2b4800f0aee04dc47d862b048504de1bf801e818f0f7c00f80530ad2003c2bb80c70c56072c09b8243845e0e920e5c01f003a0d4c2348ff70442327209bc90911fa23e48668904818f007c00e87c308da327431b80c7026e1cbc48488fd121a23e48e190bb109904de063801d003e11b41ef857b0ad21af41a785771f7e3f241f38fd10c6608bc8d640c788ea007e00e8353026e007c06381cb1216242447e88fb0d6a18ec47c8903026e072c485890911fa1ad406388fb0af615a435e85770c561cec88689048397466400f80c70696072c26b8463003a194c64e843905fa1fc486487c906a6240c12184270dfe13ec37383f10536246a231c9250066) (ReplayFast.packedGroup 6 0x3d1a33fc1ed03d6384200ec8cb003a07ac33f47319c2a3e4c0f88ee88e5f366c6cb81e51b3919fe0f28dc087030e0433f46ef83da386200ec01d1bb11a1e3778686850b079c14243dd83ce0f7211dc343047501b60d4806c8e5b0d0c0a140c7818e0822259c4b3041101c605980708e57188c104449f864251fc1e582d9093e09141fe472582de1a841fe41dba8fe076a34bc5a30b3a1a5a391c68d02851c560ae82350e291c7e02e80208e2b057c19246fb827e1a3428446db996e32e437e8cb28b0f144c28886db0b0e336a379cd751b2a1bf46c946eb82ba32aa371ccd104a6328a36dcd0b1a12147236ac4b911c11b4e9ee86228da32e0c5bf803314b11b3e80f83258a020c92366c1ad21a90a6e14d89c2823351f440881188d973d0c6eb83ef1e791af608180d68d6b09041538a328d5b108c3944657930a115c2208c368c3f2adc14a8ad28bb316dc268455d8d4a4fda142c02f050910ae2a1842a850b023414287550ea61e0c8278d470aba0732203c407203515461e3847c890304e458143378db60a3212fc309066a3ebc769825f1ec50c66213807685c3115c22c855e858b014c5458241179908ee8a2823b0483090415382c5051e2dca120c2410bb10b26136863a848312041648337058a0b841538c650f460c6412a824089030b148b4831985460a9c57842c586320b24090830305c21bb429282c486330a9c18c441d856e2a2218cc053051e2dac1648337054a0a8c50b8ae9083a014c62d83190483014c39a82e102721e8c12082531606441c44a8e94883b014c1518ae9054a285c147916916d50c6635593ad06310b2630f848105920cdc35642c98902005c20e85d9066e014c17087350cae1b0418c82a718b2316c624830b0aa23ebc12982c91ecd195e09e81390cae42dc581441d8902187c19b805322da120430f82e1083a005c8828337072200cc460838318c9187e14780530c3e0a9c5b5461f89020a3c00b861f00662dca30fc03307060e445ad44818c3e1ad401984810bb20a3c8b48b3a8d6b0a8c30f80331585120630f848105c2187c15385d9176a4bfc86993af17491ab602990a28afb35ec2d0857c8d3f00cc5d2468580662ed230fc053054e2ea22ecc141066e014c0b045858b0a16bc0d585d88aef168c2bc45538b1a187a1eac40f081a168c1ea85788a5319cc6e8855289fb379c6d882611c39124e0ea8096888742fc24943a1874225d443f815513bd0fce7f086bb28810e861d0855f02be1a121d0c14108860e845108a1f045e0bd450e9279052a511c35b89cd13761fbc82486eb1af90e8650f83a10a520fcc4ef84fd12ea0c2c17886bb1fde42a227ec6ad02ae157a1f9ca1f0d3e15da1d0c70b0742157c2bb815d143e28344ef84e7143a1ccc0ab897513f20c2c1f992d11fe6211c4248a0513da1f5c85780a716d213f40a343a18742283435a815315351ad60198c4c87430e8435643e198be00cc55443a182b60e845fb82a718bd0e860a9815b0d6a4eb4355854907420f8415390d3154d0e869d686ab0dce511497883a08d6b152417582f102a62e041f0839114e91ab650f86850d3f08bc17a913d14391a1643f89de87c32f3c1f08bf483c7078c93144b183c641c21d2c1e30749031e0f180c685af078c16b4071896201c233cc1e3251d19de9438070845f08bc038466f83c6467a336c1e32135195e0f19154831f078c0c741db83b601c2268c4d100e119560f18fda8ca73c74038409383c6024a325c1e321fd018e0f1806287f7078c1fd443b83c610ea324c1e32579191e0f194868c83078c84e44b383c612ca31ac1e322e118ce0f190388c5b078c8cd462983c643d2304c1e30c11189e59f80708c47078c8d04619a30201c2306cb6700e1182e0f193fa8c0f078c93f450f8a1e01c22f7c1e3258d17a60f192708bcb078c81e409583c602522f1c1e3102517263118070840f081c038417782ee01c22c0c1e320b508261048070840b081403841fb83f601c20ffc1ff00e1075e0eb807083fb07f403841d583aa01c20bdc1e302f508c611880708aff189c038457d83c618ca0f0c1e303c115ee31480708af3078c31641d983b201c22bbc15f0abf315450a815b0abd15c623590468ad33fac038455f97da0a9c62a45518a521aec18586e70f4915360ae873a8a770acc60a45219aea35840f58d2a89f71b847c5400f801e14ea271c00f0b91137e007864a89b7003c48044d7801e183226ac00f0c0d076e00781da89a3003c75044b5801e22ea257c00f1155127600786568907003c42e40fd801e03f223ac00f165511b6007911c88d7003c9d14467801e20da098c00f0261118e0078654889f003c8674427801e44ba211c00f21c11086007904c8837003c80343cb801e0f2a096c00f02590ff600785808043003c01042018ef208040f4842087e31b9c36443a58ad6518a1cacd190342346a1c0c3811dc607947a3438183e607b4756437f835236ca1aec1af03523a6211ec679047a07cc0fb8dbe86b3191c0d78d5886a724cc55f8b7285230a441558b4a83a7074c0384351842a050a1a7c34f0f0e3b0a1a7c26304ce3b7a099c00f0a6e04ca1a5c3930bd10d1617a82ef15a90cfe39b8b028657167c81143258c1632c4569431d8e763fd218cc0530d3d0c5e128826b1bc90bf609c84fe85f3387470384911b61))) (q (q (ReplayFast.packedGroup 6 0x27c22b8dbe84ab12845e841ab9dce3a8c0d58d5084a722dc567424989fa07bc7e88f6504c23a4a106cf231ce609847a7420b83c608c411b86510c5250e41488651046208dc314943903c608d430f41e38546078a0f4c5350cf1078e0f18153046a08dc19241e3846a1ad20e7ca29052a28ca0e5c1a90366350a0a8d24902860d0c92481e9039636cc10d89f7039e050c2fa82191b2e023c54482b703a21e6c3d38fe91b7e078c100414b82a2052c35e41cb839e1cb40f481430b5e06a402985f50396365c110821d084a27dc6dd866304f6414c3c887a70c7e1c2c39a8200839716bc0d485f50395073e0a180530e5a196410041cb811e40cc3c58583083a07420e3c7910fda1e2c3db839b0fb6185c2c24189900e1edc04f87da81db3f443708fcc81bf0bd4568408585e20b8c4e84025804a0d0c01285150a26122c24684c5098e0cf404282db05b2083c1458248810b140c28a8025045e072c013813f0c161efa012c5150a06071c029813f097200940de81130109009601e84870972415401280ed031214442818413130a06040b4848d08f2138c28880ed0a06121c25c9055082600944c28181031211e40b484c3086e086c10a80de838f03b401284870a22140c25c9055082626140c4847f0301062624385110a06104c4c281810d2a05220c0c4f9191232341f38c8a81db060428a850301da04fa0c0c20b096e06042708ca504da344a0c0c053004a121c25c90550a22130c281867b0d1a1a3c217840d0cad009624384b920aa00940c084b70312071c0128181068612dc24384b920aa138434e41c7830223a20c4c68d0d39060601280ed8c16081a06fc5150a220602012c1690916121c24684c5098e009406f803d01da4fdc12481390226062410782cf0515062628a85130a2231a413f821d0303025c38f40df91d2037c012848709724154245848d098a131c102913911be0924013828b03de06d46448c790c66124464740df804a121c25c905501be45cc3a540df890e12e482a8511091a140c01e80ed022605742098c8d18e2030c68188b11a2100960128cd101be081437182550bd2343a06fc02519a2140c28a8cdd01be009c09f81fb0bd209543eb40df99ba334464684870972415467e85110a06104c28a85130986071c3df82bd05ba08bc10683391a2233c4383821d09f210c46818b8917260e5c2228d090d222e5a012c5110a06121c25c9055082614542898025036a083c01380df05ba1efc0c0947d0312073c66b824f1999073e0da947d041e009c01883ef039e154c6654189890e12e482a81888303083c01381b511d2037e1028647258a07bc3d2402581be04e412980df0a22140c24384b920aa104c28a851304f207ec01382dd030200940c4cc89190a320c3d682bd171d06060be947c804b144c28a81fb05ba009c26284c705121444281848709724154209802503021f5466b4181898a131c144803107de073c3d08b5c804b144c28a81fb05ba121c25c9055004e122404687b10db606043d78189004a140c28a81fb004e12e41cd8399039e161c66c8ce1037e1a4c400427981be131426382890a22140c24384b920aa104c3ef87e10bd209e41ad81f70aa70954671435b890e12e482a8c890f5a2d741ab8b5484a7037c2888503090e12e482a8413037a191c8a181bd04a651f424384b920aa145428981fb004e0b74244835b06ae154c0e78c830f5a0af45cd4553a8fa121c25c905513361f0a0e7c08d20821d4c3ac904f0e8e073c2a982bd0dfa334a129d47d090e12e482a8cd713361f1a06fc5030a2a1e8c2888503090e12e482a841301be081447440df8daa131426382890c6a037c14982530fc6320a129c25304f2326a3f1c487097241546668c6b199e0fbc1cd89e681bf121c25c90550fc61f9c06f825321d633323f3c4870972415464f8ca118ce0fbc1cd8b508fc7121c25c9055191231e406f90ea8fc3332c0fb8c828fbf32cc0fb8c7e8fbb17bc10347bf8f7e33740f78c848faf323c0fb8d0e8f97099c68944b9897249843e547cd869249aa3e5c4b90f0305f48214181830231ca244c48919ae1e046424489898a131c14487cb0dfa1f542448c830f9a31fa3eacccd196a1f3615e827916791f2e67f8489191d1f1e26284c7051233fc6668cb519f21bf413c86e116e51f0e66b8ce319b6321465983ef0dc206a457047bf83da07ac646448980620fbc2448ba28caf195c68347b18f5a0fbc3d7ccff0dfa335a3d6cc850dfa323a3c0c58d07de1e023d5c09700411e9663c8c8f04c2320a25cc487091a1e9401e80ed02261e9401e84c309720f1c0df8e9c8f4b1454261850309721e941e38635040a04fa3d2c5150a061e8e8a1813e8f2b1444281840c83cb1e5475481f103c900164c88ae9000a28ca3cfc22f046e0fe23cac8c703d607923c3c78703ce07ac73347879ce207c473141e5918e37540f28dba8f0b32b4657851c8a73464c29c81f11dde1b84773477990de03544e142439e5e090c0f581e51b891dde2258a8685ef3d1417b86568edb3b446fe81f11edd1cc633586690e611ac642281af0366346435881f71a99034e24680d30ee11dae1c680b708611d9630185788eb706a477f471f898e130c246871e8ceb19d43ad81ed03e63aaa3adcf4303ca3b6a3aace0b03d63d0a397c9c50e5d19fe33f8dd903ee) (ReplayFast.packedGroup 6 0x101a0d9c56f2111028600b80a08313373c0fb8f1a8273005c001808101db3d340fb8dde810307ac3774017868604e400b405387363d2200bc0171512082404081fd048a08140298e731a8239bc74986cd1b61014e1228205010209a46e48d5100a602f47154053840a02041228b0309fe1a84120805302a608640e28324804b364c7dd8fcd1c323c6c0768188802f009400b413d83663f32040d143048a120410682010d4204e4029801702a61a6c009800b01021b0427493c480a708bc0298161027a250c360420da2860bda100c0c7048a450c0fe82010e060d0c10682fc861f054c44142f7848a0bf20fec02503f90b7e2cf8764859b01a418a41ed90e61d540fb81ed1bad00960638024812b331404a41898b1206220e5cd4b035e072a165c7710af90b167058e090cca383213cc5050a6e331a130c26117e109d613a866b0cd23ba213acedb0cca3b72129c5cd09ee114a124c17d018e427a120c139048213fc83d8241160509161a3805300b509061a3805328c108ee213872881e703dca4440cd8a6e104a02dc0c70e7500961a18139027a016c01280cd01e60836259872a81e70d0c2708139004a13fa066ca89025212ec285850d26621e14653827904ea3452012c0cd00b60fe41a1813d151204a409c80530aee168c3ee863524c2009437c83d50caa205c23e84ad061d033602d8343027a2a240948547019a15dc0128d7a819b016c09c833f0da613fa02dc0f3067e016c1a18a89041a51da02dc05b06862a2409c8053019903ce079820d06862a2409c8053064e0c74066c23b05960332079c34300b6054c079825307c903ce0298343041a2a2402d8327063a08c40da815324c2492431a813d027208ac0a680b904824f8c02987371512128c1f28709263e13241e3847d059a03cc17b8fc503de383a120c6cf07c908361a18a89025204e410f82150442090412293c1067e016c0a582490419016e93092490c6a0d0c09e813900a6016a122c215067e080211dc7370401016e11d816100b60b32120c3431512087c10a81290dee0b7c122824102a60f92120c21506862a2410f81290dee0b7c3528575091615bc09e80530476205c9c4866084770d0c11d82c50e0a09041538a8e84770fe411d834300a6027c19b433f8686138219bc73b1c3106261cd85af0312176a187c54102c10b5e36e85c509963252145c467066d09e62cf866d05ae1b12118c0c70849082e79881e71be907960f288c683d337fc6fd86651bf905ee27193cb00410336029833e818f08d411881e30bde033411a823103c607a421d80c7046a08c40f182790c8e08dc0f4817b0d2a1a4c2f28d57041e08441ad917324b20a2c17783451ec222420bdc27903d208d411881e302ba085421d81dd04161a5c0bd4279846a08c40f180c704f20c3c323943c861f07a40f18235087608c213cc1e9046e03340b08253820609e20f4c25303d208c40638cba84c300cc53c4253846208dc17a82e905de0e645c241e984a608d411881e3018e0e6434a88730bca103c331817b0c664964932864703d2159c187800b197e098412584188733078c0638231046a03343238321284631a2129c235046e08c40f186950d22094a164c32927d9094e2f292590cfe0f14129427f958a0a9c832425385ea0bbc1a28bfb0bae2f12105c231046e1cd489d94510c11078e38a80c704620b24063821304161a3c344827f041e078c118839904a60e5c05f8e4303e238aa1ccc37f1f11082e13f820a86bb030405f8d2703e6346213fc20f03c6031c11886950d1a1a4411e8253108a0d740d481af1d3e07dc13f41e38462031c0f1868d07321a3c1778df7075e3e221ccc21325c5078e0638231046e050c0b682150422084c0508695047a078c9528433086a0584282851907b60e34227813e83c7031c118814301421a44107821302da08dc11a8439073205840f1853708221bec1eb8113021e113c358805d051e0a9c26493911575078e06381430422084c1cc82310d0e078c1f3841d0eee2a2a20ec30b0606029c1838b93183e308ca288b5687cf031c0a182130732115c2208a9523e630f21ccc12322de03321cbce131b9206946e7437f9dc207c4707435ba846417218cc7790be50c3e7ca8f7d1bea1cf479842cf818e08c4164c72325c50aae3428a66852305b40ef831885173e5c7c88f7f1e0a49a46ba427d82d60c3c23640df85de037a13cc211042640c2130c261018635a2130c0c307d235cc69d849113090956109814284a708dc11a8acf089611741298acb0d662b1a105c0c7014208c20f1c76d03c607dc0f98dba83c71a0475f41738e6a0282066c237046a03320a8c3272551033606682a3054e0a3c55d40cd8522187a063c27900be08dc0f1820b00a608c411a8325018e2b3c0a98a2d0942094c564809f019a1d8c3fa88f0818f08d411b8231064a09e48a181e30416014c0b982ab018e1a4c0a98bef04c20952063c2ab046205cc13c8235046e0c9409c914303c6082c0a9828b041e0b241ef809f04fa37046d586e904da371c06381511b850b26029825485170aac0b9805304fe027c12acbef04aa29da13fc37f1b8109e611b82790a0209e4155823703c6082c14880fb00a62fbc0a991fd027229dc5f39009094222345e882c9161109e611b81e300a608d4567832502a628b40198ad284c3)) (q (ReplayFast.packedGroup 6 0x622012c02504661f72012c349045e4924001863524c202040124017802e0252397c0170ee51cb600b8972863f005c18f472b802e1ff2391c0170e5d090e00b82428e0f005c3c341ed802e07b20a8c01702a114e600b85388e0b005c49a4319802e0c62105c017041505ce00b81728e07005ca1e46fd802e4172164c01705911bee00b8980803b005c00e46f3802e1bca343c0170d0d127e00b849e8df3005c39846f7802e26321c0c017070119d600b86748ddf005c39146e9802e4b92329c0170ca5148600b85208dc7005c5914351802e0d4211ec0170479003e00b800e869f005c1a746db802e2c7236ac01727d919de00b867683cb005c0f246d3802e236226dc01709b5076e00b81da8d9f005c66246cd802e2112362c01718a11ad600b8b048d67005c49746b1802e215223ac01708e91a7600b8f848d2f005c8ca4693802e5262348c01728451a3600b8c0e8d0b005ca3f4159802e0562287c0170a1d1a0600b8cf48cff005c96f467b802e36da33cc01725c1199e00b91ee8cb3005c9544657802e409a210c0170841194600b8dca8c8f005c74c4643802e321a31fc017190918ce00b8dee8c53005c77e461f802e37d2304c0171e0517ee00b8ef68beb005c7be45f3802e37aa2f7c0171c75179600b8f688baf005c7bf45cd802e35a22d6c0171e4d163600b8f528b17005c77c4587802e3dd22c2c0171c7915f600b8f7a8aef005c6b84561802e3e322a9c0171be5140600b8f9889fb005c78044fb802e3ad227cc0171ccd13de00b8ecc89c3005c76444c5802e3a9a25dc0171b7112de00b8ec08287005c0a144b3802e3512256c0171b59128e00b8e708943005c73f4491802e3782244c0171ea9120600b8cd888ff005c7b54479802e33aa23bc0171d11117600b8d3a88a7005c6b1444b802e3a02223c01718d910ee00b8ce6884b005c637413f802e04fa16dc01705b50b6600b82d8883b005c6b34419802e3e0220bc0171ad90fa600b8f8e87cf005c6b943d5802e3b2a1d7c0171df50e6600b8dec871f005c68f435b802e3b0a1a3c0171d050d1600b8e2c8687005c77a433f802e354a19ec0171c7d0cde00b8d9c85bb005c16e42d5802e0b5217ec0171e510bde00b8ef085d3005c79542d1802e374a145c0171e6509fe00b8d5c84df005c6994265802e37da12ec0171f11096600b8d7484ab005c7cd4249802e390a122c0171ee5090617a82e9175508e67d581f71c0108b61578297136908361eb941c8413005c634420584fe2c2a001c0170005071e00b92e28383049c8a64163802e058c12e8e7c82c7058c73482591d6d058e1378e76827b353c333908c80b30e3c26780590b89044600b826904ca3b0a076c58b034a421a036c0170b5a4b92012c233045e009410780ec804b08bc012856103ee04f46c94025845e01b408881f70c660092088ce071c32384c6958dcf0b1a0e6c01580490b5e1d32036c22f022207dc7038e131a56373c02481c700da0cf470041119b26009408585e91d250416197828a8107012c442402d802e372c0f78ef08003005c17b801700023e4c0418017020a37c40168eff00023e4c05f80bd1f0635bc08881fb037a07047c5821f0eb6005c0008f9303823e2c2d78f2d0072012c0c3878b0b06496c15b8f21188e4f44742826d1f29044600b800106a23e4a082c01700023e4c11881051ade06f41a84105802e37c40008f93017a020e1108e40805b005c000821b1f25000600b802d1ade00047c180c31be100be085808a805b00b4082802e805b005c041802f1be200b40fd8163043a3cb47b785f7011a073410c87971dfe1d0c98a402d802e37c40008f83017e3902000c017005e00040fd802d1ade04160de8110805b005c0008df104260832000c017010600bc7968001037a06fc0da8d6f1f163bfc11c804904124c643c787910e9e1fb40168f790b120e6c2ed928d09f63a142f48f94805b49840174001802e0bf42fb82311be202340e687970f321d0c3ab822d1ade00043c6801705fa08141168d6f0bee08c46f8808d039a1e6c3d385590d2a041423d8f8b082e16ac321870b0e71000600b8083000200b4018930b1d0a3de477f83b50bf508b600b82311be2082477f8219041b02f47204209802e020c431808d1be1020e00b80831c8237c405f8f83018e005c0cf820d010600bc01c81690c6e08b4028824111460822120c15d00e6202a116c01700fe106c0ae92d904f204fa106c017010639041688d6e8107005c0418d6f0432069c77f411185fa08c2041c219002e37c4017820d033e0bf411881fb1e5a02347c180390fca013404184f10726337466f93110f2e1ee43ad8f8b07763de401883e906be16447ca811124ce0922106c219002e00bc0cf804d0072020c1de82098eb63e2a0b1c0170b62058a017c017005d058e10c8efe81174c643c7874f0bee0124037844708be0062017c255002e39046f8820d048a11dc00b81431d8e3e2c01781a5041100be00b8143041e005c1208f79069a3b1c6f8802f0116058c31b8eff00964c3c3c5873f019e0bf47758f59211e1a6c8e2822d04090bf600b82f786923e5a168c0bd1be1090600b8df10482091605e8d6e8483005c76383b504d23bac24d8e84841b005c7208df1017e3e0a104c20f1dfd081600b8f968403005c17886bb1f0d07f63c982d105a6) (q (ReplayFast.packedGroup 6 0x941b981390e56084c1b88539021504e61b980250272126c1c081ed0731126e09c83730493084c1b8810b03db15641324139818602f409c83730426042c2ac82488273030c012837303da156409c4373804a0dcc9308142870300041188143036a00b40df84390596030c11086330aa61a742d34373818e08c401280010006083c10a821306e2042c1b98381017a154c328839d0cca18cc0df83b3097609a413584ad0936187a1cec19f01061c2c39c4381804a49843434373804a00041c781f524c212ca1b8c2cb071e02fc13742cb8182030c19b410b9a7a13b42c2408b818e188a032c0010d3a085433a866b0701018e2a981f509c100960458063090e031c2d083f90bf215e4202840906ca0dc42ff810b0a8a0b2c09a8581015a1bdc03280248217031c1fc840500c620dc39988428117031c42e4063818e1684255905506f20dcc011803f080a10242008765004900be22f8d3d09da117c2c24025815a19fc37b839d00c612c400e802504863b940cf802f0946022c08587070959128e17b81e70ca1022e0458269094500be27c84c5005e191a316ccc70a1b15640e344ed818202f41cc44ab8b42031c1d0840909da1d9425544ed8a26143428d86548957031c1d0800309561f9c36944ab86d2049c09281290cda0e94841873b09da12ac31686da8da749843698770878f0f1c056485d8b421d92238c471015915f6332857709fa49a42be441fa116107a42dc70b08e51a2e345873890af4b5c39948558092214e2d781a5252d213e39d884d82ba0c92425c459089a2b7a424c5770afa0e6c2b04847867e162c1cd86288e5f0f1439780ac908b1dcc1768754907f0e6c0564481890e42aa013c02719de0aec240483d8666084c10a90bc80eb01d40564839840e103a1c2c385015920de39c80028c2b50e423944b9897215fa179c61505e520d627680ac906740ec056482d8afe1cca0c0c1a11e15016e1f58180800b001402d4261800a0982079c00501e5037e00280de82e700140b946d1800a1b42192c00506491536002854c863b001418e425f800a097a184c005061108160028204905700145934829800a2cba1f2c00507c9209e00288d29027001441542c3800a0b0a408c0052289203e0028d3690170014460443d800a10f2403c00528c120160028f609003001489d47fd800a4c723f3c005266108c600282308fc700145a647e1800a2f223efc00517a11f760028b408faf00145e647d5800a2f723e3c00517ad1f0e0028be08f7f00144ec47b1800a2b2a3d7c00514dd1eb60028b428f4f00145ec47a5800a2f9a39dc0050e751e8e0028bde8f4300145f8479f800a2fea3cdc00517a51e660028a2c8f1b00145694787800a2b523c2c00515ad1de600289d68eef00144f04773800a278a3b6c00513b91d6e00289828eb300145c14757800a2af23aac00513811d4e0028b7e8e6700143994739800a1ce23a6c00517fd1d2e0028a768e8f00145394737800a29d239ac00514991cc60028a788dd7001453d4697800a25a219ac005066918ee0028bfc8bbf00145a54565800a2fd229dc00517dd12e693081e288e7001439a43eb890e12e482a43cd800a2c4a1d0c0c707f10bce179800087230f14056407d80fa02b21c1c3d3048b482c056423588be4fc2056c3eb015a091411a83eb02ba1a5c0a98a5b1502137454182e7070629fc1e693ac8707057434b824502a62a0426e823514b60fac1738472848b09141c183910d2e00cc60a4391870609141d043838e2a1a5c01983eb07061c5434b85df18350e0e38a8697046a00cc5c6423587d60a9c11a8731150108d611a83eb054e159434b863b07060e4460343a182ba0e841568c14846b0fac11a824502ba14ec1d04235846a510c39b456587d61bac2b2463b87d60a9c60d4565848a08d41fa8c18848b0fac14783eb048a18ec52781530ac918ee1f5828f0c7609144d8815d0d2e00cc5a9463b87d6091431d829916a518ee15983ea848b09143a38697046a18ec5428033183918ee122823507d6054c31d4747848a08d439bc15d13e60ab460e424587d60a9c122874b15010916122815d0e6d0916002866307d61cec8828b8d0e8e0c0c19782448e970c4410c89b88e8f0fac60d82e717191cf617380028e6f02b41f542358e6e0fac11a8b8d05c61cc47ad8a808e6f0a9c1f5423587d60a9c1f582350d2e057405642358e622a041f58391046a301c60d8c1505e214f2398c3eb02a602b21f5c0050e62054c1f54731800a29ac398869700662f0a1f5c3eb13a91cc60028bc302ba0ab44ea46eb854e08d611a82a315b91a5e0028bbf054e304a31dc2a513e5188e002873b0005159615289b08a73156412c45218d362c0a1cbc2671fc9058600281608693048c26a40af815e07548004273a4fa4d2a11cc2f1286908de0028caa8467001411986eb157108ce11b8233145108de0a9800512fe2ada119c033157507de002830b0e6a07dc632822f85e2000a0fbc03306160a9c62d415f8a3204fa0adc0e701c601c427193cb089d055631d8273161100161a4800503ed00962b28e78800b057c11b822f0472180c012864b0c4614e40aa815b0f3e00941178233041e00141cb869703e23a8c0d48ee6847300940e3822e83ef08bc01280a0831331641c88aac812b1484695820303ee364a040c23904f6) (ReplayFast.packedGroup 6 0xcf20f7c593094d02be1eb80ae83db063c0a98828831f063c2af81ed03dd07d61c2843083db07d40c781ec83eb063c0fa43418dda0d021aec35d003100960128798819f033c3b643638a8212021afc60504c9083629b820c8307140c0c1434d872611f21a3c39306f10d161c9837486870e4c2f640ad879202b219fc3c101590cf61e180ac866f0dac05642fb876602b217bc3b501590ba61b280ac85a30da405642cb876e02b2160c3ad015909fe1d580ac84f30ea4056407b80f602b213ac5dd015909be1b380ac84d70db40564269877e02b2130c3bb015909661de80ac849f0ec40564249877202b2039c073015901e603c80ac841713a405641fd871202b20fcc387015907d639d822e831f05740c741ef8e6e00cc2b241ed87c2157a0f5c38b22d5079e08984208363074c16e41ab849e3ae209cc1391b1103860d58711036203820f2c6630e75074623780ac838b380417d8e48837706ec69080bf1a6906ee06080c31b3d06967228df9017a35da0c7c883105104460888e6b04c6112a0c3c275034a3c343328f0e830714441f5840a82e30c846de4167880a5272076c3c501da02b20b2c37f04b904e67e1839b1f6d03b600c813901da07ac6af4139883238240f58f40825f0b9400c40ed9c06349470483c5107d037623480ac819f286417389ca81330fe4050408989e202b2043c6d105d6020e130879e80df1d5c3ad87b10f3212143c240638b6e16cc21a402d82520b72012ca3505ce28aa00cc0630032180c063802d0462083c32581c4803300640418025005a02f439140258032018c0418025005a084c10c8221043a090c0f28231013e067c03781e7094616b498c878b0f6e09ac254820b04a2123c195867a80df067c04c8e970fd612dc2628647069a17dc02485b126321e2c2c1873f03a2033c15b82c109f601bc3f48699049501be2c8869b07a9006604383370432021c19b80250be600b425d80830fd6194402481a3003218cc1cd82210aa64c643c787910e9e1fb403782ad01d90066041802d097619440d1804900c6021c19b821305a200942f9863f0c86031c2cb82210aa616c42fb81870f16160c10e826b04d2094430f84ad09221e4c92e82b70cb210548e281d10112006433c83f90caa20dc38b812f08ca0dda00cc1a30c5e110422c8018810f00942f9802d0976018c0638083014613b404380ad073618cc77285970c7e190c135826904a202ac30f84ad09221e4c350925d0642037411585fd0b660ff206ec1fd2659021e0638231033e020c02380250be600b425d859500c61fac1c980870b2e06ec32880dd06be0d841ef848f0c0e09ac361861e81bb1ed43de87890ea224740c140878462067c0418047004a17cc01684bb0b2a1fac31980870f6a1eec3de878910121d443fc806f0ca2086c2a985ab055a176a043c0630106009401680c70be612ec319826b0c3e167c27680a30fb60f7ca008eaf031e18043164063810600b40a18063047a084c1654063805a020c0318143017a084c343406382720094016800101ba031c04181650006059c1c984bb02860004118819f03760854109865100c61a1c1ce80872631059e0638165005a050c0128871042a084c13c4165805a09240a14139805a050c09c8249004a00b404180010286031c0b24139805a020c012800101ba04e40a141658006083c13f4139841e096206ec5f303ea12da016c025005a037434786890e5d03760b8802d0c1e03740fc879d0f66020c09c86510092059401285f300560d342d18231033e06fc31986fb0ff20e6c2d7858907be1e2c3c787911d5e1edc3a787ed0be22104037928d0bb61fa429386af092d03760418139005a07b431a802503de211c012806b0132059c06e833d05d2088410e88490bee4c643c5858303a20adc382860b0bc60d1c13683e882cf009404c839b0ff2059c2f7878b0b5a088410e8583109217942fb81d1056e0b042c6860b0bc6128413685f483df08c40cf809f013207bc2c583450c5216241108213043a1f6c27e82f70bf61ed43dd85ab0bee413c40481d10bb60adc16086e10686178c30441ef8462067c02481ef067a08842b093190f1e1d3c946860b068d07be0248231033e027c3fc88150f1e1d3c946860b094107b605e8082805b04e40418001005a18d406381ef000609bc041802503da00b213fc1ed04df08c410a821304b2154c19b86330ca219941ce42598426037405e9269068907be0128635005a04e404182130492037405e809f0bde20541a241ed8be6059e05e82130bdd037605e8213067900b631a80250002059c09c802d010649a406e41678be607bc2d64139836a08c206ec2e903de18ca041c38f010609fc04686f70e5600942e68231013e067c0df81b5082e0cfc2d780dd04de088410e8577083a17dc13d90530f16160c3db81d1056e04e437140dd81061bdc11881bf082e06d419f85af004a17342c4819f071e027c13f808d02ce1cac1a680312066012c3c587b70e7e0d8c30580dc8273182c2f1845d20d60f9a041c38f084a111c04182130c0609bc09c8641046202fc0df8d3d096609ac134825107ce11740fe8452827308c404180250e5e1a3c10782030389037606e845c81070e3c0128001041e0cfc12c81390e5e105c118819f042a084c2be857704de020c2ac885a827307d431a84b2804b))))) (q (q (q (ReplayFast.packedGroup 6 0xf401b820f02fa02bc00140d7802e02c40b7869501ad05be10a92a481af055c0b780168163055c06b8017016a02ac05880fd007a1bbc0b7c09d0e71035e05a81030246199c06b814d823203ae0cd86b4802f02d40a68157002e02d4080815301d6031c09b847b1c1e395c05e8d890297031c01b807f037a05f4040c3f90479005e05a810301a2131c0918547002e05bc0ab814d010203f401e86bd0296199c16985670506031c41e87388507074c063876501410206106824d0381005e07580b50982055c26384cb099a040c0c98003033614dc0918547018e083c10a8727010203f401f803d006e005c0be83ab023202be12b82aa802f005c050840d0c921542040c547041a02bc0ee811927f20b94176876501021f8a0cdc19b051109de2d0857884eb34f408581a504cf0aec4d7425f829a02d2125c44d08c22d7a0fcc44d08c2280a0f7c213044205f4121801d0cd219fa0d9c06b0555060e09b847b1a7902d605a80eb82ae001205ac123206204ec05a8009001600f40d9818301d6031c04c81d2832337246a880c31dc103ae0d9813b024640c40ab80b50012002c01e8037030603ac0a181c705aa199c195827701720b3c110821908f604dc0c8413982720e420c1c54703f2000c0c181ef0a3a092c2ba90f283f3046490d81ef04261ad20f7c1190426066e0cd8630836702d401b803d007e055c075903102a6048c10981b28307046448881828367050c0e3857b0afe0f7c0c980b9043206cc00786668367000c0c781c7023206cc2a5834d03de0aec7008ed31af23c240d1828483df3cfc7598d611de6068c22441b3823211342308a03186e49d461f40b5a06206cc08c8193042602d416a41b38366084c0c980b50d6906ce0c981b304263cec15e80b51ec506ce10982b90576064c79180b581aa02d20c9c16f02da1a1408c86b50326066e15d82b91e45064e0b7816d0d0a046431886b48307335415c8cf282ef063c1708461123d041e1d5811881d7048c07280eb015612d202cce39017a378a022c065008a12e4022849905d205dc07480e5090e01940c187fd0e761ccc0ab86d9026a0d8c38c86f50e363fb402c834305060f9202cc059020e0b5c1f241078b82065c0834183808a0ba40bb818f08be3f24133825c808b05dc0758533091e019405583df0a5a46bc87d846b041601140c18193195219340c7873b08be3f0c7888e0f1f6e17542e793050062163a0c9c56f0326066c8338318830714cc0bb90fb041614b4032856d0ac616e42d9818283233f247888d891f8e07bc77041838d12201c0c785790686117c10381ff03861c320bbc1b300cb4634207817700ca16cc2db86c704be09d4063818f038605f400c8387088a0d3a0bbc06504be02ac13a856324c2060c0bb8347275a142446783e50dd2142c1eb849908ce499a032c06524c2097c0bb81830ac614dc28484110dd2142c1eb8351032216fc2dd85bd03f212641dc912527de0f920fcc0ab2586133c26b81b5821e05820c8c06504be060c93081770a6e1424208850b07ae1ba42b180ab036a06f4654838f03f20d1c9d6819086a314dc930841107ae142c28486e904be05dc0c180c70ac602ac39d873301be1b641a881b503f10d46063865b0e65064636e83e481bf20d4273834680cb031c2b780650e7613fc1de8dbd27ee44140b985070ad1019612f8191078201941a88ca880cb031c0c7856f0ac602ac96187330db2019472a80de878305f412f41918ade064418c425f818e08c42079043028614242b780ab119e1ba4288850b07ae00fc1088213042a083c0e984d527ee46341e08ca903f21b7436c873304bd0f0601f83430596499c17490c483f300fc2b185c500b207e42358346877f1ccc11f43bd8ade158c581907f17c50eee7298e4f0cca39421dcc08909d60d1a1c0c1150226113c0778380876f04541c0844e876b0e1406e811d04423cda194c32902310ece41a838506c90ec61fa8118875b00dc91243ab864e19da1d4c1d302310e76109814281b3156c06c8834872712342888515092600821c0c0f9070106ee68e80bf1a6106960dd81a4871f07e4056413988be04e21c3c2f505de1e8a1bac2b706fd021608c808505d61dca1b9c4c109960cfa1b6c11d06d30e14910436785fe0aec36a811885570b8c175878685130b5408c415f8a0a057a11fc1d1106506de1c280dd047d04660db82a5023106de08c82ad0eb104761e981f482330e3c08c815d06d104661c7811902390566074836682330db407d82ab275a03a429a84eb278a42dc36b828902b206dc08c42ab86da0e4c2a486c102a60dcc155882f0d760bc43728255100211ca1b6c393051e0db208ec38f07260a3c08e836d967600cc1ce411d823a03ec0a991fd06d904761d4837506fe0e1c1c9854902a61aec17884430c460fcc1aa811d0c1e00cc0368a5c823b2e64532862702390ea622b8549091e0e4c36083a902a60aac41782f104021b9431182550d0618521d4c48f0d722d121c3c48f01b60e1a1cec15314950e4e2a481530da10e3e3aa82a7139d0e2e374812302c10e263318836870f20948948b44870307f4267437f81be00621bcc5030a2a04fa1bac15305550dce0a9836d8d3e29821b5c0c7031d0da65d482a70ea50d9e29a813e861f0e1421a41ed8a4620620c7c18f061e07b21b2c0ad2716) (ReplayFast.packedGroup 6 0x2422f830f08c21134107821702d6001c0be87810cb2008c2b1856d0b72170c0cc807702624ce412482db0a2e025a011c217041e086400580c7031e002422f830f08c211340b5800702fa1e04011805100ee166c1124077815a12fc41a80770e720d64571405188be05ac3c081fd20e604c4172849e80470b540b5805126720924160819d026203ec14092d505b500362a5800280131e0410781430b42085c10c816b000e031c0be800b001a064400480230232093413a4009841e085c10c816b00a206640d28009044a04620c8c781028616840b5800b081210042e4824d034a002408c850f05aa035407a8011025209f207ac1310f55025e0b583930a1e04c4236809704fa03d42e0403f8c320462006c2190016083c10b803f0019060e08c8691003d00fe0038781041e050c2d0816b00a2093a011c5a106f6121c287865902624f82006c1a50012046432c860c800f031c0c7817d001600ec01f80070432085c10781a5001a008c004806f8e060462011c45f08b21134168830f04f22b7a006c03b0016001c10c8217034a083c01f80c7031e1a440af801f08660464004845f05a204da004cd3d04ce042a003c03f02be001c01180c702fa002c3c0834304fe0b4421781370221001e011803b018e063c0be800b0012001c168845f0c71001e005817d018e008c004803f031e057c003845f04fe10bc13c400782ae14c40ae803f02be1a441bc85410b3600ec0038d3d00d60b2c13f855b085e1ccca029439001a09ca004c03f00760024003818f0512057c0ae870302ae081408c818304fe0b44217806e804700fc01d80c7031e05f40058781050a008c16886e90c32117c09181191a7a06440ae828903c10646005803b018e063c01182d108be064469e4023807e05f43c0800b018e063c142803b0572008a037c84b017601bc171810a85731c0c08c81570a6205740c7828903061ccc419428982ba1a44a1c82368307117c0f08d3c8047002c063818f0076060c22f8d3d000a008a0c1c17d0f02002c063818f050a00ec14483851096060c0c8c73b004700ec011800b0f020642144c03f02fa1e0400580c7031e0a140af803b004610bc42581830e7606460c88f1110aa3f0a142c03f0076423422f82d104f20e140af842e84f3118422684590fc2307c0ae82af13e909ae1bd83470e2a14bc1df424f89de1082126c1132671091e17f8205044b0f2c00f414d884e1ab2081c2d50299002e005810284471684142400b82ba002a0b7ce2b1aa202f46e441678de60d7c05e8744808f17f41ec400b808e002c0b78279018e084c10a822304d60b440b382ce8447002c10a82130422083c06381d502da05bc13c82f70e3e0d240b1847b02f6106c9c7816082f71ba40da816100ba113a0b1c543086e05ec282813f07020582080c17b0051011e0b782e9018e11ec12782f70016075419b821502da09e4023853502f6039409f84e3201a0402023c16f05d2031c23d800b066e08540b68279044a088c21b84df0a3200a60ac816080171e0415c800b1062011c0b782fb05ee031c10d821f08f6197c0b187391e1200a47d58e491af2139476941638f020ae416b400b8f020b941268781018e0a24169821d0572011c936837b0d22002c00f8161043a08640b180fb280d058e1238162849b1e0415c80c708f60a2405b842905a605bc19b85350156106c1264289815605bc13c87810572031c23d84370a3214149c282f7049e0a2418c81670202403409f4101a20211ac02e810103690c663c082e58b42050a144c16f018e063c02382fb042e0a242d0873b05c33ea47d686651f550a260b782790f020ae4063847b086e146410b8167066e0564144816082cf1464282926d027d011e045816705c21e0415c816f05f60bdc0638221043611ec32f873900533acc6b08f491c6e3bcc014804710a5059e05587810572059c0a14289818e0b4c26f416785fe059c00b82892785059e2d080c708f605f417f816702de09e43c08691003e18ac2d080c705fe0f6439d82d3093a0812170c2bb02320bfc10485130252196428787810572031c9f0814285af16841e8416782de0bec17b878102ce072a169c21301720ae423d42cf886e11ea0b3c16f04f2083c10d8219018e059c167847b02be10da167c781057310140a1416782de0bec17b878103961e0401f820f042e050c00b8167051303a40b04285890e49b41bc42838256312a12fc52109fd05ee28c812502f505be06381510f020d343bf83d3080a100c0a1816d02fa074c1078211042608545cf9203099640c4126851b083600ec2648729099640c439d816e849b04fc0ad816083c7324463a80bd192d078603490e513262584900875a83bb384c72e80bd1b2105be1a181c5039608120a8c15d020705f419240fd88b2118461682f10fad039600980e50841035e08c82e3010d03460a88118816b0e8c25283a68163109c3994099818e080a00bc0b50996005c0ab80af0232097c04c80b10d621b3ca0587388163026409d80b102da055c05a810301a2131c2a3824d203203f401e81e30e7502660578119016205b405a84cd0996131c2608099007a077426b40998162097c06380af0232005c05a84cb042a262c90185170132007a057c017017202c410a82b701ae005c05a84cb098e048c09d8821016205b47fe84df03c2)) (q (ReplayFast.packedGroup 6 0x264369224800f002c3c0817d018e001c0048011043a084c00985410046009441a826f076a05740ab87e502861724022838f015a132c26484c303fa02ec00d820d0266053426886a702320a3418480671ebe11fc15e8f34808b05f406380070022087410980130046009413f878102861724137852f047e0ba441a8573105a02c411d85e1218a1a42012c781004a0b941a34025831e117c3c0852f0a82028c0058355090e0dbc42184e702861724012815d02ae23b469e806910a225843ad80b101ca015c2718021049e262410680452532108c4ca402588be18f43b0806b0baa1f0405a40238022084c003878100460b940dc4023802615040088213000e031c0be800b0f0220d4011853102ba055c3f28025015a0d9424380550176013c0a140558b3601547f185e6809f049c8024025898607f405d8127028635ec509949c804700440058385085e004c05b80b3000e05f40ae807f0766057c055846a8027031c0c7800b0046117c00985a10b3609bc07e869c8027031c0118011000e004c09b817706f602cc05c81008027002c063818f0046117c226846102fa0e0c0094023800a0044109821d0012002c3c08ee104ba3c447e38fa71e8a3f543cb87430309004600580230022013c012878102c2044c088404f8046031c0c7817d0016117c2268461061e004e57180c7031e118422687a7056230f2008c023018e063c0be800b0022117c2268461061e1e9c5718153055e07e2008c17d000e0094008815300fd0046005817d000e008c01280c7009e00440098015095e04641a4833300ca1ce4155825c80cb1e0400580c70012008c0038011002a0d2419987390d45013e02780f700fd00963c080650286002c0468d3d004a166c0118009000e031c0be878102da075c0ea81d304221c7c0d280970692023c2a2814d04763f8c0da8690811f08140d187391dc1023603280250b36008c0048007018e063c005878108be11642268461061e09fc4968c1f09de1044284814307ae057c0bd8211002d01960118009018e063c0be800b0f02019422f844d08c20c3c571808d011e030c6cb81a31b31023e69681a11a5d023605f80c10729019600481ff001634f450d89af012e069c03b402580460024063817d00161e0401281ff00ca34f48468a1b135e025c03bc863011e02346d04065831e117c2268461061e072c571402580460024063818f02fa002c3c0813d004a0194226861c80cb002c063818f1a7a012e1dd80bd05890096003800b086a0c3c8498071097a0e340124023800e002c011843508660c3c84984bd071a0f6c012c345037215ac2d285708047055c0118009018e063c0be800b0f02009411581ff009601dc0328d3d012e068c18d40979c6202f46e64077830e060476c40658b36098475280650695012e00480250456074c08c81ff03aa008c00380c7031e05f4005815d009601dc40181a511da098203bc11902da0c041028233020a50e437893f70d21012e00480c7031e05f400587810f621e643ad80a7062a38c47128e531ca2107c98c402580460024063818f02fa002c3c082ff0422009402587b10f32057403b875a809700940118009018e063c0be800b0f02025c7128e9b00963b642e9874b014e1f52025c34304c2069c69e40258422008c004800b0f02009404b8edd1c4a3a6c75585b10096425c3cb8743052e062a04bc023018e05f40058097068609840d68d3c812f06bc004800b00460602012c17d02ba084417f80230012031c0c7800b0f02014401289610d52029c3ae80c91c6238947298e35166a032a012c17d04220bfc0118009018e063c005878100ee00943d48be5146e0cbc0e7402585fe0cec14c82330642009203bc6a9014e1d740648e311c4a394c71a8b350c8901460ae805080470024063818f02fa002c22f844d061e0574011822b02ae019c08c832100ee08b44c48299046501de3d887bf053a1eb2033c18f08be113422c80670fc21efc17487c724ea1e8a033c44d00ce28bc4c4874915c9019e15782b1140d008e0ab81d3023208440ff81d702da0574063818f08be002c187844d08b205f401187af0f621f843df826f05d21424283806701e21f1c374823b09b2036c3e1810d0b961da2011c00b018e063c22f830f02ba11340be802300a30a944c4402383a6046410881ff0016031c0c7845f061e11340048023055e25ba011c45f0606069413081e9017e38bc0d48e468013031c0c7817d0016086410b800908be0c3c011811900a2025c069819d02ba01da069c0970432002c063818f0012117c187820f02d6001c0ca80df02ba04dc0e0844f049d025e02880230232086400580c7031e002422f830f041e085c0b5800702fa025c0ca80df01a604dc20d81c109aa0582069c18f0bce117c226845901a6070407d87e081a706540b58021267220d400580ad099604b42a0841b01a61ec415487be81a7002c3c080fb0dd2050c0d280d309a20c1418186f1153103ee15289f481bf008c08c82190016031c0c7800908be0c3c22684590b42166c137869d05c61f8204bd3390232063c22f800b20e601dc04b88350b3602b204bc00b023201dc0c7845f01be179c0564077831e118422687a704960c040d240518432002c063818f0012117c187817d032e08dc0c78461089a05747ab87a68047086400580c7031e) (q (ReplayFast.packedGroup 6 0x10a033c55703c900fe01f836a80a3003c0df8231008900fe01f809508be003c02882210239014603380d3007e04f42d9800f0026023201fc0d300ce025422f844d007e017400785370706001c8d78bcb0f2a103406f8133010e04a4285821d02fa085c1c080510f7e0a4c3d6405182c208b402840f7801e146420640d38752019e04a806701ee117c007840f0b360ba41688231042a059c0df826b02e5019e11881bf027a019a04ac09501a503de2cb816a812b069c0078231037e025407b823c834f08c40df81a1801e19fa0cec00f033a0d6c1a782510b323554244419d801e098c1a7907b035506660078ee104c609720a7c14f002d034e29b80d300ba0664007819d081a1e545e591af0a16037c0ff9099010e08740be812903020e0411b419d8332165c0be80f981f2001a0ccc00f081e1e040cbc3a90285065610a8006832320d419f40158cc60052011c6630045063e331854e80cf198c03340558cc60152042c2b70109062e3318a128313198c3bf41878cc60c4a040c66301010616331847a823306c408c41818cc60d0a0bbc66304ed05c6331884e82df0adc120416d8cc60b7a0b5c6630ec9059e1488118829b51dc08c41478dfa046209ec2c9023104de15b855c8267194c08c413184120462049c2b7012504be33183f8825315a408c41278cc612c2092c6630749046e33b8118822f0b1c08c41158cc619ba087c2b7040904365608118820b198c33641018cc6204207ec1db023103ee331880e81f3198c81b40f78cc6192a054c663015103d63318d8481e70adc1fd40f18cc610f2075c66323d9039623a811881bf1a4c08c40d78cc63e92069c60d0231033e3428118819b198c9f440c98cc615ca063c6630bf1030e33193e48183198c9ef40bf8cc63a4200fc01f023102ee3848118816f04c408c40b5856e4b32059d147023102c6882811881430f2c08c409583be0462047c6f5023102363318660810f0b6c08c406d85b20462032c2dd02310176094811880af198c39940438cc61ce201cc3270231005600a80b110d900961eb81270925003e00780571099008e05d885706ed006617182eb0f3d003e0078161001e00641c540219f3e175c15d8f3e803300640be8017065a08da007c0ab001e008401680190016039c021820700d9003e010802d011200640058471001e07f407c83c7004a0334288850b099e00e40118057803205f201cc1fd005a16740a18213041e4e3a012c00f0042022401680f90032002c0fe83c7004a000c0a98d570d8200e409a87cb00ae324c63b8d15017a201464c821d0d01015e00c85c90af6133c203926709064b5c32e40398c32035a012c02108e21cea007c02108e2153400c800b0a6e10842278af70af60f5c08780e3083600940ec80f5001e0874362402582a60092016c53700e601e405581e6804314dc00c800b018e0d341e98413005a02ac2e4857b0042109c01c8115021e02ac2a18057071a133c245846302b5015e0558071089d00e6063834d005a02ac010865f003214dc00583d3082615ec05585c9084e1a442a687208043031c00c834d004210b4016883701460f4c0ad81530dd2186408d8119003600e41818086807304640a3902d0fde216417582390f41008629b80190016031c1a683d3082607fc00c802d018e0d3429b800b07a6104c34580210326015c089861902320de408b854301d600e45cf886d0b761a942684039804214dc00c800b018e0d341e984130d1600b40c980570226186408c80eb0b9215ec210803903d61c9427f40578a6e006400583d30826081c0ff938d00ae113c021842080af0e3407c8b9f04360172010c5370032002c063834d07a6104c345802d0b9215ec2a180570c3204a40ff81150226039c071810f271a02ac0f1802108da0e342e0805c80af14dc00c800b018e0d341e984130d1600b40a9833501e607ac05584d109161b5c02b80190dd20494063834d07a614dc0058413040e097a02bc15b022a10aa016c019005a014e0be88ec805b14dc00c800b018e0d341e9841302c2048c3748017029e00b4345871b0e3a271a016c1610032048c3748017029e036c29b800b018e0d341e984130c1e063c21c83df0006081c0ff816f005a171c33990dd10461dbc3e280531a5635846bf8a570b2a43c41ee82a30ed9014e00b80690eda033c19182b4805b0f7c0ee80530b9e17541ee8e07073634aa00cc08d018e015c0168203042208541099249003208c40df818f00ca11940ab815d011e1c0c2ac85e9012a0b840b3806906721dca047c019023204bc1768731108a0b343d14065818e015c016820304220854109924900c902360638057005a080c1088215042649240e8806580ca14dc00c8231037e063c094831d027e1ce42f480171fa607740b386e1031100b602b9249005a0dfa032c05724920dfa016c53700ae04a409f803d0c16160429b8129027e159c2d4880d041205c4016405780ae01943e681c680cf1ccc0e340658a1a015e02b85590f99015e0638057014219b416f86da80af028402b8537018e0ffc16f806500ce11e46208be280cf0b7c0f88caf18820a6a032cc931b92310418b4057995a10ec0f88c9080a73cfc0298d6080ab1d9433f404f881e176419e40458f0220e2012c0d70005008e2da85e680370adc8e882eb0e61004e29b85c90dbd) (ReplayFast.packedGroup 6 0x5e05d852b020a019c09d87f12192006409980390dca005c37f86ab006504ee27a81530eed006600c812e80cf06c40334123a56e14b40c4820a81eb04d409d80f481f30e1406e8190800f168409c800681ef083c10b819a81cb167c07c4033872e00ca06dd2010029031e2d080c702720912057c09d08e502161998123015e04fa036c0db02ba039200ac06d010a057407b8153002905ee090830302f5010e021836a801f003c111418b86d6003c0c54189801e06241b5418786d6003c0c3408186d6003c040414b801e052a0c2c36b001e06120dcc1ed06d5036606c836a82e305c41b5402f805e0daa0dac38906d506ce294836a8363003c1d041af801e18820d6c53d06d506ae00786248353116c1b541a787ee0daa0d0c00f104d067600788128333003c161836a82030dac007810081f703ec1b541938ef60daa0c7cc2506d5063661a836a8303003c40540f586d6003c07a417b853e0daa0bbd29906d505ce1cf836a8083003c02040eb801e03ac1b5416fa2620daa06bc36b001e035a0b6c00f050d05ae33e836a819b0dac00780cc82cf1f3c1b54165a0f20daa0a7c00f09e5031e063836a81870dac00780c28183003c060836a817f0dac00780be828f461c1b5411f823e0daa09cc36b001e4c22097d28106d504b6805836a8253003c9364127a49e0daa092d21d06d504761be836a822b18441b5410f8c2e0daa085c66506d50416309836a81f3003c83e836a81ef003c61640f3801e30ba078c00f151d03b600789fa81cb003c4d940e1801e1f7a06fc00f0fb9036e0078b5881a7003c3eb40cf887e0daa064c45106d502ee22a836a816f11641b540a988c20daa050c00f183d0236046836a8133003c3cd4095801e261a049c00f0ef1021600789fc80ff003c4b6407b8ce20daa02bc05706d501d6339836a80db003c1598c3280cf0bd40004055801e0dac09782f2809f0dac0f280608097057c122822103e9011615687a4807f23b469e403b802e1a4201bca17054e1db2019c25504da11da016c11302bd00960ae8024804f0a8439a402590561a5a011c0db00dd007606287308027004c3a34015801e30cc0198a908027003c3eb91f30a75003e012815d003a003c0228013003a003c10a800703fe103a009c02506d60074011800f028615ec013845f009620d40098391071e001c03a8051031e0694027836700d9004e012836b08be20d400e817d005a003c0098541006e00ec174807f002a459c1bc4037805a003c00e80250026150401b836a804f00740be802d028615ec0078025002615041b5803f11da20d401380378f2a00dc3964027804a23b441a802d001e0074009854106d601d401d807f002a144c013801e807f00740a1857b004a008c007803f072220d403a8051071e09d402a801e807f003c69e801d02fa0dac06f806b005a0dac00e8023001e015c4c883b10ba206cc20c402d804a14bc1b58023001e08fc22f88ed01be34f40358235132100960338161003a00fc0038215000a00fc03a8193003a019c00387810442009401181430af605f410d849d005a07140708247021e16f402e817a805b001401f801d0f020dac016845f033101d600e821f000d00fe002836b0046003c01f813880db26bc0dd40678252054c091916f003a05f411b4055819e0282021c71d0085014611080068097003c1b6401d86d6019c092804b0462014403a807b037a003c00e867f00aa08442d08bcb010a02dc072816500da079406a806e810b003c033836b046201440de801d00aa168433f91af01e50076007804b046201440de836b004607bc08e8067022a01f4042801d0cd2090c093818f0b420dcc0c683e4810b003c025823100a206f41b5802303de019c082812500ea01ec108816b0b422f2c1b98795025a021429781910992136c04a8541012502560a380bb1b790216025823100a201f40b04067846201440de836b0046003c11e86cd0286085437c405186d6012c0078023072209bc033816b0426014411e835d0d0d019e028804b001e008c1c8826f06d606840a18127003a19a41214051801e012c01192610721012e1b582310046003c22f8051037a05e40338213042a0264025406786d608c402881bd08be008c007926101d901461b5845f001e19fc028835506d6117c1b5800f081e05b41a7405186d6117c0d08051042a0dac011800f0b0e019c34e405186d6117c0d0800f00a208f4033c60302ed01460d0836b001e3b540f98fb302da09c47da403f82261cb2011c36b001e021404a80d30026008c0e1803f00a209840168795081e1cb42cb8037806e005403f40518386060201fc26901e223b2011c0d3010a0dac007803f00ce008c027c3710215008e0078013012a014429b822102520e740038597235e1e5407b8bcb102e008a01fc0d306d602140a7803f001e079405480c9106a013c2cd80f8807f0dac0a7803f001e117c0d98d3c829f034c0be41298246053c37440df801e4082069c23103860dd401f408586d600fc04280d308c2037c0b7800281bf014406f836b010a034c230844d08be0864094825702fa003c1b48ae28253003c0e1804d04c200b403f80370e59037e1b580d308be11342308085007e003c08e87a70e7a30fa069c0510339021629b836b007e003c11f815d08be06040e1825d01b2021204ac5410a8a)))) (q (q (ReplayFast.packedGroup 6 0x540af869100de04c410e8877008610ca009c0c3001f150c0098017001e168407a8013002e16840af8023027210ca011c02700a2004a00bc143004e0654009c015004602dc0138013002e07fc0168d3d135e00c410f8217061e286c04b806b00ed00c60068339034900b600a800d016e009c0be801703fe009410f821b005a0c0c09885170d221dac089814a805b00542fe80b71c8a3b3c7ce8f07014a00d442980eb1f4100961878433005a23b2011c015001a02dc0138013002e07fc2c3835b0b0a0bf401a80a500460c0c23f8217075e1f4c429819f0832018c12d4023802a003405b82fd0b0e009c022925a802f005405b8023002e0002011c01d004e065a00ec2e30019004e0068015016e0874051853f00260c0c090861b1f3a33b423f94310eea0fb41f183ef0e823e8c15f81ff1e69004e00a800d016e0874009858706b611fc183801d1a7a08641d781a300924cd40ba401d801a005405b821d0282013432b801d0222044c0b083ad01f100760e181708027005405b8013001a00548f9830b000e0ec46324013843a098c7674007802a02dc00a800d000e04141788000800f0034178800d002a00740098399000e161c02a81ff013600940184013801a001c066801300aa05f40ae88ed00461cba018c01d00620bf2003c00d00aa001a018c00d002a01540e481cd023e17dc41d881f028d00960068031018201543cb87b9040e0d6c2ca8361091e4f3c100401d801a004c02a800b003a156401285d703fe081c14584f7007201163cb8783054605d2011c5970bd500760068055001603340098637027217f42cf852d008a008c0278061002a00340a3881b003a314c3898a9c80c3005400681471036436c009815d0a92007415991c30355013e32f8186808b005400686370026015406e8147011a0ec440e90c9023d008e00a800d0c6e004c0a3881d2006432424a811f004500e6006801500aa00e417382650a02026c9884039801a005402a93370392026c70d402585e2003200ec1570027004c00a4019826602e428b80b3075200e408380d10505005e00a839907de161a006c015002e15240098025001a006400281170e99005e00a8017018a0072012c015002e00740628015004a00742a48013009e1f8a012c015002e0074a3c8015001a0064009800500c21d3200bc017001a011400c863b004a15640304045803218ec012800d036e05742a4801d02820674034803f0f1a05f4013c1b10035009600b8549003a05040ae819d0526177a00ec015003a004c39880150026003400c809d0e9900760ab8024801b00340228025002a009c00e800d0a92006402281a102ba1d2c3cf87d50eee00541e7852b0682029c0b3808f003d009ea3c800c803b01f4022800d0a9205740ce8019034200743a5832f004d007600a801d008a00342a4815d00da067200ec015008a00342a4801d0f3d01f600685490032011419481a080db03141a087d4808b055c006c045001a054c00a80130799003600a80130f46005400987a1002a01b41e780cf002623c43f787d101060014198831101f604340c28229001901b600a801300321d32033c08f07520ca40434057811201f401d404f802a0c3491688f08033005400c804f008a004c0a98772809f15240ab815d0339011600a8013010500fe00a80b7033e00fa00cc019055a005a01dc0ad00160f1a00dc1a70029006600a801900360374156879f02de1f5200dc1571056005438580570036042447691f30f3e00ec0be4019802a013c3858057016e14c40ab855b1f8a210c41a819900320112027c01b0e16015c02780450c1e0ab41f8879e809f030429884e7108651d40a786bf0245006e00a85310e160ab402780690f3e015c06c8067020a006c2aa800b1b260d5c022812327ba062a033c1b10202364a027c015055a013c06e8067020a1b9c3ea81930d920112033c2ad0f3d013e298870b00ae036200dc0150ab200ec0058d7e8033024400a4017802a004c3cf4015802e026400a8017802e0bc400d801900aa0ec40da401b82ba006c076801700aa05f40b6401b854a005a00cc0170032006c0ae815700fe0acc078401b802e0b9c0454019802e0b9c1818121003204240ae817b01b6505414780f30142013c03640198036005c00c80ed0562025200dc01700aa05f200cc749002f005c070815d055a024a00bc0d301521494070800509ba32043f787f10fe6436c86487ff0d6e0a5489b812501be02c40c04013802600141174013802e004c29d8153055a1db200bc01b002e23c43f890c90031005e8f980168037005c8f9801b000a019c2ef80b10c761b9c082852b11e21fc486486ff0d56005c0a08161275a2012033c01b002e02ec002810504a618ec1d88329027a05340d882271f5609ec78d401b820a23c43f890c900360bc414783e500021c041a980c12581006e00b8005016207dc29582f1031d005e00b801b01fe04bc29580bb19021fc486481050dfe1b943fa881f00ce04ca097c6b7002d03fe05d801709ba04144d6401b8a5602ec00b8c810fe2432407f801b025d03fe29580bb002e32043fa881f0fe61ffc3f890c90fde436c26e806702ca14ac1d886eb0d6e0492033c16b0dc24a7a00bc0170e9601540c683b1155e0bc40d64017800a005a01dc1b101fd005e00b8055031a00ce09980390075) (ReplayFast.packedGroup 5 0xe00480dd02c2007400480dd002611cc00b807100060e1421c8089007602ac02f8073089e057c348801f086e1acc09c401f801a005400380a3043a032c00f875d0ec640b43fa861b0041007600a800d001203740098473002e002c0018385063e052400e8161011200ec055807100f20ce47d5821f042e08740b1401d802a003400e801700160c7c1f78fb902163ef410f83391f3d007600a800d002e002c18f8e131c32042c70d821f0672380200bc0150362043ca1d4013802a002406e8013002a001c004838501ba000c00b8439035e23c43fd87670196028c0b080890076044c0af9204802f017c01d808902c1003e00e80188007003400480dd0046000c007801705c60062011c00f00120374057400f80120374002800e804323c4552400f801203740b08007002a002417d8d57015610e406e8259002e003c01185c7035e035c4ad8523028a06a40d980bd0c6e0fbc7268429042608740ad80210305008e00380150b8e00140d7808b0a46049c3fa881f00ea0fbc0df82631dad003e011800901ba096400b85c7004a000c6958c9102c201c4055802702be003c109821d1bbe0aec700400f800e005400480dd070a36a421b811d001e208c6868aa4804f000c2a180e301ce0edc22784e3026e03dc07740258012037400240238012037400b805d0046002406e825905f601740148025002e0e146958e070056009c70c80c1019a03ac2cb80fd043a011a013c0150752377c703805d0c1e045438781430f2e16743dc836102fe1a4417c902302310096002808b037e098c6e44017802a004e0d8810f013e001470c400f802a0034003800901ba10e431b807b1036208c38990f911e2197c62e4009800e0034009800f070a022400b833d022600540038009001e0e140448017067a0cfc03c807302a602ac20d85c71aae057405b815f027e091428f8637154a2a7c26981a8802f005400b8041016e02040078089070a009c0568057018e050c1ce82150049009e007859b0252012a00bc00f01d2012a007c015001a005c0ae80b70012009c171805d02b2054c007402782ba001412e402380ce11ca00bc00d000e004e004864f002a02dc04e815708e6097400e80270031003e00a8007153e05545524009802a00340078013016e005c0d3878100b600f40fd86cb0012008c1818131023601c40be851701aa1dac5ba4009807a04d40b4821d005a145c004806501aa1d7a004c015007a05a405b8543043e0c3c21a90d9097a132407180d5001205e401782bd00b1005e00a800d0026003c05b80270f0207ec0af80170606008c10e802d843e10ca011c0151f3a3e8c1f78df8802f)) (q (ReplayFast.packedGroup 4 0x1f6401a877d009e0ec2002c00303120024002802b02a600640288006800b000c01d80430fee1fc43e487ef0fa2011402580552356013400a80a30c6e00140a9801f0022355a002c04300061fdc3f887c9002a1fbc3e8804700aa05840168031006614d404240038006055c010800302ba15240148049004d000e0028003030a004c000825d002e3b8400d82710d1a3f2483a8e8e8037000c0c280130002005c00d8ee104ba09c405f8fc88037000c0c28056802f030c3c08056800301040d880230001004e054803d0071002e0d8800a801f06c40ab800b830a006a001c0090006037400580af002d002e00480dd0006002c009809d0d15002e004800b000600940078058802b06e400a4059863e005202bc877002900360bb800c80ab05cc00a4051a3e60052027c61b001901367f880148097445400a4049818a0052023c12d002901161e780148087148c00a4041821e005201ec0cf002900ee0648014800f001c6224039800e30fa01ac00718b900c60038a26805f001c575402d800e2842015c007141100a60038978804f001c511402385de0032010c2a50019007e0038a9e803b001c5524019800e2a5a009c003003240d405c8385018207fc0098437043e040c095927a8027000c05c8385008e039410380c1003240d40af80b517c5) (q (ReplayFast.packedGroup 1 0x624004810902c2003c0299118800f000c0c48009000a04240b0800f00d200fc0be802e800b000c002803702a600740c48009001600e4025800d014e) (ReplayFast.packedGroup 0 0x205440028003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31431 : (runProg 6 (evenMask 217) (s31431,get4 s31431 0) p31431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h64 h70 h78 h80 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1126,Z5036,Z1126,Z1126⟩,⟨Z1975,Z5789,Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4118,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1401,(R Z5282 u124 124),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6050 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2873 88),Z7259,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u107 Z556 107),Z4572,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1573,Z5463,Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R Z6650 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3180 u64 64),Z7536,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z4941,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z1801 43),Z5713,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),Z6869,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,Z7782,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5053,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2020,Z5819,Z2020,Z2020⟩,⟨Z2763,Z7069,Z2763,Z2763⟩⟩,⟨⟨(R Z272 u14 14),Z4250,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u28 Z1423 28),Z5303,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨Z2204,Z6214,Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z7408,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4632,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1609 87),Z5494,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2330 45),(R Z6723 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,Z7584,Z3258,Z3258⟩⟩,⟨⟨(R u28 Z991 28),Z4960,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1859,(R Z5735 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z6895 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,Z7803,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5214,Z1254,Z1254⟩,⟨(R u8 Z2053 8),(R Z5847 u124 124),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2810 u23 23),Z7141,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z360 8),Z4348,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1477,Z5368,Z1477,Z1477⟩,⟨(R u107 Z2230 107),Z6430,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7454,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z724,Z4690,Z724,Z724⟩,⟨(R u80 Z1661 80),Z5664,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6763 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3321,Z7618,Z3321,Z3321⟩⟩,⟨⟨Z1031,Z5002,Z1031,Z1031⟩,⟨Z1884,Z5757,Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R Z6941 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3654,Z7833,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4079,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u26 Z1317 26),Z5262,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u8 Z2069 8),(R Z5870 u124 124),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2834,(R Z7172 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u26 Z479 26),Z4516,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1519,(R Z5394 u124 124),Z1519,Z1519⟩,⟨(R u43 Z2250 43),Z6590,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u28 Z3067 28),(R Z7478 u64 64),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4921,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1755,Z5689,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z6817 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3394,Z7708,Z3394,Z3394⟩⟩,⟨⟨Z1093,(R Z5018 u124 124),Z1093,Z1093⟩,⟨Z1949,Z5773,Z1949,Z1949⟩,⟨Z2670,(R Z6983 u70 70),Z2670,Z2670⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1136 88),(R Z5040 u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1986,Z5798,Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R Z7022 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z194,Z4214,Z194,Z194⟩,⟨(R Z1410 u92 92),Z5286,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6074 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2879 88),(R Z7264 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z565,(R Z4580 u124 124),Z565,Z565⟩,⟨Z1579,Z5467,Z1579,Z1579⟩,⟨(R u109 Z2317 109),Z6674,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3184 u64 64),(R Z7545 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z960,Z4945,Z960,Z960⟩,⟨(R u107 Z1819 107),Z5717,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z6873 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,(R Z7786 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1190 87),Z5196,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2026,Z5828,Z2026,Z2026⟩,⟨Z2779,Z7078,Z2779,Z2779⟩⟩,⟨⟨Z315,Z4276,Z315,Z315⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5308 u126 126),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u43 Z2214 43),Z6298,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,Z7415,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4644 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1613 87),(R Z5500 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2335 45),(R Z6729 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,Z7599,Z3263,Z3263⟩⟩,⟨⟨(R u28 Z998 28),(R Z4964 u126 126),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1864,(R Z5744 u124 124),Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3614,(R Z7811 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u90 90),Z5221,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2057,(R Z5854 u124 124),Z2057,Z2057⟩,⟨(R u87 Z2817 87),(R Z7151 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4364 u126 126),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1493,Z5374,Z1493,Z1493⟩,⟨(R u107 Z2238 107),(R Z6448 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,Z7458,Z2999,Z2999⟩⟩,⟨⟨(R Z749 u16 16),(R Z4700 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u88 (R u80 Z1671 80) 88),Z5668,(R u88 (R u80 Z1671 80) 88),(R u88 (R u80 Z1671 80) 88)⟩,⟨Z2435,Z6787,Z2435,Z2435⟩,⟨Z3339,(R Z7626 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z1063 u23 23),Z5006,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1888,Z5761,Z1888,Z1888⟩,⟨Z2633,(R (R Z6945 u64 64) u70 70),Z2633,Z2633⟩,⟨Z3672,(R Z7842 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4083,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5267,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2080,Z5978,Z2080,Z2080⟩,⟨Z2846,Z7194,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z498 78),Z4536,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1524 26),(R Z5409 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2270 107),(R Z6599 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3111 45),Z7483,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4927,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,Z5698,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z6849,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3432,Z7769,Z3432,Z3432⟩⟩,⟨⟨Z1102,Z5023,Z1102,Z1102⟩,⟨Z1956,(R Z5777 u126 126),Z1956,Z1956⟩,⟨Z2677,(R Z7001 u70 70),Z2677,Z2677⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5045 u126 126),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R Z1993 u70 70),Z5807,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2746,(R Z7027 u70 70),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z213 1),Z4228,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5290 u126 126),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨Z2175,(R (R Z6098 u64 64) u70 70),Z2175,Z2175⟩,⟨(R u88 Z2884 88),Z7288,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u80 Z596 80),Z4600,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1588,(R Z5471 u126 126),Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R Z6698 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),(R Z7556 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z971,(R Z4949 u124 124),Z971,Z971⟩,⟨Z1833,Z5724,Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z6877 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,(R Z7790 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5203,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2044,Z5834,Z2044,Z2044⟩,⟨(R Z2784 u126 126),Z7089,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z341,Z4300,Z341,Z341⟩,⟨(R u28 Z1431 28),(R Z5312 u126 126),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u43 Z2222 43),Z6350,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2956 26),Z7420,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4662 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1617,(R (R Z5506 u124 124) u126 126),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6735,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7603,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z1005,Z4993,Z1005,Z1005⟩,⟨Z1874,(R Z5748 u126 126),Z1874,Z1874⟩,⟨(R u49 Z2588 49),(R (R Z6916 u64 64) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3619,Z7818,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5253,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2061,(R (R Z5860 u124 124) u126 126),Z2061,Z2061⟩,⟨(R u87 Z2822 87),Z7159,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4480,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1509,Z5378,Z1509,Z1509⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨(R u43 Z3009 43),Z7464,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z776,(R Z4712 u124 124),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5672,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6792 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3359,Z7697,Z3359,Z3359⟩⟩,⟨⟨(R Z1068 u23 23),(R Z5010 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1904 45),(R Z5765 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2645,(R Z6960 u70 70),Z2645,Z2645⟩,⟨Z3680,(R Z7851 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z175,Z4096,Z175,Z175⟩,⟨(R u26 Z1325 26),Z5271,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2087,Z6014,Z2087,Z2087⟩,⟨(R (R Z2865 u24 24) u64 64),Z7218,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4543 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1532 26),(R (R Z5415 u124 124) u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2277 107),Z6614,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3143 109),Z7492,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z883,Z4931,Z883,Z883⟩,⟨Z1775,(R Z5703 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2513 113),Z6853,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3439,Z7774,Z3439,Z3439⟩⟩,⟨⟨Z1112,(R Z5027 u126 126),Z1112,Z1112⟩,⟨Z1964,(R Z5781 u126 126),Z1964,Z1964⟩,⟨Z2681,(R Z7005 u70 70),Z2681,Z2681⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z5049 u126 126),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2006,Z5813,Z2006,Z2006⟩,⟨Z2754,(R (R Z7033 u64 64) u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z250 8),(R Z4242 u124 124),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u28 Z1419 28),Z5297,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2196,(R Z6168 u64 64),Z2196,Z2196⟩,⟨Z2893,Z7402,Z2893,Z2893⟩⟩,⟨⟨(R Z615 u92 92),(R Z4616 u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1602,Z5483,Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R Z6716 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3239,Z7562,Z3239,Z3239⟩⟩,⟨⟨(R u87 Z981 87),Z4955,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1850,(R Z5729 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z6887 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3524,(R Z7795 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1238 88),Z5210,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2049,(R Z5840 u124 124),Z2049,Z2049⟩,⟨Z2790,Z7122,Z2790,Z2790⟩⟩,⟨⟨(R u87 Z346 87),Z4330,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1467,Z5358,Z1467,Z1467⟩,⟨(R u107 Z2226 107),Z6394,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u26 Z2962 26),Z7438,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4682 u124 124),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u28 Z1626 28),Z5659,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6744,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3315 u124 124),Z7608,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u88 Z1021 88),Z4997,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1878,Z5753,Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R Z6937 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,(R Z7826 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4075,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1313 26),Z5258,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2065 8),(R (R Z5866 u124 124) u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2830,Z7163,Z2830,Z2830⟩⟩,⟨⟨Z455,(R Z4502 u124 124),Z455,Z455⟩,⟨Z1515,Z5382,Z1515,Z1515⟩,⟨(R u43 Z2246 43),Z6578,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3042 107),Z7474,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4726 u124 124),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1745,Z5682,Z1745,Z1745⟩,⟨(R u80 Z2481 80),Z6803,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3380,Z7701,Z3380,Z3380⟩⟩,⟨⟨Z1076,Z5014,Z1076,Z1076⟩,⟨(R u109 Z1930 109),Z5769,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,(R Z6966 u70 70),Z2651,Z2651⟩,Z3688⟩⟩,⟨⟨⟨Z182,(R Z4110 u124 124),Z182,Z182⟩,⟨(R u28 Z1362 28),(R Z5275 u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R Z2098 u72 72),(R Z6034 u70 70),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2869,Z7246,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z547 107),Z4556,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u78 Z1553 78),Z5450,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2307 45),Z6634,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3151 109),Z7532,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4935 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1781,Z5709,Z1781,Z1781⟩,⟨(R u113 Z2517 113),(R Z6862 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,Z7778,Z3464,Z3464⟩⟩,⟨⟨(R Z1121 u24 24),Z5032,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1968,Z5785,Z1968,Z1968⟩,⟨(R u49 Z2699 49),(R Z7010 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,Z5037,Z1128,Z1128⟩,⟨Z1980,Z5791,Z1980,Z1980⟩,⟨(R u113 Z2714 113),(R Z7016 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4192,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1407 u92 92),(R Z5283 u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6058 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2874,Z7260,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z557 107),Z4574,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,Z5464,Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z6658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),Z7537,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4942,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1802 43),(R Z5714 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2522,Z6870,Z2522,Z2522⟩,⟨Z3491,Z7783,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3831,Z35,Z35⟩,⟨(R u87 Z1185 87),(R (R Z5054 u124 124) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2021,Z5822,Z2021,Z2021⟩,⟨Z2770,Z7073,Z2770,Z2770⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5304 u124 124),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨Z2206,Z6218,Z2206,Z2206⟩,⟨(R u113 Z2930 113),(R Z7410 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4636,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,Z5495,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z6724 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3260,(R Z7587 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z992,Z4961,Z992,Z992⟩,⟨Z1860,Z5737,Z1860,Z1860⟩,⟨(R u113 Z2555 113),(R Z6896 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,Z7804,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3881,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u26 Z1255 26),Z5216,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2054,(R Z5848 u126 126),Z2054,Z2054⟩,⟨(R Z2813 u23 23),(R Z7144 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u8 Z366 8),Z4356,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1480,(R Z5370 u124 124),Z1480,Z1480⟩,⟨(R u107 Z2232 107),Z6434,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7455,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4692,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u88 (R u80 Z1665 80) 88),Z5665,(R u88 (R u80 Z1665 80) 88),(R u88 (R u80 Z1665 80) 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6779,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,Z7619,Z3322,Z3322⟩⟩,⟨⟨(R u88 Z1034 88),Z5003,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1885,(R Z5758 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2617 113),(R Z6942 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3656,(R Z7836 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4080,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5264,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2076,(R Z5871 u126 126),Z2076,Z2076⟩,⟨Z2840,Z7189,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z486 78),Z4520,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1520 26),Z5398,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2251 43),Z6594,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3073 u64 64),Z7479,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4922,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z5690 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z6830,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,(R Z7711 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1095,(R Z5019 u126 126),Z1095,Z1095⟩,⟨Z1950,Z5774,Z1950,Z1950⟩,⟨Z2673,(R Z6986 u70 70),Z2673,Z2673⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,Z5041,Z1139,Z1139⟩,⟨Z1990,(R Z5799 u124 124),Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z7023 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1411 u92 92),Z5287,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6078 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2880,Z7279,Z2880,Z2880⟩⟩,⟨⟨(R u28 Z579 28),(R Z4584 u126 126),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1582,Z5468,Z1582,Z1582⟩,⟨(R u109 Z2319 109),Z6676,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7552,Z3211,Z3211⟩⟩,⟨⟨(R Z962 u23 23),Z4946,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1827 107),Z5721,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z6874,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,Z7787,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1200 87),Z5197,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2028,(R Z5829 u124 124),Z2028,Z2028⟩,⟨(R Z2781 u126 126),(R Z7081 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z318,Z4280,Z318,Z318⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5309,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u43 Z2216 43),Z6314,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,Z7417,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z657 109),Z4648,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,(R Z5501 u126 126),Z1614,Z1614⟩,⟨(R u45 Z2337 45),(R (R Z6730 u64 64) u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3298,Z7600,Z3298,Z3298⟩⟩,⟨⟨Z999,Z4965,Z999,Z999⟩,⟨Z1866,(R Z5745 u126 126),Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z6902 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3615,(R Z7814 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1305 u90 90),Z5247,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2058 8),(R Z5855 u126 126),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2819,Z7152,Z2819,Z2819⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4368,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1497,Z5375,Z1497,Z1497⟩,⟨(R u107 Z2239 107),Z6498,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3002 43),Z7459,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z750,(R Z4702 u126 126),Z750,Z750⟩,⟨Z1678,(R Z5669 u124 124),Z1678,Z1678⟩,⟨(R Z2456 u64 64),Z6788,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3351,Z7627,Z3351,Z3351⟩⟩,⟨⟨(R Z1064 u23 23),Z5007,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1889,Z5762,Z1889,Z1889⟩,⟨Z2636,(R Z6950 u70 70),Z2636,Z2636⟩,⟨Z3675,Z7844,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4084,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5268,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2081,Z5986,Z2081,Z2081⟩,⟨Z2852,Z7196,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z503 78),Z4540,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1526 26),(R Z5410 u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u107 Z2272 107),(R Z6600 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3113 45),Z7484,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4928,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R Z5699 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z6850,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3433,Z7770,Z3433,Z3433⟩⟩,⟨⟨Z1103,Z5024,Z1103,Z1103⟩,⟨Z1959,Z5778,Z1959,Z1959⟩,⟨(R Z2678 u124 124),(R Z7002 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5046,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z1994 u70 70),(R Z5808 u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2748,(R (R Z7030 u64 64) u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z237 65),Z4232,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5291,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨Z2176,(R (R Z6100 u64 64) u70 70),Z2176,Z2176⟩,⟨(R u88 Z2885 88),(R Z7289 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u80 Z602 80),Z4604,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1591,Z5472,Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R Z6710 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3236 u64 64),Z7557,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z972,(R Z4950 u126 126),Z972,Z972⟩,⟨Z1837,Z5725,Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z6880 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3517,Z7791,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z5205 u124 124),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2046,(R (R Z5835 u124 124) u126 126),Z2046,Z2046⟩,⟨(R Z2785 u126 126),Z7098,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4304 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u28 Z1432 28),Z5317,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2223 43),Z6366,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2957,(R Z7422 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R u109 Z664 109),(R Z4664 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1618 87),(R Z5507 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),Z6739,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7604 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u28 Z1009 28),Z4994,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1875,Z5749,Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R Z6932 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,Z7819,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5254,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u8 Z2062 8),(R Z5861 u124 124),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u87 Z2823 87),Z7160,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z437 65),Z4484,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,(R Z5379 u124 124),Z1510,Z1510⟩,⟨(R u43 Z2243 43),Z6526,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3018 43),(R Z7467 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4716 u126 126),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5677 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6797,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3372,Z7698,Z3372,Z3372⟩⟩,⟨⟨(R u87 Z1070 87),Z5011,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1918 109),(R Z5766 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2646,(R Z6962 u70 70),Z2646,Z2646⟩,⟨Z3682,(R Z7852 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z176,Z4100,Z176,Z176⟩,⟨(R u26 Z1326 26),Z5272,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2089,Z6022,Z2089,Z2089⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7226 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4544 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1534,(R Z5416 u124 124),Z1534,Z1534⟩,⟨(R u45 Z2299 45),(R Z6626 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),(R Z7500 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u26 Z894 26),Z4932,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1778,(R (R Z5705 u124 124) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2514 113),Z6854,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,(R Z7775 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1113,Z5028,Z1113,Z1113⟩,⟨Z1965,Z5782,Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R Z7006 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5050,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2008,(R (R Z5814 u124 124) u126 126),Z2008,Z2008⟩,⟨Z2756,(R (R Z7035 u64 64) u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u8 Z251 8),(R Z4244 u124 124),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u28 Z1420 28),Z5299,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2201,Z6178,Z2201,Z2201⟩,⟨(R u49 Z2902 49),Z7405,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u87 Z1603 87),(R Z5485 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),(R Z6717 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3241,(R Z7563 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z982,Z4956,Z982,Z982⟩,⟨Z1853,(R Z5730 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z6888 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3525,(R Z7796 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1240 88),Z5211,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2050,Z5843,Z2050,Z2050⟩,⟨Z2793,Z7138,Z2793,Z2793⟩⟩,⟨⟨(R Z348 u72 72),Z4331,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1468,(R Z5360 u124 124),Z1468,Z1468⟩,⟨(R u107 Z2227 107),Z6406,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u26 Z2965 26),Z7442,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4684 u124 124),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5660 u124 124),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6755,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7611 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z1022 88),Z4998,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1879,Z5754,Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R Z6938 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,(R Z7829 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1314 26),Z5259,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2066,(R Z5867 u124 124),Z2066,Z2066⟩,⟨(R u87 Z2831 87),Z7165,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z459,(R Z4504 u124 124),Z459,Z459⟩,⟨Z1516,Z5384,Z1516,Z1516⟩,⟨(R u43 Z2247 43),Z6582,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),Z7475,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4728 u124 124),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1746,(R Z5684 u124 124),Z1746,Z1746⟩,⟨Z2482,(R Z6805 u64 64),Z2482,Z2482⟩,⟨Z3388,Z7703,Z3388,Z3388⟩⟩,⟨⟨Z1077,Z5015,Z1077,Z1077⟩,⟨(R u109 Z1931 109),Z5770,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2652,(R Z6967 u70 70),Z2652,Z2652⟩,Z3708⟩⟩,⟨⟨⟨Z183,(R Z4112 u124 124),Z183,Z183⟩,⟨(R u28 Z1365 28),Z5276,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R Z2099 u72 72),(R Z6036 u70 70),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u88 Z2870 88),(R Z7247 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u107 Z548 107),Z4560,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u78 Z1559 78),(R Z5451 u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2309 45),Z6637,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3153 u126 126),Z7533,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4936,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1782,Z5710,Z1782,Z1782⟩,⟨(R u113 Z2518 113),Z6863,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,Z7779,Z3465,Z3465⟩⟩,⟨⟨(R u88 Z1122 88),(R Z5033 u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1969,(R (R Z5786 u124 124) u126 126),Z1969,Z1969⟩,⟨(R u49 Z2700 49),(R Z7011 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1132 88),Z5038,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1981,Z5792,Z1981,Z1981⟩,⟨(R u113 Z2718 113),(R Z7018 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4196,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1408 u92 92),Z5284,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6066 u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u88 Z2875 88),Z7261,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u107 Z558 107),Z4576,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1576,Z5465,Z1576,Z1576⟩,⟨(R u109 Z2315 109),Z6666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),(R Z7538 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),Z4943,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1815 107),(R Z5715 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),Z6871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3495,Z7784,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1186 87),(R Z5055 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2022,Z5823,Z2022,Z2022⟩,⟨Z2772,Z7076,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z305 8),Z4268,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R Z5305 u126 126),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u43 Z2212 43),(R Z6230 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),Z7412,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4640 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1611,(R Z5496 u124 124),Z1611,Z1611⟩,⟨(R u45 Z2332 45),(R Z6725 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3261,Z7597,Z3261,Z3261⟩⟩,⟨⟨Z993,Z4962,Z993,Z993⟩,⟨Z1862,(R Z5740 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z6897 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3609,Z7805,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z1293,(R Z5219 u124 124),Z1293,Z1293⟩,⟨Z2055,(R (R Z5850 u124 124) u126 126),Z2055,Z2055⟩,⟨Z2815,Z7146,Z2815,Z2815⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4358 u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1489,Z5372,Z1489,Z1489⟩,⟨(R u107 Z2233 107),Z6438,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7456,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4696,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 Z1666 88),Z5666,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6784,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3325,(R Z7622 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z1039 u92 92),Z5004,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1886,(R Z5759 u126 126),Z1886,Z1886⟩,⟨Z2626,(R Z6943 u70 70),Z2626,Z2626⟩,⟨Z3658,(R Z7839 u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4081,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z5265 u124 124),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2077,(R (R Z5872 u124 124) u126 126),Z2077,Z2077⟩,⟨Z2841,Z7191,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z492 78),Z4524,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1521,(R Z5401 u126 126),Z1521,Z1521⟩,⟨(R u43 Z2252 43),(R Z6597 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3105,Z7480,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4925,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,(R Z5695 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z6833,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3397,(R Z7729 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z1100,Z5020,Z1100,Z1100⟩,⟨Z1953,Z5775,Z1953,Z1953⟩,⟨(R Z2675 u124 124),(R Z6990 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1146 u70 70),Z5043,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1991 u70 70),Z5802,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2731,(R Z7024 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),Z4220,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1412,Z5288,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6086 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2881 88),Z7281,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z587 u16 16),Z4588,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1584,Z5469,Z1584,Z1584⟩,⟨(R u109 Z2320 109),Z6682,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),Z7553,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z967 87),Z4947,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1828 107),(R Z5722 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z6875,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3501,Z7788,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5198,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2032,(R Z5830 u126 126),Z2032,Z2032⟩,⟨(R Z2782 u126 126),Z7086,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z326 u23 23),Z4284,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u28 (R u26 Z1429 26) 28),(R (R Z5310 u124 124) u126 126),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u43 Z2218 43),(R Z6346 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2947,Z7418,Z2947,Z2947⟩⟩,⟨⟨(R u109 Z659 109),Z4654,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1615 87),(R Z5503 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2356 109),Z6733,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3299,Z7601,Z3299,Z3299⟩⟩,⟨⟨(R u28 Z1003 28),Z4991,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1867,Z5746,Z1867,Z1867⟩,⟨(R u49 Z2578 49),(R Z6908 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3616,(R Z7816 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3962 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1306,Z5248,Z1306,Z1306⟩,⟨(R u8 Z2059 8),(R Z5857 u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2820 87),(R Z7157 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4470,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1499,Z5376,Z1499,Z1499⟩,⟨(R u107 Z2240 107),Z6506,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3005 43),(R Z7460 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4704 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5670 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),Z6789,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3352,(R Z7629 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z1065 u23 23),Z5008,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1890,Z5763,Z1890,Z1890⟩,⟨Z2639,(R Z6953 u70 70),Z2639,Z2639⟩,⟨Z3677,(R Z7845 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5269,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R Z2861 u64 64),Z7200,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4541 u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1528,Z5411,Z1528,Z1528⟩,⟨(R u107 Z2273 107),Z6605,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3115 45),(R Z7485 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4929,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1773,Z5701,Z1773,Z1773⟩,⟨(R u113 Z2511 113),Z6851,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,Z7771,Z3434,Z3434⟩⟩,⟨⟨Z1104,Z5025,Z1104,Z1104⟩,⟨Z1961,Z5779,Z1961,Z1961⟩,⟨(R Z2679 u124 124),(R Z7003 u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5047,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R Z1995 u70 70),(R Z5811 u124 124),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2749,(R Z7031 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z239 65),Z4236,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5293,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨(R u88 Z2886 88),(R Z7292 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u80 Z604 80),Z4608,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R Z1594 u23 23),Z5477,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2324 109),(R Z6712 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,Z7558,Z3237,Z3237⟩⟩,⟨⟨(R u87 Z979 87),Z4951,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1840,Z5727,Z1840,Z1840⟩,⟨(R u49 Z2532 49),(R Z6883 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3519,Z7792,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z5206 u126 126),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2047,(R Z5836 u124 124),Z2047,Z2047⟩,⟨(R Z2786 u126 126),Z7101,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4308 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u28 Z1433 28),(R Z5324 u124 124),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u43 Z2224 43),Z6374,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2958,Z7435,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4676,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1621,Z5653,Z1621,Z1621⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6740,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7606,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z1016 88),Z4995,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1876,(R (R Z5750 u124 124) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R Z6933 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,Z7821,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5255 u124 124),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2063,(R Z5863 u124 124),Z2063,Z2063⟩,⟨Z2827,Z7161,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z440 65),Z4492,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1513,(R Z5380 u126 126),Z1513,Z1513⟩,⟨(R u43 Z2244 43),(R Z6530 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),Z7468,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4722 u124 124) u126 126),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1731,(R Z5678 u126 126),Z1731,Z1731⟩,⟨(R u80 Z2479 80),Z6800,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3375,Z7699,Z3375,Z3375⟩⟩,⟨⟨(R u87 Z1071 87),Z5012,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1924 109),Z5767,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,(R Z6963 u70 70),Z2647,Z2647⟩,Z3683⟩⟩,⟨⟨⟨Z177,Z4104,Z177,Z177⟩,⟨(R u26 Z1327 26),Z5273,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2092,(R Z6026 u64 64),Z2092,Z2092⟩,⟨Z2867,Z7239,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z542 107),(R Z4546 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1537 26),Z5443,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2300 45),(R Z6628 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3147 109),Z7513,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z906,Z4933,Z906,Z906⟩,⟨Z1779,(R Z5706 u124 124),Z1779,Z1779⟩,⟨(R u113 Z2515 113),(R Z6855 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,Z7776,Z3462,Z3462⟩⟩,⟨⟨Z1114,Z5029,Z1114,Z1114⟩,⟨Z1966,(R Z5783 u124 124),Z1966,Z1966⟩,⟨(R u49 Z2688 49),(R Z7007 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5051 u124 124),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2017,(R Z5815 u124 124),Z2017,Z2017⟩,⟨Z2757,(R (R Z7036 u64 64) u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z260 8),(R Z4246 u126 126),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u28 Z1421 28),(R Z5300 u124 124),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2202,Z6182,Z2202,Z2202⟩,⟨(R u113 Z2921 113),Z7406,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4628,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1605,Z5488,Z1605,Z1605⟩,⟨(R u109 Z2328 109),(R Z6718 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3246,(R Z7566 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z986,Z4958,Z986,Z986⟩,⟨Z1856,Z5731,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z6892 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3533,Z7797,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1245 88),Z5212,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2051,(R Z5844 u124 124),Z2051,Z2051⟩,⟨Z2795,Z7139,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z354 8),Z4332,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1471,Z5363,Z1471,Z1471⟩,⟨(R u107 Z2228 107),Z6414,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7443 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4686 u126 126),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u88 (R u80 Z1659 80) 88),(R Z5661 u126 126),(R u88 (R u80 Z1659 80) 88),(R u88 (R u80 Z1659 80) 88)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6758,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3318,Z7612,Z3318,Z3318⟩⟩,⟨⟨(R u88 Z1027 88),(R Z4999 u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1882,Z5755,Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R Z6939 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,(R Z7831 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,Z4077,Z139,Z139⟩,⟨(R u26 Z1315 26),Z5260,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2067 8),(R Z5868 u126 126),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2832 87),(R Z7166 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4506 u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1517,(R Z5387 u124 124),Z1517,Z1517⟩,⟨(R u43 Z2248 43),Z6586,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),Z7476,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4730 u126 126),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1748,(R Z5685 u126 126),Z1748,Z1748⟩,⟨(R u49 Z2491 49),Z6809,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3392,(R Z7704 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u87 Z1082 87),Z5016,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1939,(R Z5771 u124 124),Z1939,Z1939⟩,⟨Z2664,(R Z6968 u70 70),Z2664,Z2664⟩,Z3710⟩⟩,⟨⟨⟨Z187,(R Z4114 u126 126),Z187,Z187⟩,⟨Z1371,Z5277,Z1371,Z1371⟩,⟨(R Z2100 u72 72),(R Z6044 u70 70),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2871,Z7257,Z2871,Z2871⟩⟩,⟨⟨(R u107 Z551 107),Z4568,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5454,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2310 45),Z6638,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3176,Z7534,Z3176,Z3176⟩⟩,⟨⟨Z932,Z4937,Z932,Z932⟩,⟨Z1784,Z5711,Z1784,Z1784⟩,⟨(R u113 Z2519 113),Z6867,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,Z7780,Z3467,Z3467⟩⟩,⟨⟨(R u88 Z1123 88),(R Z5034 u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1970,(R Z5787 u124 124),Z1970,Z1970⟩,⟨(R u113 Z2708 113),(R Z7012 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1134 88),(R Z5039 u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1983,(R Z5793 u124 124),Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z193 u72 72),Z4210,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1409 u92 92),Z5285,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6068 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2876 88),Z7263,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z559,(R Z4578 u124 124),Z559,Z559⟩,⟨Z1578,Z5466,Z1578,Z1578⟩,⟨(R u109 Z2316 109),(R Z6670 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,Z7540,Z3183,Z3183⟩⟩,⟨⟨(R Z959 u23 23),Z4944,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1818 107),Z5716,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),Z6872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,Z7785,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1187 87),(R Z5056 u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2025,(R Z5825 u124 124),Z2025,Z2025⟩,⟨Z2776,Z7077,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z309 8),Z4270,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R Z5307 u124 124),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u43 Z2213 43),(R Z6232 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),Z7414,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4642 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1612 87),Z5499,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2334 45),(R Z6727 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3262,Z7598,Z3262,Z3262⟩⟩,⟨⟨(R u28 Z997 28),(R Z4963 u124 124),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1863,(R Z5741 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z6898 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,(R Z7807 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1301 u90 90),(R Z5220 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2056 8),(R Z5851 u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2816,Z7147,Z2816,Z2816⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4360 u124 124),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1491,Z5373,Z1491,Z1491⟩,⟨(R u107 Z2234 107),Z6442,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7457,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4698 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1667 80),Z5667,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6786,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3328,Z7623,Z3328,Z3328⟩⟩,⟨⟨Z1042,Z5005,Z1042,Z1042⟩,⟨Z1887,Z5760,Z1887,Z1887⟩,⟨Z2628,(R Z6944 u70 70),Z2628,Z2628⟩,⟨Z3671,(R Z7841 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4082,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5266 u126 126),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2078,Z5962,Z2078,Z2078⟩,⟨Z2843,Z7193,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z496 78),Z4532,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1523,(R Z5405 u124 124),Z1523,Z1523⟩,⟨(R u107 Z2269 107),(R Z6598 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3108 45),(R Z7482 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4926,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,(R Z5696 u126 126),Z1769,Z1769⟩,⟨(R u113 Z2508 113),Z6848,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3399,(R Z7732 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z1101,Z5021,Z1101,Z1101⟩,⟨Z1955,(R Z5776 u124 124),Z1955,Z1955⟩,⟨(R Z2676 u124 124),(R (R Z6991 u64 64) u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5044 u124 124),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R Z1992 u70 70),(R Z5804 u124 124),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2734,(R (R Z7026 u64 64) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z4224,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R Z5289 u124 124),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨Z2155,(R Z6094 u70 70),Z2155,Z2155⟩,⟨(R u88 Z2882 88),(R Z7282 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u80 Z592 80),Z4592,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1585,(R Z5470 u124 124),Z1585,Z1585⟩,⟨(R u109 Z2321 109),Z6694,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),Z7554,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,Z4948,Z970,Z970⟩,⟨(R u107 Z1830 107),(R Z5723 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),Z6876,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,Z7789,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5201,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2043,Z5831,Z2043,Z2043⟩,⟨Z2783,Z7087,Z2783,Z2783⟩⟩,⟨⟨(R u87 Z340 87),Z4296,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u28 Z1430 28),(R Z5311 u124 124),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2221 43),(R Z6348 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2949,Z7419,Z2949,Z2949⟩⟩,⟨⟨(R u109 Z660 109),Z4656,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1616 87),(R Z5504 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2357 109),Z6734,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3310,Z7602,Z3310,Z3310⟩⟩,⟨⟨(R u28 Z1004 28),Z4992,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1870,(R Z5747 u124 124),Z1870,Z1870⟩,⟨(R u49 Z2579 49),(R Z6915 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3618,(R Z7817 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5249,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2060,(R Z5858 u126 126),Z2060,Z2060⟩,⟨Z2821,Z7158,Z2821,Z2821⟩⟩,⟨⟨Z406,Z4476,Z406,Z406⟩,⟨Z1503,Z5377,Z1503,Z1503⟩,⟨(R u107 Z2241 107),Z6514,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3007 43),Z7462,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u80 Z758 80),Z4708,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5671,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6790,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3357,(R Z7632 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z1067,(R Z5009 u124 124),Z1067,Z1067⟩,⟨(R u45 Z1892 45),Z5764,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2640,(R (R Z6958 u64 64) u70 70),Z2640,Z2640⟩,⟨Z3679,(R Z7848 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z165,Z4092,Z165,Z165⟩,⟨(R u26 Z1324 26),Z5270,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2086,Z5996,Z2086,Z2086⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7201 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z512,(R Z4542 u124 124),Z512,Z512⟩,⟨(R u26 Z1530 26),(R Z5412 u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2275 107),Z6606,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3121 45),(R Z7488 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4930,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R Z5702 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z6852,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3437,Z7772,Z3437,Z3437⟩⟩,⟨⟨Z1105,(R Z5026 u124 124),Z1105,Z1105⟩,⟨Z1962,(R Z5780 u124 124),Z1962,Z1962⟩,⟨(R Z2680 u124 124),(R Z7004 u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z5048 u124 124),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1996,(R Z5812 u126 126),Z1996,Z1996⟩,⟨Z2750,(R Z7032 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z244 u70 70),Z4240,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u28 Z1418 28),(R Z5296 u126 126),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2178,(R Z6166 u64 64),Z2178,Z2178⟩,⟨Z2887,Z7398,Z2887,Z2887⟩⟩,⟨⟨(R u80 Z609 80),(R Z4612 u124 124),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1599,(R Z5478 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2325 109),(R Z6713 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3238,(R Z7560 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u87 Z980 87),Z4954,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1849,Z5728,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z6886 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3521,(R Z7793 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5207,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2048,Z5838,Z2048,Z2048⟩,⟨Z2787,(R Z7106 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z345 87),Z4329,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1466,Z5353,Z1466,Z1466⟩,⟨(R u43 Z2225 43),Z6386,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2959 26),Z7436,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4680,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1625,Z5655,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6742,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3314 u126 126),Z7607,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1018,Z4996,Z1018,Z1018⟩,⟨Z1877,(R Z5751 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z6935 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,(R Z7822 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4073,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1312 26),Z5257,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u8 Z2064 8),(R Z5864 u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2828 87),(R Z7162 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1514,Z5381,Z1514,Z1514⟩,⟨(R u43 Z2245 43),Z6574,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3041 107),(R Z7473 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4724 u124 124) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1742,Z5680,Z1742,Z1742⟩,⟨(R u80 Z2480 80),Z6801,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3378,Z7700,Z3378,Z3378⟩⟩,⟨⟨(R u87 Z1072 87),Z5013,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1925 109),Z5768,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,(R Z6965 u70 70),Z2648,Z2648⟩,Z3684⟩⟩,⟨⟨⟨Z181,Z4108,Z181,Z181⟩,⟨Z1360,(R Z5274 u124 124),Z1360,Z1360⟩,⟨(R Z2097 u72 72),(R Z6028 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2868,Z7240,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z545 107),Z4550,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u78 Z1548 78),Z5444,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2301 45),Z6630,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3150 109),Z7531,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z921,(R Z4934 u124 124),Z921,Z921⟩,⟨Z1780,Z5708,Z1780,Z1780⟩,⟨(R u113 Z2516 113),Z6857,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,Z7777,Z3463,Z3463⟩⟩,⟨⟨Z1115,Z5031,Z1115,Z1115⟩,⟨Z1967,(R Z5784 u126 126),Z1967,Z1967⟩,⟨(R u49 Z2694 49),(R (R Z7008 u64 64) u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5052 u126 126),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2018,Z5818,Z2018,Z2018⟩,⟨Z2759,Z7068,Z2759,Z2759⟩⟩,⟨⟨(R u8 Z263 8),(R Z4248 u126 126),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u28 Z1422 28),(R Z5301 u126 126),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2203,Z6206,Z2203,Z2203⟩,⟨(R u113 Z2924 113),Z7407,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4630,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1607 87),(R Z5491 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2329,(R Z6722 u70 70),Z2329,Z2329⟩,⟨Z3252,Z7579,Z3252,Z3252⟩⟩,⟨⟨Z989,Z4959,Z989,Z989⟩,⟨Z1858,Z5734,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z6893 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,(R Z7802 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5213,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2052,(R Z5845 u126 126),Z2052,Z2052⟩,⟨(R Z2809 u23 23),Z7140,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z357 8),Z4340,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1475,Z5366,Z1475,Z1475⟩,⟨(R u107 Z2229 107),Z6422,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7453,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4688 u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u88 Z1660 88),Z5662,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6762,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3319,(R Z7617 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u88 Z1028 88),(R Z5000 u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1883,Z5756,Z1883,Z1883⟩,⟨(R u113 Z2614 113),(R Z6940 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3653,(R Z7832 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,⟨(R u26 Z1316 26),Z5261,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2068 8),(R (R Z5869 u124 124) u126 126),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2833 87),(R Z7169 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u26 Z475 26),Z4512,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1518,Z5390,Z1518,Z1518⟩,⟨(R u43 Z2249 43),Z6588,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3047 u124 124),Z7477,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4732 u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1754,Z5688,Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z6812,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3393,Z7706,Z3393,Z3393⟩⟩,⟨⟨(R u87 Z1083 87),Z5017,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1943,(R Z5772 u126 126),Z1943,Z1943⟩,⟨Z2666,(R (R Z6970 u64 64) u70 70),Z2666,Z2666⟩,Z3712⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4116 u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1397,Z5279,Z1397,Z1397⟩,⟨(R Z2101 u72 72),(R Z6046 u70 70),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2872,Z7258,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z554 107),Z4570,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,(R Z5461 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z6646,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3179 u64 64),Z7535,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4940,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1789 43),Z5712,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R Z6868 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3488,(R Z7781 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u88 Z1125 88),Z5035,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1972,(R Z5788 u126 126),Z1972,Z1972⟩,⟨(R u113 Z2712 113),(R Z7013 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31431 ok31431)
