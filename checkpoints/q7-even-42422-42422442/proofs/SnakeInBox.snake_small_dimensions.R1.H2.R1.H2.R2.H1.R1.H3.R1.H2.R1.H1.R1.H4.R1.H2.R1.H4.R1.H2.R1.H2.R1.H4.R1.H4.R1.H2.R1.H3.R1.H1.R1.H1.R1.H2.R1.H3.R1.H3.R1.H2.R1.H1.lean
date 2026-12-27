import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s13325 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 738678308946083848) (lf 90117) (lf 90117)) (lf 134702322573477) (lf 1925351) (lf 105563317338136)) (node (lf 1155085) (lf 1613893) (lf 62129856913457) (lf 100067638165556)) (node (lf 99516071190675) (lf 8781650092566125297806) (lf 1974497) (lf 138554572243056)) (node (lf 123708011454623) (lf 1630359) (lf 3490133) (lf 1099000914021089292))) (node (node (node (lf 4630618117) (lf 855777398426681386) (lf 4630618117) (lf 4630618117)) (lf 1107989974220062870) (lf 16443547845) (lf 9297978751853001097240)) (node (lf 87420906365063) (lf 1646665) (lf 8255348851) (lf 123158724870216)) (node (lf 10268893331) (lf 53331750395921) (lf 3522833) (lf 8264979114614571089974)) (node (lf 12215181446) (lf 1777817) (lf 3285391) (lf 122606687879206))) (node (node (lf 2617368583) (lf 1126002723126591642) (lf 16175145189) (lf 138549069316126)) (node (lf 10035389090457605750796) (lf 8560262142083443769480) (lf 139104664330421) (lf 102266795671606)) (node (lf 972865490711134356) (lf 8855446076609772716176) (lf 3326245) (lf 7600977402648716738632)) (node (lf 96768433094796) (lf 9224371956932425629850) (lf 3506559) (lf 1004399485067329574))) (node (node (lf 900803497552822404) (lf 106115691405495) (lf 16980418765) (lf 9297978755151535980574)) (node (lf 97317584773257) (lf 12249052440094493409292) (lf 16980599027) (lf 113262583201856)) (node (lf 1302559) (lf 729111) (lf 3408193) (lf 1071979315988381704)) (node (lf 133603213631667) (lf 1827023) (lf 8264979093723850162192) (lf 1044957720908464176)))) (node (node (node (node (lf 1106053) (lf 855771899526365196) (lf 1106053) (lf 1106053)) (lf 134152566751396) (lf 7047258181) (lf 123155503644696)) (node (lf 9887797105876965343236) (lf 11953940565910847266820) (lf 1657386792661942320) (lf 113261912113206)) (node (lf 117108257235077) (lf 53331750412365) (lf 3162371) (lf 7084387492795500675124)) (node (lf 1008894837821472912) (lf 5973385289) (lf 3318163) (lf 1004399483456716814))) (node (node (node (lf 9463472261) (lf 1098976176351641650) (lf 9463472261) (lf 9463472261)) (lf 1531963) (lf 7449944167) (lf 8264979098121896673304)) (node (lf 927820697673220230) (lf 57729259970569) (lf 2007157) (lf 131955220676686)) (node (lf 10671546515) (lf 62128917192721) (lf 3424537) (lf 9298086854736732602422)) (node (lf 163834346553387) (lf 1007643) (lf 3195253) (lf 122609506451536))) (node (node (lf 11208351879) (lf 532533) (lf 1958123) (lf 105563719991326)) (node (lf 88520417992845) (lf 12175328513094859710474) (lf 2023667) (lf 113261912113206)) (node (lf 253979) (lf 1990867) (lf 3162411) (lf 9298167931624653324364)) (node (lf 167133284139057) (lf 794717) (lf 86871082516496) (lf 1071979318001647654))) (node (node (lf 1006739467) (lf 864796144299327646) (lf 1135039063198040268) (lf 9298167906335885885470)) (node (lf 7674638256168252850316) (lf 14832738501) (lf 16846250171) (lf 116561655005256)) (node (lf 1288063580368977934) (lf 12618104419557378146326) (lf 3260741) (lf 122606285062156)) (node (lf 1482805) (lf 193520556802136) (lf 6715326495137909162008) (lf 1071979318806954034)))) (node (node (node (node (lf 1204359) (lf 87970862792724) (lf 1204359) (lf 1204359)) (lf 93696104730989123407855638) (lf 6778560549) (lf 6862999526919656341528)) (node (lf 918813498284261508) (lf 1026937276696404100) (lf 16175194321) (lf 123157785346106)) (node (lf 954846693886673028) (lf 62127843434569) (lf 3293443) (lf 9297996781644673400884)) (node (lf 160532187619332) (lf 5973286937) (lf 3473761) (lf 1004417075643023374))) (node (node (node (lf 13221601413) (lf 1071961175657136190) (lf 13221601413) (lf 13221601413)) (lf 105015911276715) (lf 16577798375) (lf 9298167903037351002136)) (node (lf 1187857) (lf 128106595147913) (lf 13724936101522781798452) (lf 102266661453876)) (node (lf 12282159239) (lf 114912724066449) (lf 3473695) (lf 8265060181606887161914)) (node (lf 128655344099466) (lf 2056413) (lf 3219847) (lf 1004399484933111844))) (node (node (lf 1122313) (lf 4362592315) (lf 16040943787) (lf 116558836432926)) (node (lf 97316511015049) (lf 13893197963) (lf 16577781943) (lf 138550679928886)) (node (lf 3959676955) (lf 102762974726248130400632852) (lf 3211569) (lf 1004384089891045384)) (node (lf 16174817457) (lf 761933) (lf 123154966773776) (lf 1004417077522071594))) (node (node (lf 2885902347) (lf 4362592313) (lf 7584211023) (lf 1572928)) (node (lf 10134659219) (lf 43435743043599) (lf 2072821) (lf 123158993305676)) (node (lf 8191210140627843104910) (lf 2023641) (lf 3162443) (lf 1004399483322499084)) (node (lf 7852171315) (lf 843877) (lf 1245208) (lf 127558314950712)))) (node (node (node (node (lf 872488965) (lf 90170691354660) (lf 872488965) (lf 872488965)) (lf 855784546461073558) (lf 15638241445) (lf 8855247886883911794712)) (node (lf 9961593089371192508422) (lf 13893181639) (lf 16175145169) (lf 123158187999296)) (node (lf 3691192343) (lf 62127843434513) (lf 3178765) (lf 8855364995867386429492)) (node (lf 15369412773) (lf 14564368537) (lf 3162467) (lf 1004399483859370004))) (node (node (lf 1105927) (lf 855786745484361882) (lf 15503777959) (lf 102265185058846)) (node (lf 44533509398543) (lf 128107132035209) (lf 16980549845) (lf 116560312827956)) (node (lf 10330573028832560988180) (lf 8855446076609906966728) (lf 3195173) (lf 9298113878533520130106)) (node (lf 1400973) (lf 1826971) (lf 3359103) (lf 1004417077119418404))) (node (node (lf 84122371432581) (lf 34638576148511) (lf 2072811) (lf 6715425577628246376478)) (node (lf 97316510998665) (lf 12249052440094493458500) (lf 1024123) (lf 116560715481146)) (node (lf 12550627475) (lf 9003002018649834406036) (lf 3359031) (lf 1004396184519131144)) (node (lf 11289920815357093109778) (lf 14832804045) (lf 112159850332176) (lf 1004407182319927344))) (node (node (lf 11476787339) (lf 106115691323553) (lf 131957436268750) (lf 1736788)) (node (lf 1677893651) (lf 131405666967695) (lf 210014640652350) (lf 123159530176596)) (node (lf 106113677910169) (lf 1827015) (lf 3359055) (lf 1004410478438940684)) (node (lf 3557072917) (lf 942183) (lf 138548666662936) (lf 1099000917779185732))))) (node (node (node (node (node (lf 155653) (lf 765699906710355976) (lf 155653) (lf 155653)) (lf 134702322573461) (lf 1990887) (lf 112160387203096)) (node (lf 5167489035) (lf 46734412161093) (lf 62129856716849) (lf 131953475846196)) (node (lf 117108257235091) (lf 8781650092566125265038) (lf 1974465) (lf 6863008549512073887796)) (node (lf 106113677861009) (lf 2023575) (lf 3359063) (lf 122606285078542))) (node (node (node (lf 2483200005) (lf 96767761121328) (lf 2483200005) (lf 2483200005)) (lf 31339772813337) (lf 16443547813) (lf 7379535382582227583000)) (node (lf 113809185431687) (lf 40136939708425) (lf 7852679219) (lf 113263388508236)) (node (lf 10671562903) (lf 62127843418129) (lf 3424531) (lf 9297996782744185028662)) (node (lf 15436529831) (lf 761931) (lf 3457393) (lf 122606956314666))) (node (node (lf 9597689991) (lf 532539) (lf 16175145161) (lf 98966650126366)) (node (lf 10035389090457605750792) (lf 1663051) (lf 9298262528114529304756) (lf 105565330604086)) (node (lf 972861642219094152) (lf 696403) (lf 3162407) (lf 8265060189303468556360)) (node (lf 1450033) (lf 6510321749) (lf 3539327) (lf 1004410480183771174))) (node (node (lf 900803498022609030) (lf 106115691405471) (lf 2072805) (lf 8264979101420431556638)) (node (lf 114909770817673) (lf 13758980293) (lf 16980599019) (lf 131954281152576)) (node (lf 1288046537603203086) (lf 974919) (lf 3440961) (lf 1099000913752653832)) (node (lf 1089971177462849682) (lf 1826975) (lf 86871619387416) (lf 1071979318672736304)))) (node (node (node (node (lf 1138821) (lf 855771899660582926) (lf 1138821) (lf 1138821)) (lf 134152566751380) (lf 7047258149) (lf 131951596797976)) (node (lf 9731940491) (lf 117111747322053) (lf 1657386792259289136) (lf 123157516910646)) (node (lf 117110136316053) (lf 62127843434573) (lf 3195139) (lf 7527109350565335220276)) (node (lf 1008911880453079192) (lf 5973385241) (lf 3375457) (lf 122605076414478))) (node (node (node (lf 10000343173) (lf 104464342564920) (lf 10000343173) (lf 10000343173)) (lf 4228341803) (lf 7047274535) (lf 8855274908481676066840)) (node (lf 927828394321764490) (lf 57729796874249) (lf 68727329415253) (lf 131956428636256)) (node (lf 12282159251) (lf 114912858317001) (lf 3391773) (lf 9298167919530025418806)) (node (lf 163834346430474) (lf 12765696388744587329562) (lf 3252619) (lf 130856850292846))) (node (node (lf 13355835527) (lf 1024065) (lf 2056427) (lf 109961766567966)) (node (lf 97316511015053) (lf 13893214411) (lf 2023655) (lf 116560447045686)) (node (lf 221203) (lf 1728659) (lf 3195179) (lf 8855446074954330406990)) (node (lf 167133284016144) (lf 6241820749) (lf 1179664) (lf 1004399485335765034))) (node (node (lf 2885787659) (lf 105565935583390) (lf 1957999) (lf 1474612)) (node (lf 7674638256168252850312) (lf 13758931085) (lf 2072701) (lf 123158724870216)) (node (lf 10551816850382935736334) (lf 1777875) (lf 3293509) (lf 1004392886252634124)) (node (lf 3825639475) (lf 193520556802128) (lf 7379409281792660979736) (lf 122608297689144)))) (node (node (node (node (lf 1204363) (lf 855771900063236116) (lf 1204363) (lf 1204363)) (lf 93696104730989123407757334) (lf 1908965) (lf 7527082313574408159256)) (node (lf 1171471) (lf 1026937276964839556) (lf 16175194321) (lf 138550948364346)) (node (lf 954862087049461892) (lf 44535523123217) (lf 3178761) (lf 9298023803242437673012)) (node (lf 160535408967717) (lf 15101272277) (lf 3490145) (lf 1044957718626762766))) (node (node (lf 11074183301) (lf 105015911211163) (lf 15638257863) (lf 1294366)) (node (lf 9346855575561) (lf 128107132035269) (lf 16980549875) (lf 105565196386356)) (node (lf 1253401) (lf 123709085556881) (lf 3490079) (lf 9298077849736501100602)) (node (lf 11879669925) (lf 1810587) (lf 3391869) (lf 122606552809508))) (node (node (lf 40133852274697) (lf 35738356211743) (lf 15772246187) (lf 123155906297886)) (node (lf 97317584773263) (lf 1053955576194228362) (lf 2007273) (lf 105565599039546)) (node (lf 10671579283) (lf 134704470204565) (lf 3244337) (lf 122606285029384)) (node (lf 16174686353) (lf 1024093) (lf 131951059927056) (lf 1044957720505810986))) (node (node (lf 5033517067) (lf 4362592305) (lf 7449927759) (lf 1638472)) (node (lf 10403094675) (lf 12322920481182758551622) (lf 210014909153390) (lf 138552156323916)) (node (lf 8191210140627843072142) (lf 1777815) (lf 3375437) (lf 1004400582834143244)) (node (lf 3825639461) (lf 876645) (lf 102264782405656) (lf 130856849883192)))) (node (node (node (node (lf 2483101701) (lf 855774099891798052) (lf 2483101701) (lf 2483101701)) (lf 1107989974220161190) (lf 2007269) (lf 9297969744653746339864)) (node (lf 9961593097067773902854) (lf 15503794375) (lf 1974481) (lf 138551351017536)) (node (lf 2080563219) (lf 62127843418185) (lf 3244301) (lf 9298167918430513791028)) (node (lf 125356406513796) (lf 1843417) (lf 3228003) (lf 1004410478975811604))) (node (node (lf 1006706695) (lf 1126004372998078634) (lf 1908841) (lf 105563719991326)) (node (lf 26939175837705) (lf 8560262142083443769540) (lf 16980549813) (lf 123157382692916)) (node (lf 10330573028832560988168) (lf 8265082710607389065360) (lf 3227941) (lf 8855446063959214129210)) (node (lf 1450149) (lf 2056395) (lf 3383707) (lf 1044957720103157796))) (node (node (lf 110511187435657) (lf 4228341815) (lf 1925325) (lf 8264952079822667284510)) (node (lf 114908697043081) (lf 100344237589254090412032012) (lf 1007731) (lf 123157785346106)) (node (lf 12550627467) (lf 9002984002601856041108) (lf 3277113) (lf 1004399483054063624)) (node (lf 102816619602099) (lf 16980353237) (lf 138548129792016) (lf 950367285326413872))) (node (node (lf 13624270987) (lf 12953575601) (lf 131957436235982) (lf 1835104)) (node (lf 3556974613) (lf 113813078204559) (lf 2072817) (lf 138552693194836)) (node (lf 123705863954585) (lf 2023647) (lf 3408207) (lf 1004417075508805644)) (node (lf 7852171301) (lf 1594336947366314084) (lf 98966247473176) (lf 1071979320820219984))))) (node (node (node (node (node (lf 90119) (lf 855771899257929736) (lf 90119) (lf 90119)) (lf 134702322458773) (lf 133056612319460) (lf 113259898847256)) (node (lf 5167521805) (lf 46734412128261) (lf 62129454063665) (lf 138550545711156)) (node (lf 117110136283283) (lf 8781650092016033906830) (lf 1843393) (lf 7527091336166825705524)) (node (lf 123708011454617) (lf 9076798002143725928598) (lf 3359067) (lf 1004392886386851854))) (node (node (node (lf 4630683653) (lf 855780696961564720) (lf 4630683653) (lf 4630683653)) (lf 35737953558553) (lf 15369543845) (lf 7527109335172172431384)) (node (lf 113810124972175) (lf 57729796874309) (lf 16443662515) (lf 123158993305676)) (node (lf 10268893319) (lf 62128917192777) (lf 3375385) (lf 9298059833138968330294)) (node (lf 15436406918) (lf 1007691) (lf 3482023) (lf 122607358967856))) (node (node (lf 11208302727) (lf 483381) (lf 1080992019110461640) (lf 100066161770526)) (node (lf 10035389090457605734408) (lf 5302231115) (lf 974951) (lf 109963377180726)) (node (lf 972865490711134344) (lf 679955) (lf 3211559) (lf 8265069196502723313736)) (node (lf 62126769446929) (lf 6510321741) (lf 83572547584016) (lf 1004417077253636134))) (node (node (lf 900803498022609028) (lf 106115691372703) (lf 1876173) (lf 8265042151815214858270)) (node (lf 114910844690577) (lf 14027432133) (lf 16980598971) (lf 138551351017536)) (node (lf 1288063580369010710) (lf 581655) (lf 3547567) (lf 1004380791624548364)) (node (lf 1089973376486105234) (lf 1843297) (lf 86871619387416) (lf 1099000916437008432)))) (node (node (node (node (lf 1204357) (lf 738678309751390228) (lf 1204357) (lf 1204357)) (lf 134152566636692) (lf 7852564549) (lf 138548666662936)) (node (lf 9731940485) (lf 954875284611965060) (lf 16175194345) (lf 105565599039546)) (node (lf 117110136283269) (lf 44535523155985) (lf 3227907) (lf 8264979113515059462196)) (node (lf 1008911880453079184) (lf 6510288969) (lf 3408225) (lf 1004407180038225934))) (node (node (node (lf 11074084997) (lf 134151156957240) (lf 11074084997) (lf 11074084997)) (lf 3959840811) (lf 7449927719) (lf 9297996766251510611992)) (node (lf 927828394321764486) (lf 99135164195684672269221896) (lf 68727329300565) (lf 138553498501216)) (node (lf 10671546503) (lf 114912858284177) (lf 3359007) (lf 8265042167208377647162)) (node (lf 12550758539) (lf 1827037) (lf 3449251) (lf 1004393987374891044))) (node (node (lf 11208417415) (lf 1024053) (lf 1925323) (lf 112160789856286)) (node (lf 114908697059469) (lf 13758980235) (lf 2023607) (lf 123157516910646)) (node (lf 221195) (lf 1744981) (lf 3244331) (lf 1004379691844468744)) (node (lf 1369155863667154960) (lf 8389369941) (lf 112159850332176) (lf 1004407181917274154))) (node (node (lf 5033271307) (lf 105565935550622) (lf 7584211051) (lf 1490998)) (node (lf 7674638256168252833928) (lf 8117504253868195217548) (lf 8389566557) (lf 131954818023496)) (node (lf 8191075032088930599054) (lf 1827033) (lf 3162439) (lf 1004393985764278284)) (node (lf 3557187621) (lf 193520556769360) (lf 8855148807692109463576) (lf 122608700391480)))) (node (node (node (node (lf 80273610948740) (lf 1098966279941685268) (lf 80273610948740) (lf 80273610948740)) (lf 105015642841255) (lf 16443580645) (lf 7600869289869380583448)) (node (lf 43432789811215) (lf 5302198343) (lf 16175194289) (lf 109964048269376)) (node (lf 2080579607) (lf 62128917192783) (lf 3211529) (lf 8855337974269622157364)) (node (lf 160535408844804) (lf 14564368585) (lf 3514795) (lf 1071979316391034894))) (node (node (lf 13221666949) (lf 138001528610987) (lf 15638257831) (lf 98966650126366)) (node (lf 44531361898509) (lf 128107668906181) (lf 16443662517) (lf 112162266251316)) (node (lf 31337759285257) (lf 123709085524113) (lf 3522847) (lf 9298086856935755857978)) (node (lf 1450155) (lf 1827019) (lf 3416479) (lf 1004407181514620964))) (node (node (lf 9740205138888510980100) (lf 4362592311) (lf 1974507) (lf 131951999451166)) (node (lf 114909770817679) (lf 1679437) (lf 135256306680024) (lf 112162668904506)) (node (lf 10671579275) (lf 9003002018649834406084) (lf 3195187) (lf 1004392885984198664)) (node (lf 132504104607889) (lf 15101305045) (lf 100065222246416) (lf 1071979318270083114))) (node (node (lf 9597722763) (lf 4362543153) (lf 1080995317913796814) (lf 1671244)) (node (lf 12013707411) (lf 12322920481182758551566) (lf 210014909153342) (lf 123159127523406)) (node (lf 8191210140077751713934) (lf 1728711) (lf 3391821) (lf 122604942196748)) (node (lf 3825639445) (lf 942181) (lf 112160387203096) (lf 1004417078864248894)))) (node (node (node (node (lf 4630585349) (lf 1098968479770247204) (lf 4630585349) (lf 4630585349)) (lf 1107989974220161174) (lf 1876165) (lf 6863008534118911098904)) (node (lf 87420906365067) (lf 15503843527) (lf 16175145169) (lf 112163608428616)) (node (lf 2080563207) (lf 44535388905489) (lf 3211535) (lf 7379535399074901999670)) (node (lf 161631833481222) (lf 1777865) (lf 3309923) (lf 1044957719029415956))) (node (node (lf 2617319431) (lf 1126004372998078618) (lf 13282160193960349040712) (lf 116558836432926)) (node (lf 44531361882121) (lf 7969930299079227113608) (lf 16443547861) (lf 131953475846196)) (node (lf 88520954912905) (lf 8855446076609906966672) (lf 3260709) (lf 9298167921729048674362)) (node (lf 1450125) (lf 1663131) (lf 3408255) (lf 1071979317867429924))) (node (node (lf 684626317392527492) (lf 4228341791) (lf 1974501) (lf 9297969747952281223198)) (node (lf 97317584773261) (lf 12248998395249496195084) (lf 1007723) (lf 131953878499386)) (node (lf 172045) (lf 9003002017000365523092) (lf 3350935) (lf 1004417075240370184)) (node (lf 133602945179827) (lf 1135030266232471756) (lf 8855247882485865283600) (lf 1004410480854859824))) (node (node (lf 13624500363) (lf 12953575585) (lf 131407344877774) (lf 1966192)) (node (lf 5704458261) (lf 8781650092566125297862) (lf 2072801) (lf 131956428636256)) (node (lf 106113677910161) (lf 1826967) (lf 3457359) (lf 1044957718492545036)) (node (lf 7852171285) (lf 1892581) (lf 100065759117336) (lf 1071984269629177960))))) (node (node (node (node (node (lf 1161938600137375748) (lf 765699906978791436) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 99517749035156) (lf 1876069) (lf 116558433779736)) (node (lf 5167489029) (lf 11953940561512800755716) (lf 1657386792662138960) (lf 102266795671606)) (node (lf 99516071190661) (lf 1712209) (lf 138554573062336) (lf 8264961099116549947444)) (node (lf 123708011454609) (lf 6510288981) (lf 3391835) (lf 1004393985898496014))) (node (node (node (lf 4630814725) (lf 97867272749106) (lf 4630814725) (lf 4630814725)) (lf 1405158271937314840) (lf 1892455) (lf 7600896311467144855576)) (node (lf 7600770206283894702214) (lf 44535120437257) (lf 9224480056519836713138) (lf 123159127523406)) (node (lf 12282175639) (lf 53331750363153) (lf 3408153) (lf 9298077847537477845046)) (node (lf 163831125205002) (lf 614427) (lf 3178869) (lf 122608298491966))) (node (node (lf 13355786375) (lf 1024059) (lf 7449960491) (lf 102265185058846)) (node (lf 79724190736521) (lf 7181295691) (lf 974903) (lf 112162400469046)) (node (lf 972865490711117960) (lf 1745107) (lf 3227943) (lf 8265069198701746569292)) (node (lf 167130062790672) (lf 8389402717) (lf 6862873421732043227152) (lf 1044957720237375526))) (node (node (lf 1138699) (lf 105015911309471) (lf 2072781) (lf 8265060166213724373022)) (node (lf 6493974569610265067656) (lf 14027432077) (lf 16846315707) (lf 113263120072776)) (node (lf 1288063580369010702) (lf 974871) (lf 3227973) (lf 1004384090159480844)) (node (lf 1089973376620322962) (lf 1585320401323098192) (lf 6641539518842936737816) (lf 1004410480989077554)))) (node (node (node (node (lf 1138823) (lf 801728704534691860) (lf 1138823) (lf 1138823)) (lf 1499191) (lf 7852564517) (lf 6715425574329711493144)) (node (lf 13758505101) (lf 1026932878649892996) (lf 1974511) (lf 116560715481146)) (node (lf 810731505810817156) (lf 53331750412361) (lf 3252619) (lf 8855274923874838855732)) (node (lf 1008911880453030032) (lf 6510288921) (lf 3440993) (lf 1004410478573158414))) (node (node (node (lf 13221568645) (lf 936853186835775550) (lf 13221568645) (lf 13221568645)) (lf 8254873643) (lf 6912794663) (lf 8265042148516679974936)) (node (lf 927828394254614662) (lf 128106595147973) (lf 68727329169461) (lf 100067638165556)) (node (lf 12282224791) (lf 123709085573265) (lf 3408159) (lf 9298059835337991585850)) (node (lf 15772115115) (lf 1810635) (lf 3187075) (lf 1004396186398179364))) (node (node (lf 13356032135) (lf 1564735) (lf 1925291) (lf 113260301500446)) (node (lf 88520417992841) (lf 15772278987) (lf 16577880247) (lf 131953610063926)) (node (lf 483355) (lf 102762089264516544363790356) (lf 3178801) (lf 1004380791356112904)) (node (lf 12953460881) (lf 761941) (lf 113259361976336) (lf 1004410480452206634))) (node (node (lf 2885804043) (lf 1581121) (lf 7584211047) (lf 1523770)) (node (lf 82814444134824463330082835) (lf 61028331806735) (lf 1711436586065756252) (lf 138551887888456)) (node (lf 8191210140627843104918) (lf 1777863) (lf 3424585) (lf 1004396184787566604)) (node (lf 3557187605) (lf 8302034753247350751392) (lf 9297870665461944008728) (lf 122609505796152)))) (node (node (node (node (lf 1089541) (lf 801730904363253796) (lf 1089541) (lf 1089541)) (lf 105015642841239) (lf 15638241477) (lf 8264952076524132401176)) (node (lf 43432789794823) (lf 12027736546106405347334) (lf 1974505) (lf 113262583201856)) (node (lf 1677910023) (lf 53331750412305) (lf 3293449) (lf 8855355988668131672116)) (node (lf 12148056197) (lf 1777877) (lf 3539297) (lf 1004396185324437524))) (node (node (lf 13221798021) (lf 102816351084699) (lf 16040911015) (lf 100066161770526)) (node (lf 26939175854089) (lf 128106595131529) (lf 139104664576213) (lf 113261777895476)) (node (lf 10330573011789929414664) (lf 132505178546321) (lf 3178789) (lf 8265096210403906191418)) (node (lf 1400997) (lf 2056415) (lf 3506557) (lf 1004410480049553444))) (node (node (lf 84122371432583) (lf 4362592287) (lf 16980467917) (lf 138549069316126)) (node (lf 88520417976457) (lf 42336231399437) (lf 2056315) (lf 113262180548666)) (node (lf 12550660251) (lf 8117540287063797563540) (lf 3227955) (lf 1004393985495842824)) (node (lf 131954281685136) (lf 15101305037) (lf 102264245534736) (lf 1099000916034355242))) (node (node (lf 10403045515) (lf 1441187619047669808) (lf 131957436268774) (lf 1687630)) (node (lf 1220629) (lf 12322920481182758518798) (lf 210014909087806) (lf 131955220676686)) (node (lf 88521357598865) (lf 1728663) (lf 3457357) (lf 1004407179904008204)) (node (lf 7852204085) (lf 876647) (lf 123155503644696) (lf 1071979319612260414)))) (node (node (node (node (lf 2483134469) (lf 855775199403425830) (lf 2483134469) (lf 2483134469)) (lf 1107986125593821334) (lf 1876133) (lf 8264961083723387158552)) (node (lf 113809185431691) (lf 13893165191) (lf 16175145137) (lf 113263120072776)) (node (lf 3691241495) (lf 62128917192781) (lf 3244303) (lf 7527109351664846848054)) (node (lf 161635054706694) (lf 14564270233) (lf 3342697) (lf 122606553661476))) (node (node (lf 4764803079) (lf 1126004372998013082) (lf 15638257865) (lf 123155906297886)) (node (lf 44533509398537) (lf 8560262138234951729288) (lf 16443416757) (lf 138550545711156)) (node (lf 720660063086346376) (lf 8855446076609906933904) (lf 3309861) (lf 9298239979323086733370)) (node (lf 1351821) (lf 2056347) (lf 3473791) (lf 1004396186532397094))) (node (node (lf 900799099506311300) (lf 4228309023) (lf 1974477) (lf 8264961087021922041886)) (node (lf 114909770817677) (lf 12249052440094493458444) (lf 1007675) (lf 138550948364346)) (node (lf 1279072873453092876) (lf 974937) (lf 3375425) (lf 1044957718224109576)) (node (lf 133603213615283) (lf 1843423) (lf 6863008529720864587792) (lf 1004417077924724784))) (node (node (lf 7453250302387237781643) (lf 106115624206496) (lf 1974385) (lf 2064508)) (node (lf 5704687637) (lf 8191291231262545068174) (lf 2072769) (lf 138553498501216)) (node (lf 123705863954577) (lf 2023623) (lf 3391829) (lf 1071979316256817164)) (node (lf 99517816152213) (lf 1990885) (lf 102264782405656) (lf 1099005867393450088))))))
set_option maxRecDepth 524288 in
private def p13325 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdcc1b8826110ed22b60ab88ac91a30e9c16f4163812a058a467c41d051d16560a48594919b05240b24151823e054217ec29905f9035618280d505f9232e26484a6851b00c414648c987060502051c0a3002916be2d78350918f078425348c586de0e040a148c3898e0962460c12302890d9623882f705ea0d941d38162917f14ac0af48bd85020d6a431c08510c522ce2be85bf09f11596018828e84771594277415182a208ea2c0c4a90b0121c626c84f290c70f44295856d02be0e9c16d484b899e07742534847874a13ca2ddc0ab10f621c42ca417582ae05d22dac013021d0ab61cb8897097203dc444813705020d941564599826216622d8c1150292058a2d7c8450b1a0fa227ac1290029096626c84f48477137c12c823a86bb0d74291c0370419144628885228b5b105c14745ab83b608622d4c8891116043414745a5806a0a3a2d0c47105e5167e26684d480c30184015802f06b516760988047808e0e122ccc12b002916261cc88b28b0f0f0c423458587c6212a2bbc41110c50d461a18350800f16ac00342e98b620ba22bac5b10b5114e62d885388ae316942bb40ef8b5a03ba286c5b50a1915b62da8574875716ec1d5455d8aba167a28bc5890a2d156e2d0855a87f716bc1fd42c98b5e0b2214bc5af052d14262d7850887f716641fd45238b3a0fea1d5c585075514362c383aa859315c416442978ada0a5a077c52301dd001e286800686ab0e541ec83549177048c0b7433387be0cca253c349094d0fbe1ef83ee86bb0d1c1ae435b868e0d6a17fc3e105fd0c061f0830085fb0f8417e430387c20c0a182c3e1060922e609383be82e70f8c0b9416d87c605b20b7c3e302dd05c61f18170914f099c45348b7873a110c26a417587c605d245ac155002922ce0a081450206160a0aac3e302a922c60a488988acb15942db455f822a0592271c55f04ed138627184e1080915be2d6856e8b7316ec2dc84f48aaf16ac2ab486b89be096c26384f486c30f240a7c4df029e09741afc86b06c20d7c11d435987320d621a7c343069d15fe07e857e91470f444514897872e225a457c4d50876122a288c0070b121442260c3c9029214d21acc4c106b1165612f88388b030d0c07b83508acb16542c045218aca14822bcc5bb0af122b62728884915714a42b14897868e225a1aac34706a90d5e1a383568b4716942d148978972225a1acc34707b60d6204ec12307c605dc0b6814502820274080858291530d1c1ac48a787c604bc0ab817486ff0e041bf821c914b03dc10548a3810a057a44dc2cb0781164e2ca8593106d086e1e384d91135086610c8383043508ee11d816491430e640a0486f87c621ba424c05b1091160e02c8057002915662dd855886d316ec2c1836890e30ea443841ed83da20622bec5a50af9227e04282de913b014c09d489984be226244dc4f510fa0fa21acc10b06b121061f1884091331364440c881107121061318840912f0f6c1ac4895879221b242dc34710b514d643681150b2e05941ebc5650a690cce1eb833307dd224e1e4838f10da04e4448c58f0a5316b4294488f899613242024881828e21c22afc55f0b7114b6440852c911b0d1c1ec835891170d1c1ac435585160d52412c82b04ea2092444c34706a911862ca859280cb118409c406380c60024032488783b608e2442c1db0479220e1d08140910316ec2c5486b87d2162c2dd852d0b7221aa432c3a110c905560aa809d02d915fe1c583430afd21fe26c883b10e221f62c5887b8b7616e243cc4cd025e21de0ed821c90eb131c12a84f490e7162c41d4871898e097c27a486f84ce04bc420486d871e0fa22d9c5b50b65219e1d08866908f0d0c1c38351108e20ea2bfc351027215fc2da852690d711ec0b248698afe16d4297486782f2048c0a04865824e0502299c5950a6514ae2da852a8abf16ec2af484f87be213a431c02703290d5e1ec828b06ad11de22884768843132c210485d809206822a5c39d0709150e223885c87e301042a1819f07e20fdc0c9885910b9150e2a185450b5e16c429b854b03260fcc42e48618cda19ac0ed866e90bf03d4101885090bb01bc0d5485b87aa0d6242cc5490a6d15ae2c4856a834f01bc0d34835888e20d2285c40f03f6064a21cc3950709108621c838482b700d4210415982b6056400a45098a12001a174c50b000d0b8e17482e30781215e02481a48a8f16bc2a1450f8a1e151a226c4690897112c22683c090ab150c2d7854e90a71514212c5b10a9500de01b8425051d15262d785488aab16c42aa45678b56159a428c4a503c914ee2d5853a8b37143c2cd83fa909f0f541c983ee815b01040cf40ab8b7614b2007c0ab001e02b2426c03d0856067a0d8c079089e06c223cc437089211f215ac3e108f10abe15a82af07091f6e3ee87db0709212e13687b489d313a4273840488430d4c210829290930e7c0a248478b1a21162da857e90870f240af83e70a5616d42c6447b86ce13d223cc2990605100623d840108f1118629685bb0a490efe1d08144847713d40a3c5330b2a170209fc14706e604fa11cc23b077e08e222bc45708c21012191c1c506460214060483d829220f2231c45908c61012420c15702dd20fe192831f050d20f6129883890770e1c1e183e89073047c0b2483786520e3c1f64835845606a2419c0f503c5) (ReplayFast.packedGroup 6 0x1e5c3eb82eb06a610ca017c0cb00de07a406c847f01c2154c29d8191005e064a070c0e1039103660f480d9032614fc29c856b0aa203841f083df0392071c24180b10ef60cfc19e82e505420b543bc8027050d0366205840f0efa134c3c0402f881e1e04205877d08221de400d80230e9a00bc3b340cb875a06d40f4806f075a04d429b8549062e0f841f1842d0eee1f3406c87f70a86032c3c6442d84f60a361f1828d04d90eb603781e907c20f8c3b8842d0f960eb429b85410a8e15242ae845b0fc6150c3c48075015e012401c84090f81116e1f083e3076a1124200847908fa1f8423f84910f82109c205843d0fbe0fc415587890eb61146063800e885b06e43b8431787720edc1278317047a076c1f184258cda097c31943ad86f20dec1be836d0aee064428587db00461f94175815b0f310c5e1f181bf8cde097431941358aee06440c9801b0046102c2078135037a1de43a68767005e1e0209ec68d04ae18e2017c353005d04d60de877c81b30f8424a84008197032c007406f804a1dac09a81bf07c6109406c87b100de09cc3da828d0b090376489866e81b3109418b837d06da037406c814502790c5e3d783e107c6003c3c283ad123a09ac18b822b0f6910961f083e304de01bc0e7800f12361e12037c7af07c20f7c1f187b1076a1ef4223842d001e1e14037842501721ee41738499067910b622383e107c602c40458425038e001403785530f0a143c05780490f5a1026216819e876b0f842468400851b247413541bf804a1eec09a87af0ed60f841dc83b707c606fc1da828d001e1e143cf827d0f6a08fc1158316851b0df41b6808f030621240a2814101b6042c3dc828d0f6e0a9433943b58f760de41ef83e306da1e7c0c680d701be1d543dc82c1055619ca1d6c3b9076e0f8c2c2826d047e0f8c477431787c20f8c32386d7012a175a176c45b080906fe3dd83e106f20f7c1f1836d0f3e062404780df01ae1ee4160875505561a8434f83090d3904f61ef83e303161e7a09ac02503721daa071c3e108a2245a012c1b70049038613a8774804b1da41dc83b707c606fc3b7813500a2009407b81ff027a09043b98691045a18e42f98115071e04dc293852b019f05241e4815e804b06fc09a876f0ed20f841ef83e301c209bc01281890162073c06787710eca01bc21281c707ee111c2a9877f0a1e02b423c876c804b1da40df813501c209bc3b3819703d204cc0c180e30ef61dd424d83e107be0cf419f82d505ca0a8415c87790efa009420482870ad2089e2ad822681c70f8407181bb0ee213b41768357062e0c84351435787c20f7c353830d0d490bb618383e1076a0f7c1d6836d08be0d5c176802f0efa121435583170d5113b61f083df0b9e17442e6831508be174a071c05f00861d9407181bb0ee1038e05c85ca81c30f841ef83e30316063402d80e301c21dd43bd877104ea1a6434b830f0d2904d60df81bb0ee21dbc3b483b9076e13b43ba8275026a07fc1208773045a1a4c27f868c826b1dd43a683df06fa0db43b38143026a17dc1e4892089db247c3c084ed09d61d343b783b9076e0dec1be83e306da1dd413a8921028607fc08582410ee61a4434d822d04fa18e4347821d10fe1a1a490c7750ede0ee41db837b06fa0f8c49081ff04821dcc348822d0c7217cc346838f04fa236c10e868692430ee41db83df07c61d9c0c5813504fa178c2fb823f029e17ca48fc74d0ede0ee41db837d06da080410281430eea09043b98767026a08b42f946918ede0ee41db83df04821dcc1168690923b0ee41db891c921312fc48448d7870e235a48ec1db048116e626c85b907d5246e2e5891987c20f8c31980950ced245e21b847c8d371a6c123868c922b010c05345cd87c20f7c2e885cf06121732489c3df07c6244a212c425038d1da60df8768922718cc1b0867a922311fc200401f803e0642487c049015d0656214840b11c2007c0ca490d888e072c212c425035521560e58855033d078e25281e28e830c7c3a0474386160c443a14741862a0c943a04291872e0f6c25c8888805f0adc20b802f052124261d0810b111a24241ad407781e601dc00a48b388e20a5426388b292170e3419288e892131334093890789aa050c482c02f082e0adc14741e7841a03d40f34903845619ba480c2e7067923fe290859691fb021406248db91b60fa245fc52f010a0f4445f48fb874a0bca47cc5bf0afa0a5247ac88911ea222a47bc88b111203d447ac035021d0ec61d883b3047d051e12f81470b2923ce168801491c310f42ae854091ab137c474489382ae05c241cc37307020afa2d7c8d51071086e08a88de82df131c10d412982a604a40b744af895e161a1e1c3c30b5d168608a88e089eb0be419e431b8232224a096c12d09e90a5618d82c5052a16822bfc3cf023215fa2afc1490abd23c60d881c091df23bc322825d0d8123be12d825f0c8d019608a80650abd10ce01a829287cf13e443e83e6886310cc21883848c5f0e1c1c583890c5d23b61e1832911d123ae26388e98b720f9a09cc1190271239e141834e91cb06bc2024425884a1542471c32907d5238607d889291bb03ec46e45b98b72162a421c321010a210a46fc0fd112521a60b2886906a12376111813891b716ec2c548d98b2e148406148d787860f9a46ac52d1075051e0a384f891a7)) (q (ReplayFast.packedGroup 6 0x400280270062003c2e58023005209f41f084010102124c07440298002001401380310046003c2e580290072020401e80e70f56093c1f083df07c618cc33d86771226025c26084730cde17c43d2885504c2015c0d087a0807b0014013800f0b96093c1ef83e3030618cc33d84c10be100e613e83e108fe100401c4023800a009c1f0827d0046100433e80398f560f84017402380020204013800504fa00c400785cb04de11fc1f083e30f4a07342a9850f007202bc011804901da1d4c3d0849300061eaa01cc7a508fe019c03c87a3091e24343d5400f87c20f8c0588919001e00a2018c027000a0f841f181cf04f2003c2e589190f0500be2388676805309f43c14027876e0ee406e823d03b600141f186330cda052444c84ff0cfd006e2638150800b19c4013801b000202040f48005038200a401787d904ea1faa017c3e304a218cc129886080530f8c118826a800b06d414683b9076e08fc002802900621e9a014c02f0f4d009e33883b9076e009c014823d002d00c61f081d301ca034c00284010fee1fd43c682ef0ced009e1bd837d043a0a3400d837b06fa081c104821f01c6006c00081b5004e00c423f849b08be125c0ad803d04ea1ecc3f787f100721fb201ec7b10fbe1f843ee8039854a0652018c3df09e2141a017c3df07c60632014c3e304d9006e00d83b9076e06dc146823e804f1f8c13a87f2804b13641af401b802e1a341ef869907c60d8431d4017848619ba002c3e3027a0f8c128825d0c91000e01e8408800301bc01281e907c2032c00080030036064429b85410a72151c2a4855d0aa20014013877f089e0ed43be840b080211f423f8491084e005c3bd40278196000400181e900de006c0c885370a8e14e42a880250a9206e40024017855610f2002c1c30382005c0138029076a00bc00280b70f2621343c3400588920ed41f083df039611fc23a8427000a213424287c505ce1e8406f833c805f0ed402883e106f20f7c1b6802f039611fc018808f0192033416087a90e821d0c353403189da00c2017c3e107c600ba018c3e307c201d4053803908920f7c23a8427033e1f1417384f480530f841ef83e30f9200f40ce819f041e0fdc0d4822904561fdc134826f038e072405880bf08fe01c2013c3e107c604d41f180270f2a02dc0d381c7045208b4115826f0fd21fdc10a8268804f0f84224843708ea11fc24881cb016e02fc3c8401787c21f541da87d3109a11e43df40038002032c0e1806f004a07a401381c100061f543b0801700621e541f887c900520f841ef83e300821ff420581930a6e14e42a48551034e08a4116822b0fd21fdc10a826904de072423f848500e324043fd4041808a017c15c87fb017213b2018c3e107c61142001c3e107c60ed400187d30ebe00c4228879280630ed41f083f108f21f1a001c3e10816064c29c855100061d64018874f07e211e43ab403187c224441f083e3039600be058800e80070f841f1802f0082114420581930a7215440018031039101061f083df05ce124406d833c8007102c0c985390aa2000c0e58031890a1f443c883f10f8900be1f08478804f000403781e903721dfc1da877d0816064c29b8547004e038c3b6402787c20f8c215819f007201043b28079015d008e1f083e3008602ba00bc0d70f5500163e380ad0f25000601781b90001000e13a87ef01721e2a000c1e900de032c01780e1000214dc29f85470a9215ac28b8003002e10440138023006201cc153800505ce01c2002c3e107c61f44223854303561e4403380050812243c3e2407387c20f8c14382d500e201cc05880b7017e1e4403a80a70072012420487c480e7072c02a8483000a1f4422381aa80e30f841ef8339012211fc05881ca806301441f0837907be0db415082bd057e0b9c24c833d0162037c066805500761e0a011c017004e1044070803105420adc011403180e20a1c06c848300620b9c047807281b301c41f083df039602c4048807306260c9c3a5845f0e8d02461f083df05ce0cea039c3e107c601ca038c3e107be0f8c16a8031039602c419d807100e71f443ae84470a8606ac3c88067122901c61f083df06420c3418e874480630f841ef83e308fe120c19c87d10eba111c2a181ab0f22019c06389148047005c1508289050e0d0c1e582d50062111c0d481ab00e601c4011848305be15cc11783aa8047072c01182df0ae6137c1d540318eb21f4c15c87d10906072c011c32106ad005e01184470f9d000e00081e900620bac20e828f0542024415b8002800307a40c880010325000e20e803105d60a3c00b84470a6e1524001409183d20a8415b8017088e006c04888590321005e3e980d9002d0ade2058481085223840c94091854207a400d81910a7e150428b855d0122102c2408429087904d60248075015d024604887d301b30acc3e88483017e072a048c2a1006206ac033800500aa02c4048402387c20f8c3e7854303561e3c03380050812243c3e1400380620bac1478003002f1d6415b87d2800706a40d58067012202c412181c68003103c205841107ea0fcc20381e9002e0004001801b004603640d5854d0aae04d43cd87f904061f9c11681d8826b0bac147813502b61ffc4828762826b1d4415b879c81c3154c2a7853b0a9215dc0c881930002008c20383f3081e06e40d580d98f9e) (q (ReplayFast.packedGroup 6 0x68609781a086a3098c052889286670e840bc88c0864b03f41e1431186a6224a187c14902cd025618c809485ff0e6c17f430788e2131c279427184e2237a155c83d062a0aaa09cc0fd02710bfe0bf833285bb137c23884f685ab12fc1cc836482ab052445f88cc826b117409a409d84fa0554282826300620554127826504c602742818247078e175c36086dd0652131c2dc415582aa141404e826304ca0b5427f86df0dfe176c368886b0b82118441b860d0246220c08582450d7d0b5628182d482ab140c0aa82d589fe1c020aac09d04c60994127815509fe1b7c2ed86d10df6137c263838711d9014e2f880530ce5088e08588a0813b027413185050db6091c04e81558a0a13fc37f40af844603ec408409d89fe02bc04e826302aa183402486de82ab027413181e7071e02bc127816e815f099405780e989fe1b42057c26504c6091c360409d865e02bc1318265049e0274337850501d2091435740e9848a1aec1e7838706a102be057817d024605541318265049e0274074838d05aa1b2c36c84c709be0f2447442d582fa048c0eac1550b1103a642485890dd102be0be812302aa14142c486f8813b03a4057812302fa212404e81d505aa1b9c18a86ec85ab0c9418786f6813b05f4091830705ba027406383be815f0c1c091817d014a05b41de815305fe0dbc05740e9860e05f407480a504f60b72074c12302fa212428286eb0dea0c4428186fc813b0e840be8307039e03a413181230282027416a42eb862a11c417541a9823206a2173c27711560b9a0d4c053072208940d4813a86d7024c191427984f20d14107c40d041d0ac615884d486cb042c1ad4363856e21ca013c1db0b560874268802686bb042c19e40cd90f615e4238831901990d5e112857e8407129410141ed83da209a0f2c40309a2079410e42bf871e036215bc257056d02561eb85c30a6215f404a8471057d0d4e0c7818d024605d2175c2eb11ad0d4626388d4868b03f41a7434184ae13020cfc19f1129045e01d8117026d0cfe0e7817d04fd09e61e78278867b12fc152433b838609fa19cc3cf01fa057a065c14901950cd61d08142865f0e8404e42d3897e0b4a196c07707d506a629481a885830e7416042f985f21002102c42304090ac61c282b102890cae123867e864f104c23441018242040444141b3836609fa18ec0b3026d01ee03d80a8808f0494023426784ce21e2038c445099a152a032c38b022a052407f806503ee01c218bc0f5106609840f24313880a13a425a81df11950c361b184f28607133410e4301824e087217ec865117200ac08942f787fa10d426184d48087010c0b942f5899a21da177c04f03490bae168858a83fb07f440881f7102907f60fa81fd105904e6112813885cf0e4444e40df865e037a050c12502ee02840b64203840620ca172c3d107a61d22170c65b049a19a2087c24d0d750306087807791fe0302021c3a1028a0504021802b00ed0b76091815502da03ac0a98582840b08140ce401980760064059805485ab23c401980a285a70e6445442d18af221ec15f42cd80d20222109c4c70425043e1e2832107d503ce079810e857f0bdc17a8363108d037e05280df02fe0ebc1d982ff070205b204ec09d02a602ba013c0270289064610c8403099e06420b4c25710f602ac0b440df82fe037a06ec38901b90ab61ed82ac81970f1c06542bd89720d5215dc25708e20ada15cc43708ed0ace2dd82b282d3059c0b483a908f50a6e21f829b05750ade055887b09ee13e41d48078856b028c0e042b38b160faa155c52d07d50a9e4488136841f083c25840cd89f20d8c06642a5872e2232037c32d00dd0a86166807e833f067c2c5429f808a050a14cc3e111350a4e04a8364851f0b2c19582fc851b1acc144c2450da509e607e835084eb03d4019811284e70c941f642699096115a12ec2490d5d094e124870c8477092435d4233896e231a118c2490c3108be1aa8624845b107420d888882d7047c0b5422b878e14d210ac1cf04fd06de0db85da841f0fec2d341e7848e17fa0ecc335109d074e1e383e8839b090c38841cb8496072612486be81c30a6419680e0838f114c16941b98726216a0dbc1c50e0106a62b18276834f15142aa81d883470cb415a41a18442086426781e4833f21ec27c419d8066066a0cac1e70411064e07a81e483230694026821c82cb0b741d182e082b70acc2d640a3883e066a02ec04300b9027e04f80a282a3108c0cd40b987c20a6405c413d8e3a014c2ef413588aa1012037c29900dd03be180830505320d02046c88b072a0d72045c08b011a0052072c36b06ee0502071c3711191038616082bd082e0a4a06fc32f07de0dbc1b982ff077a05b206ec3cb11cd036e1e488da81b3046446e40d7868a03ba069c267115902fe09180be819b11c447d84f68197136412b835e81930c0c180829f11e502fe0bc884081730d1c21c40b782ae05b2057c17702460514056c1550b05029e412827104e6208a04bc4c7121502461c983d5111101e61b3816480eb08cc1e04071879e01c2039c5710b2101c607f814910d101be04f82d105fd019e1e6823b06a1012644a887d10d5011602880c48083216400f403d886a068a01cc25704be1b0a018c2470db500a61dc83b71109009e02281a4804701140d0400f808a001621a81a48003) (ReplayFast.packedGroup 6 0x137426d846f023a046c288409b8486191c022c8db0d8100e6137803b04b6005c03d826d0cf600e40c680a6807300e441d858d0ada162c1c381e909d60f3c23380450c8a1b1c0a4835f06c605a415d831f074a137426d846b08de024c364820f0346057413886c4808b236c319403984de095401c8644807700ec00b81230cf620ec2c885a304b612ec1d0832f0486175c0e28329008a1b0426688ae8077096c00b81230cf620ec2cb852107420cbc01d80f7066a01442e581c506520574062403b81a6048c0b0883b0b2e14842c688450a56162c1c381e909d60f3c1a78467037e07340e28329019a0514363832311460a1447e803b013507361c3883b0b1621ec2ea85d9098e21d418f83e709ba136c237820e837f09bc1278255062217541b586c6828f13341804139899a049c0074033898e051a00bc03304a600cc00b823b039a044612486428067044412d8017006607d425d81e909d60f3c2f2814904ae0d7c1b181bf09ba136c23781db114a083a088c6090067005c0198111039a06f2088c1ed0067096c00b84eb027212ec00083cf069a19ec41d81cd0b1a191442284cd08ce076c172864d0416082414180330c9604441ce834b0256084410f4017802e075c121836483af005c0eb8253849217ea0ebc01704b613ac09c867b04de0974453886f0126063c052824905d61ada053c1d7014d005e00b825b04a6034c336425384b613ac09c85f0828b092441d85970a420ca41c381c5079e131c12a836f07ce137426d846f041e03dc0ae829e808b07a40e284eb079e131c12a81ed070e20ec194836f07ce165c26e84db08de148402283cf041d0496121825280af049402b814484e30a0c16d40dd8cce0374332423589ca13240ef8352842716041034211870a10841774139868604641c584c7027214941b48255044a1564109842f06ae08442518527108a21ec1e78249046a21d2107c83b0b1a21141c38587041e0d3a12dc24b0cfd04e61c58138848309bc283423589ba09e2113c093061d080e23282ec83cb13ec0f2420184961b42022c0f702ba011419a402784de092401341fd82961ab20fcc0ff095d07de121862883eb090c2ff41f384961bfa0f7c24304961cfa0f6c2430db50796121824b0c59078e124824b0cb90746124824b0e35073608a8271098106fe2fe85af0c1106f61218646836b090c1b6402f849200ba0d5c24b0cad069e125860c8343090c1258738833f090c39b419b84861b620bac4cf043903861cf805b01c10536093826105e9041e08380588287234445140c1810a030209dc3bb077a08f2007c3a109aa050c007822082530f244714113832e166207cc2490d7102f618a82d0816b0c141c08174816705f41a8400390ea067c09d821301f2084426d81a7000501f629482be80f713341d0812703b612ec10f820909aa10d420c8459062501de43a822509c5017603e8074809721bc094404180960dd41e0823500f5009e013824b039900be125861a804f1c24123871280471394120400980220024089401f836a008c00f81a104f6066c0e88027005e021433a8041110e19bc233832a808319f413d814d0cda0104263867f00ba21c2020c4e503c500be020802703a219f400f81330342070c282867b00ee19f42358053005e0a3c042867480ef0ca446c8836808313fc01181b5003e04cc0d08027016602d404981d10cfa09ec0cd81e9039e070c33f850509b219ec41b83c70b1a16442d985a30912122c277843b09520104031839d09aa0e0c26681730849010640181bb106a0104400402783a2009c33e406b865201dc41b405d8a0a17042c9867a804f06d401181a104f6066c0e180270472076c21288930126141433d832907920cb2013c1b50046240c0de88068047007c0d0827b0336073c0e881bf036a04cc0f488210472076c0de880900d62014011881f004e017440583f1103605740ff8812804f00ac013406b80d602cc05e880b105e217417c881f035620c20dfc27b034206f440480850cde0cac2338674804f20240ae8812803f09ec0cd81e904de06ec0de80271056206c404801f044e14f2013c27b033607942f881bf11a6009a0dfc27b037d009e0938026837f010c0df41e58be2109405f814c83c708e411f81db02ae10920d0c1cf0b9506760f6819d03f207f400681e2833b07b418b820307fe06740d0419383da064c0d0885f03c9064e0c981ed83da07ac0fa81f303ee205c102882883db209c0f681ef03e22044102882c83eb209c0fa880e83f307f40a881e48337066c33541e583ca20640fc881083cb07cc0fa880c834306840fd81f71031068641681f31039066e27f824d0cfd064e0c981fd10a2003410041938066064c1ff819a825304a409781730342079442b414d8cda096c33740598306016409f404382f2048c02188ba8297091c337409b829a052c04d82e90a390dbe12a88ea86db092c36f436584921ac2077c3af01dd05ee0bd812311050806100815086a712cc253400b801616d21a2c417082a222212cc2450dbd01e603c8258864b07dc0fa858685f7092c37d423587c20dd417d83c08357111c0018853035501d611a80748643098413f4319870e0c92172c38b068908ce1e482e4838f139c119407d80fa071a156c39105590a4e18c829284e70e341394233899e08ca060c3210181)))) (q (q (ReplayFast.packedGroup 6 0x11a050c2c5061614342bd85bd061a0bca04fc4710de9026e0be886e812b23dc47a812b060502460c181cf0641020612f888080f7000c3704073812a11c40b1829306ce15f42df8870802313a4008406981ee03f4152867880c3027419f404380061b8a01cc265008500ce00186b2805f000c300402388e202f2008c8e5047d003e1e782e48017100c17b4003800613f412d4003800613ec0018011001e008c01780330cf6002c088824300c2092401c870e80c3092444b84b904860e5c26684d5024e0a4401a834704de00e412b84670e16233c0ad831f055e09ac3fa400b82220924266889709720f6c1cb88f7052200d4005859900c2090c30881c708ce233c08e846280c31304127821c80730e5c1ed84b9099a13541a28291112e071c23385a5087e118a019c02301f100be0088003001e008c33c823b112e0a4401a802f022205241e482910502095c1af83a500661b3c12484670e0a0c7c1f5807305b100ce12b889702060f24148803501ee047c12480db00660acc1c6846b00721c54233871702aa0c242ee8719013e068a01cc3c90566092418f84670d6900be1e480f707b60d1c07980390292090c12b834106be08c426b802f0c3a13941a0802f0492183a017c34107920924159802f063e0a6430940398072092432c4039849203342f34023897619ec1e4806100d20e5c1ed8897052224242cf8345021a041401c81bd04860d0431580230b1605a415b82bb08ce024c235862702b60322034c67b00c20f24034865100f6053c36c40698cf618f41a0860680c319ec33c806106b20d0430583c90682053c44b810d06b20e5c14883db0976119c467822d08b201a430e823508c601de447811c80d30acc18f85f480c3225c07b83590c6e03342f1403988ce1164467843f0625000e008800f0006072c137818d03e606ac17d803900830e8425f810b06ba0b5409f80e30141000e020800301350106001801103c500ee126803a800700440698241072e09bc00084bf00061334484859f116e062c24f8441093a010407580ed0126020403080f703560524034852f0a56057c047823280d3052412b816680c312fc1cb833d0aca0d6a020c3470b3a0182001c0d3097e0904001810b06ba0b54291805b08862314034401b8e56006c39e4003802207cc01c81e90486092c001403b91621c1a017c3c90c2a0aac3074027871a17aa001c5ef00061982011c3eb04e60c7c11786228023004427e800f004600440da82fb004e072c085817a804f0bec12581c90a02099c30681b7097e02440dc80f70bb6009c3688255044a01dc13b83a90ac214ac45186f2804f0a2c368825503521bba008c023001e009c017803b0022066c12185d706b2225c07b824305220a041e4824909f61c3c19488e30b1a218c233870a802300ec1f1826f031e19e41a3839707b612e444b8291006a02dc47a800b01e60044078816d017213341c280a900820a7411684e08173225c07b80b9048604ba05cc2430492033430840b7912e03dc1218291050202e405b80cb0c3a22542c6858f0ade14a427d86cf0652218c38f82bd0e3a04f415640cb84860f2406681e50c560ca4471858d10c6119c31240b78bbe03342e3403b824a00ec37c80b904861c8201dc03b033e090c08d8119044a225c07b8255016e0714173807704ee1cb41d48561057a14ac4518730816f13ec39d403b84861782017c1b5004f008c0078027005e048c1d084e502ae0f8c33c834707b612e444b8291021208b4171844b119e223c15784d4805f09bc0c784e502ae0f8c33c8347072e0f6c25c88970522032c1e0800b006a23d40968011016e02a402082cf070a08b44474027801e19e401781230496072413780270076141a017c02304de063c437820103e608a412580df0492000c01740df845207a4001860c804f0e5c25f810b004e0b52050c90509a9009e1ae89068047003c01180a105fe05fc06f84fd0a020e6c0d081d907aa04d40a28027097e16a41a2859e828b1b3c12587230e521c9c392825111f20b7209ac24b048607bc39a87330e5e095445940a189fa0bec1f18501073613f41ea815705fe0512011c00f0cf2008c050812302ee0752097c2490e05028612180a10bfd046e1ac81f68143046c0978897052200d40ab812302ee028408188b4825f046c06582528237092412581a702361afa011c00f0cf2008c1218249036a07b400186b101721b02001c8950b1e14a42c5887b0ab20e3c2638255044a046400180cc81730a4425c83db072e0d1c1f184cd025e167c2188417055e138413485a8804704cc0078679072e0d1c1f1815704b613941ed84b9112e0a4406588f511ee00d4078823d004608b4171844b119e017444780b88197055c1a383e309ca032c09a4145868e08b4226413587c60f6c0ab8347112e0a4401a84b9072e08d4467844b045a223c202811d887e135208dc12302ee088a069c00f05f50336112831a81970b8c14840c586620a6a053c2130411026e0e8824901961afa034c05b066e0b0201dc4cb099204d201cc0cb0682183200bc631049a185a007c00f09f6096a007c25b09fa19f400782490cd5003e00b825b0cf600ec01c826f04d620ec2c688450a56162c055838709760f3c04d84cd024e003c12180f70c8e161c1a780cf0292095c1af836302d22334206802100d2) (ReplayFast.packedGroup 6 0x3c009c26103b608640148347097e013c01e8208801f00cc337400b872e0252004c4ff000b19e400780ff070e00fc00583c907d200e40fc8587095207a4022860d0cf20e1c1d0801304c2133409c812709aa08840048004808b19e400781f904b100fe33c800f03f2012a007c66b0cf20e1c01f800f00060f2432b801391b61b42007c00f029a004a01fc00f002600fc33c814907920e1c1f4814d0b1602ac43d80790006109201fc0030c65004e00986bf048e1ac4009c03f0dbe0d84009403f8026003c01f83c90cf20e1c1b08044807f19e40058247024e13341d0814907920e1c1f4858d0b66162c43d80ab09b201e41278147016a088401f80f710be210c2cf86d5086a080a01fc139005f12a4277400f8cf20e1c005802f107600e401f85fb079219e41c383e50006002c058818910761634422800f0072236c2fe403f8cf20e1c005802f107600e43068679070e002c41d81e70073163c294858d0a56162c055814901fa04542d8831d067100be00980030c860f2433c838707ca000c00580b103120fa42c68845001e195c33c8003070e002c1e483e90b1621ec1f280b10312007c13f824f003b230c322401380060124323400b89fe002c00e824d0bb5002e009800d0cf20e1c00e80ff03f2161c19281fb03e2086c005803909fe00ba01cc183104e206413a8810805f036c310400b89fe19e4009801d064a086c0fc800d00161832010c0db0d5d0076006866a802713fc33c800d0096000c0fc8642801f076c13088870366029a006c5030cf2011c006801307920e1c41d803f01b61752006c01d008e19e400683c9070e20ec01f80db01d1003600e800d030619e441d858b10f602ac0a48079049e0852006c679003a20ec0238387079200fc00688db0d9d003633c883b0b1a16cc422852b0b1602ac0a4838706860f2406d84d90bfa00bc1d58115063216c419c800f0956008416b8039059a0bc4163851b001a0da201fc58d108a076c1308239014e014417a401d808e19e40018053003a00fc27f8656807f060c1d0810100be000c32a818300ae041c1c384c709b2000c1e48015042a093c474890b062a192c037864e803b018c023805303d219e400185e50c8a22542c68845001e163c29480fd070e046409b801d063210342c5887b0686000c26380b906d200fc02a85130a2a15d425883f909420a5c183865480c719e4023805300c60e1c001842502dd018e023805300bf000c32240538cf20e1c1e481db04c208e417a83e90b1a21140538051835a044a016c205005a04fa025c0030cad012612386568027000c2e4400d898a166a005c3a10306015c17e84cd10ca004c00680f500be002c0d240478cde13fc0194039863212b441d858d108a003c07e84d90b22168c2c785290a56162c43d838706860f241d58339004201b4044851b0a32159c164883f050e11b4438848706ce0aa409b4033848e000c038402f895a13ba001c0030ce2008e281809d00460ccc01980bf02f2048c0b98093005e014401c80690d0500e609483290b2e148419d80c2805f008c0bc81230666219c01580f7016200bc05f83e3044600e413f86790b0e12a40dd8194806713fc0198023017e02342ed40398692132402480468067008c01c833302f2048c019816d02a602b2019c33310ce02fc01580a3036200ca024c3a1096a1324158403982f2048c08080ad066500ce06880c7038100be01c80238006012c024802f112a008c1c7803280470f94011804b031e21bc0248003051100be017804b89fe19fc126804880871334021404980a619aa021c063044100ce2c785290085008e024802300a600cc27d8003049a1b92024c5030047008c02588950b1e14a41c7804900a6000c359804381b21b0a011c0490086012402588950b16026c4538093014a008c03d409b80a60124001828c8097000c300804989fe05f402980bd071e22542c5858f0a5201240ab8263013602cc0b880930096036435e809300461ada025c8950b161b3c0118688809302f4029804b00a6030444a858f0a520e3c06c80490d61030602986af048a1b0205ec0530bf60934306404b82fa0994025405380a602ee0018670816b07740ba408d848e175a029c50307ca014a042c39d018901ae0f4819c8017132c005406983d2064a029c4ff0cfa19fc04685f100d6032c44a858f0a5216342b6852b0b1621ec05e838f0792172c19484d90cda131c08c830710e219dc235805301ee03f40ae80690cf2021433a4053826e02ec029815f051e0e9c16f8674811b01ac0e1817d019101ae33e867f00c201ac05a4085872e22f40b2406b819622542c5887b09b2172c33684c7060e21c423583c902320ca444a858f0a5216342b6852b071e19dc035813700a60a3c33a8085028501ae05e80f702ba03f4034806b0cf2023404980ee816b018406581e704c60f242e285fd065204a426384d90b1616342cb887b0ada148418384f30c0a11ac06680b501260302066c2c30596227c30140c18182030c301828f00a5032e133814a8193027413f40bd895212fc18c867881730d0c07e800f06d20a8c09b40b791621c82054c65f0abe187a038c3610cad018e1a383970421013e25f83970b3d01361a183cd0a1900f620c803d086a0014027804c805b00b40a8404d809a01c202fc599043d011e02f80630742)) (q (ReplayFast.packedGroup 5 0x14341618227002a022c0ac802480231704299801101261b34329814902d50046047805501cd0006000884901c20ddc02e808b0089002600181cf04fe141400483970022003c0258001067a12fc1ad820b041a00dc0148051003500a61a384cd009e085c15740118012000c0e7827f049e14141308011001a00240088003039e09fc130824f0072008e01480230c1900a60148040807300e4026c0210083179400ec01d112900e630684c10cba02bc330402d8bda17ac04b85e88023000c0e783970022016409f814100ae010402d81210116233c1ad84bd005a00e200ec87d003900260048505009a07f2028c24700a5013600780098006073c13f824f0a0a098400f800900ca003637f865300c6170429985950151002600f8003039e141400483dd04fe098433c83a10202041c07280570116003437f824f09b2018c3298149000216f402682c300ea01160e0819902b2113200fc003039e141413f826100a201ac00f40098006073c13f826100121414022806580060036058800c80c7230c3664055811e160c0ac81ad0541002600181cf04fe0984282800900a20152004c0410006073c13f8679049e14140318009003d018e00181cf04fe14141308051800a00ea020c003039e023c1d08059027e050415a8121035a160a01fc4c10dfd000e27f8002804b06b403f40238982195a004c00900ca18c200fc0050e35000e33f85030a0a008c001801f04c2014200fc67b007e18ca001c67f0cda007c0018181116218ca00fc01f0266000c0c48023804619ea00fc003003e06142f8401f8006009400f8632804b05e401185f6803f0f4c0b08149008a1094012401b803619a2001c003003e0c84017c50500a1000e282800300a2007c13f82630089000e0208003084a00bc1c784c10c8201260b78636805f000c2f1802f0bf1010600f850500820c84028404180a2007c13f80bf008a01ac00480410091017e36688b10ca50156004866880a702dc3314051801e07f2025c04b0e7a091438d404b849a091c38640498d0218d445886848077093401d865a808f043c37f40458c7e1a2c45886ac80870b8401d86fe807f003c004802f02920244093804307c2172c33b80730cf900f60f08190805f140c010c02f049a00f40a48021071e2264307402f8012003c01e803f0792136401785b708c2225412685fa807f13341cb8261001613541ec83b1035e0c9a01ec009001e00a4008c10b097e0104169820d041609f400883b0807307040d7846880670e3c08a82a710d900a601481490006109411585f0802306bc11b81df097e0e5c0ff819703320a941ad88cf00ee0042014c5030012) (q (ReplayFast.packedGroup 4 0x2e0018001030600843194009800600040c3800b0dfe00040058009000600460c380308013002c0018001030e1bfc00180010012061c0c1801104c2076c00982f5110e19e4098812b035a00540cb8209040e12a426980f7005600d441c862f09b2019a008c0010016000c0c3805e801b052404086cc8017002400180010306003c00284bf00260d5400e80030306109400b4009800600040c38009001a0f6400180010306061c00d8261007a002c25482030022011c33f83c90006060c01084d909de16dc2308895004e074a00dc0030002061c02180030002060c00d801d8c1a22542c580ab084a157c320401b800600040c1802100360e3c21280488037000c0c185e480230a2c042400d800600040c38005008d000601780110006073c13f82610002093c282800c8023000c0e7827f04c20044000824f0045005e1e4802109b2007401640118a0a002400181cf04fe0984000824f0a0a004400b803b007e19a2008c003039e09fc1308001049e013430688950982163c32e807d0cc10026007804a800300bc1d0800300ae00240e780010212040c0858015011606b415a40018a0a001437f8003039e14141d0805704fe0984002801f0202041c33c800901ee093c03185bd108a00441ee800101ba018c2e085330b7a13641e783430292) (ReplayFast.packedGroup 3 0x2ec28184ff0006018400280030002061c37f8007000a000c0088000800f00140018001030e1bfc0018001030e001432980010006061c00286fd0292001c0008003030e0014004823309b200343788013001619e404f86f506860282005c00304c2076c44385ab06fe04ec15c80d4800f00040018187021e001600586570002000c0c181870012003c002800b0c1a0e3c06d800700261b42003c115112a162c05585b10292163c294858d0a5615e41c78233000602c435f86f30e0203ec2d08033019e045c0f580870106035c00385090a3e144c04c82950031)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13325 : (runProg 6 (evenMask 217) (s13325,get4 s13325 0) p13325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  intro h16 h20 h22 h23 h30 h64 h78 h84 h87 h92 h118 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4257 u20 20) u23 23) u84 84) u87 87)
  have u81 := (R (R (R (R Z4258 u20 20) u23 23) u84 84) u87 87)
  have u33 := (R (R (R (R Z4259 u20 20) u23 23) u84 84) u87 87)
  have u97 := (R (R (R (R Z4260 u20 20) u23 23) u84 84) u87 87)
  have u14 := (R (R (R (R (R Z5074 u20 20) u23 23) u78 78) u84 84) u87 87)
  have u86 := (R (R (R (R (R Z5313 u20 20) u22 22) u23 23) u84 84) u87 87)
  have u63 := (R (R (R (R (R Z5339 u20 20) u23 23) u84 84) u87 87) u127 127)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s13325 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6764 u16 16),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1342,(R u113 Z2511 113),(R (R Z4969 u23 23) u87 87)⟩,⟨Z247,Z1731,Z2847,(R (R Z5340 u20 20) u84 84)⟩,⟨Z488,Z2046,(R u128 (R u124 Z3307 124) 128),(R (R Z5582 u23 23) u87 87)⟩,⟨Z813,(R u107 Z2239 107),Z3713,Z6096⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7324 u16 16),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1411 u92 92),(R u113 Z2556 113),Z5000⟩,⟨Z331,Z1837,(R u49 Z2898 49),(R (R Z5385 u20 20) u84 84)⟩,⟨(R u107 Z542 107),Z2064,Z3399,Z5658⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),(R u124 (R u107 Z2278 107) 124),Z3823,(R Z6240 u16 16)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1517 u94 94),(R u124 Z2665 124),(R (R Z5206 u20 20) u84 84)⟩,⟨(R Z377 u16 16),Z1888,Z2991,(R (R Z5521 u23 23) u87 87)⟩,⟨(R Z614 u92 92),Z2101,Z3496,Z5789⟩,⟨(R (R u86 Z1142 86) u94 94),(R u109 Z2328 109),Z3885,Z6356⟩⟩,⟨⟨(R Z191 u84 84),Z1599,(R u118 Z2777 118),Z5256⟩,⟨Z396,(R Z1969 u54 54),(R u109 Z3137 109),(R (R Z5544 u23 23) u87 87)⟩,⟨Z724,(R u43 Z2214 43),Z3615,Z6020⟩,⟨Z1293,(R u109 (R u107 Z2419 107) 109),Z4854,Z6476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6924 u16 16),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1355 u92 92) u94 94),(R u49 Z2525 49),(R (R Z4974 u23 23) u87 87)⟩,⟨(R Z270 u22 22),(R Z1755 u33 33),(R (R Z2864 u54 54) u64 64),(R (R Z5356 u20 20) u84 84)⟩,⟨Z500,Z2051,Z3317,Z5598⟩,⟨(R Z825 u78 78),(R u43 Z2244 43),Z3756,Z6124⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7351 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1466,(R u49 Z2576 49),Z5007⟩,⟨(R Z349 u87 87),Z1853,Z2946,(R (R Z5399 u20 20) u84 84)⟩,⟨(R u107 Z551 107),Z2069,Z3434,Z5691⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),(R u45 Z2311 45),Z3843,(R Z6272 u16 16)⟩⟩,⟨⟨(R u65 Z126 65),(R u30 (R u14 Z1531 14) 30),(R u118 (R u113 Z2708 113) 118),(R (R Z5225 u23 23) u87 87)⟩,⟨Z381,(R Z1913 u33 33),(R u124 (R u107 Z3028 107) 124),(R (R Z5525 u23 23) u87 87)⟩,⟨(R u45 (R u14 Z622 14) 45),(R u109 (R u107 Z2140 107) 109),Z3517,Z5830⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R u45 (R u14 Z2333 14) 45),(R (R Z4770 u23 23) u87 87),Z6392⟩⟩,⟨⟨(R u1 Z195 1),(R Z1621 u127 127),(R u118 Z2781 118),Z5305⟩,⟨Z403,(R u118 Z1986 118),(R u109 Z3151 109),(R (R Z5553 u23 23) u87 87)⟩,⟨(R (R Z749 u16 16) u47 47),(R (R u43 Z2225 43) u47 47),Z3637,(R Z6040 u16 16)⟩,⟨Z1307,(R (R (R Z2458 u16 16) u47 47) u64 64),Z4925,Z6524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7178 u16 16) u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1383,(R u49 Z2532 49),Z4980⟩,⟨(R Z295 u78 78),(R Z1781 u97 97),(R u118 Z2869 118),(R (R Z5368 u20 20) u84 84)⟩,⟨(R Z507 u78 78),Z2055,Z3325,Z5606⟩,⟨(R (R (R Z904 u17 17) u20 20) u22 22),(R u43 Z2251 43),Z3761,Z6148⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7374 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1503,(R u113 Z2603 113),Z5049⟩,⟨Z353,Z1873,(R Z2968 u60 60),(R (R Z5510 u23 23) u87 87)⟩,⟨(R u107 Z558 107),Z2088,Z3464,Z5727⟩,⟨(R (R Z1094 u81 81) u87 87),(R u109 Z2316 109),Z3868,Z6304⟩⟩,⟨⟨Z141,(R u63 Z1576 63),(R u113 Z2720 113),(R (R Z5229 u23 23) u87 87)⟩,⟨Z385,(R u109 Z1931 109),(R u107 Z3045 107),(R (R Z5530 u23 23) u87 87)⟩,⟨(R u45 Z634 45),Z2178,Z3546,Z5964⟩,⟨(R u86 Z1242 86),(R u45 (R u14 Z2338 14) 45),(R (R Z4794 u20 20) u84 84),Z6428⟩⟩,⟨⟨(R u1 Z211 1),(R u30 Z1626 30),(R u63 Z2795 63),(R (R (R (R Z5330 u20 20) u23 23) u84 84) u87 87)⟩,⟨(R u65 Z434 65),Z2009,(R u128 (R u118 Z3195 118) 128),(R (R Z5561 u23 23) u87 87)⟩,⟨Z774,(R u107 Z2229 107),Z3661,Z6056⟩,⟨(R u30 Z1314 30),(R u49 Z2490 49),(R (R (R (R Z4938 u20 20) u23 23) u84 84) u87 87),(R Z6552 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7297 u16 16) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1407 u92 92),(R u113 Z2552 113),Z4987⟩,⟨(R Z323 u23 23),(R u107 Z1815 107),(R u118 Z2878 118),(R (R Z5377 u20 20) u84 84)⟩,⟨(R u43 Z522 43),Z2059,Z3372,Z5634⟩,⟨(R u86 Z927 86),(R u107 Z2272 107),Z3765,Z6188⟩⟩,⟨⟨Z88,(R Z1513 u94 94),(R u113 Z2617 113),(R (R Z5197 u20 20) u84 84)⟩,⟨Z363,Z1882,(R u124 Z2984 124),(R (R Z5515 u23 23) u87 87)⟩,⟨(R Z588 u16 16),Z2096,Z3489,Z5741⟩,⟨(R u118 (R u86 Z1131 86) 118),(R u109 Z2321 109),Z3880,Z6328⟩⟩,⟨⟨Z178,Z1584,(R u118 (R u86 Z2769 86) 118),Z5235⟩,⟨Z391,(R Z1964 u54 54),(R u63 (R u45 Z3108 45) 63),(R (R Z5536 u23 23) u87 87)⟩,⟨(R u109 Z663 109),Z2204,Z3572,Z5980⟩,⟨(R Z1279 u17 17),(R u109 Z2360 109),(R (R Z4818 u23 23) u87 87),Z6464⟩⟩,⟨⟨(R u65 Z232 65),Z1659,(R (R Z2837 u87 87) u127 127),(R (R (R (R Z5334 u20 20) u23 23) u84 84) u87 87)⟩,⟨(R u14 Z460 14),Z2032,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z5572 u23 23) u87 87)⟩,⟨Z809,(R u107 Z2235 107),Z3680,Z6076⟩,⟨(R u30 Z1324 30),(R u49 Z2496 49),(R (R Z4950 u20 20) u84 84),Z6648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6766 u16 16),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1343,(R u113 Z2512 113),(R (R Z4971 u23 23) u87 87)⟩,⟨(R u14 Z256 14),Z1742,Z2850,(R (R Z5348 u20 20) u84 84)⟩,⟨Z489,Z2047,(R u128 (R u124 Z3308 124) 128),Z5587⟩,⟨Z820,(R u107 Z2240 107),Z3716,(R Z6108 u16 16)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7333 u16 16) u92 92),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1416,(R u113 Z2557 113),Z5003⟩,⟨Z333,Z1841,(R u49 Z2902 49),(R (R Z5390 u20 20) u84 84)⟩,⟨(R u107 Z545 107),Z2065,Z3405,Z5661⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),(R u45 Z2299 45),Z3829,(R Z6244 u16 16)⟩⟩,⟨⟨(R u65 Z115 65),(R u30 (R u14 Z1522 14) 30),(R u124 Z2671 124),(R (R Z5222 u23 23) u87 87)⟩,⟨(R Z378 u16 16),Z1890,Z2997,(R (R Z5522 u23 23) u87 87)⟩,⟨(R Z615 u92 92),(R u45 (R u43 Z2103 43) 45),Z3498,Z5791⟩,⟨Z1201,(R u45 Z2330 45),Z3886,Z6376⟩⟩,⟨⟨(R Z192 u84 84),Z1601,(R u118 (R u86 Z2778 86) 118),Z5263⟩,⟨Z397,(R u118 Z1975 118),(R u109 Z3139 109),(R (R Z5547 u23 23) u87 87)⟩,⟨(R (R Z746 u16 16) u47 47),(R u43 Z2222 43),Z3616,Z6024⟩,⟨(R Z1304 u81 81),(R u109 (R u107 Z2421 107) 109),(R (R Z4921 u20 20) u84 84),Z6484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7060 u16 16),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1356 u92 92) u94 94),(R u49 Z2526 49),(R (R Z4975 u23 23) u87 87)⟩,⟨(R u86 Z276 86),Z1768,(R (R Z2866 u54 54) u64 64),(R (R Z5358 u20 20) u84 84)⟩,⟨Z501,Z2052,Z3319,Z5600⟩,⟨(R Z826 u78 78),(R u43 Z2246 43),Z3758,(R Z6132 u92 92)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7354 u16 16) u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 Z1468 30),(R u49 Z2579 49),Z5008⟩,⟨(R Z350 u87 87),Z1856,Z2952,(R (R Z5408 u20 20) u84 84)⟩,⟨(R u107 Z554 107),Z2076,Z3452,Z5700⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R u45 Z2312 45) u47 47),Z3854,(R Z6284 u16 16)⟩⟩,⟨⟨(R u65 Z127 65),(R u30 (R u14 Z1535 14) 30),(R u118 (R u113 Z2712 113) 118),(R (R Z5226 u23 23) u87 87)⟩,⟨Z382,(R u109 Z1918 109),(R u124 (R u107 Z3033 107) 124),(R (R Z5526 u23 23) u87 87)⟩,⟨(R u45 (R u14 Z625 14) 45),(R u109 (R u107 Z2141 107) 109),Z3519,Z5843⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R u45 Z2334 45),(R (R (R (R Z4785 u20 20) u23 23) u84 84) u87 87),Z6404⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1622 u87 87) u127 127),Z2787,(R (R (R (R Z5327 u20 20) u23 23) u84 84) u87 87)⟩,⟨Z404,(R u118 Z1988 118),Z3158,(R (R Z5554 u23 23) u87 87)⟩,⟨(R Z750 u47 47),(R u107 Z2226 107),Z3639,Z6044⟩,⟨(R u30 Z1308 30),(R (R (R Z2459 u16 16) u47 47) u64 64),Z4928,(R Z6540 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7180 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1385,(R u118 (R u113 Z2549 113) 118),Z4983⟩,⟨Z300,(R Z1782 u97 97),(R u128 Z2874 128),(R (R Z5371 u20 20) u84 84)⟩,⟨(R Z510 u78 78),Z2056,Z3351,Z5615⟩,⟨(R (R (R Z905 u17 17) u20 20) u22 22),(R u107 Z2269 107),Z3762,Z6152⟩⟩,⟨⟨(R u65 Z69 65),Z1506,(R u113 Z2604 113),(R (R (R (R Z5194 u20 20) u23 23) u84 84) u87 87)⟩,⟨Z354,Z1875,(R u124 Z2973 124),(R (R Z5511 u23 23) u87 87)⟩,⟨Z565,Z2090,Z3465,Z5730⟩,⟨(R u86 Z1122 86),(R u109 Z2317 109),Z3874,(R Z6312 u92 92)⟩⟩,⟨⟨Z159,Z1578,(R u113 Z2726 113),(R (R Z5230 u23 23) u87 87)⟩,⟨Z387,(R Z1939 u97 97),(R u128 (R u124 Z3089 124) 128),(R (R Z5532 u23 23) u87 87)⟩,⟨(R u109 Z657 109),Z2201,Z3547,(R Z5968 u16 16)⟩,⟨(R u86 Z1243 86),(R u45 (R u14 Z2339 14) 45),(R (R Z4795 u20 20) u84 84),Z6432⟩⟩,⟨⟨(R u1 Z213 1),(R u30 Z1627 30),(R u63 Z2804 63),(R (R (R (R Z5331 u20 20) u23 23) u84 84) u87 87)⟩,⟨(R u65 Z437 65),(R Z2017 u47 47),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z5564 u23 23) u87 87)⟩,⟨Z775,(R u107 Z2230 107),Z3671,Z6060⟩,⟨(R u30 Z1318 30),(R u49 Z2491 49),(R (R Z4941 u20 20) u84 84),(R Z6560 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7299 u16 16),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1408 u92 92),(R u118 (R u113 Z2553 113) 118),Z4989⟩,⟨(R Z326 u23 23),(R u107 Z1818 107),(R u128 (R u118 Z2880 118) 128),(R (R Z5380 u20 20) u84 84)⟩,⟨(R u43 Z525 43),Z2061,Z3375,Z5645⟩,⟨(R (R Z933 u81 81) u84 84),(R u124 (R u107 Z2274 107) 124),Z3769,Z6208⟩⟩,⟨⟨(R u1 Z89 1),(R Z1514 u94 94),Z2628,(R (R Z5198 u20 20) u84 84)⟩,⟨Z365,Z1884,(R u124 Z2985 124),(R (R Z5516 u23 23) u87 87)⟩,⟨(R Z590 u16 16),Z2097,Z3491,Z5743⟩,⟨(R u118 (R u86 Z1134 86) 118),(R u109 Z2325 109),Z3881,Z6332⟩⟩,⟨⟨Z185,(R u63 Z1585 63),(R u118 (R u86 Z2770 86) 118),Z5242⟩,⟨Z392,Z1965,(R u63 (R u45 Z3117 45) 63),(R (R Z5537 u23 23) u87 87)⟩,⟨(R u109 Z664 109),Z2205,Z3585,Z5984⟩,⟨Z1281,(R u109 Z2361 109),(R (R Z4824 u23 23) u87 87),Z6466⟩⟩,⟨⟨(R u65 Z233 65),(R u128 Z1660 128),(R (R Z2838 u87 87) u127 127),(R (R (R (R Z5335 u20 20) u23 23) u84 84) u87 87)⟩,⟨(R u14 Z471 14),Z2035,(R u128 (R u124 Z3301 124) 128),(R (R Z5575 u23 23) u87 87)⟩,⟨Z810,(R u107 Z2236 107),Z3682,Z6080⟩,⟨(R u30 Z1325 30),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4966 u23 23) u87 87),Z6664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6771 u16 16),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1353,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4972 u23 23) u87 87)⟩,⟨(R u14 Z262 14),Z1749,Z2859,(R (R Z5350 u20 20) u84 84)⟩,⟨Z495,Z2048,(R u128 (R u124 Z3309 124) 128),Z5590⟩,⟨Z822,(R u107 Z2241 107),Z3733,Z6112⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7335 u16 16),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1419,(R u113 Z2558 113),Z5004⟩,⟨Z335,Z1849,(R u113 Z2928 113),(R (R Z5392 u20 20) u84 84)⟩,⟨(R u107 Z547 107),Z2066,Z3432,Z5678⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R u45 Z2309 45),Z3830,(R Z6248 u16 16)⟩⟩,⟨⟨(R u65 Z117 65),(R u30 (R u14 Z1525 14) 30),(R Z2677 u84 84),(R (R Z5223 u23 23) u87 87)⟩,⟨(R Z379 u16 16),(R u45 Z1892 45),(R u63 (R u43 Z3016 43) 63),(R (R Z5523 u23 23) u87 87)⟩,⟨(R Z616 u92 92),(R u45 (R u43 Z2115 43) 45),Z3500,Z5797⟩,⟨Z1221,(R u45 Z2331 45),(R (R Z4737 u23 23) u87 87),Z6380⟩⟩,⟨⟨(R Z193 u84 84),Z1604,(R u118 (R u86 Z2779 86) 118),Z5280⟩,⟨Z399,(R u118 Z1981 118),(R u109 Z3141 109),(R (R Z5549 u23 23) u87 87)⟩,⟨(R (R Z747 u16 16) u47 47),(R u43 Z2223 43),Z3620,Z6032⟩,⟨(R Z1305 u81 81),Z2435,(R (R Z4923 u23 23) u87 87),Z6488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7173 u16 16),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1359 u92 92) u94 94),(R u49 Z2530 49),(R (R Z4977 u23 23) u87 87)⟩,⟨(R u86 Z285 86),(R Z1779 u97 97),(R u118 Z2867 118),(R (R Z5363 u20 20) u84 84)⟩,⟨Z505,Z2053,Z3321,Z5603⟩,⟨(R Z827 u78 78),(R u43 Z2247 43),Z3759,Z6140⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7360 u16 16) u92 92),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 Z1471 30),(R u49 Z2588 49),Z5010⟩,⟨(R Z351 u87 87),Z1859,Z2963,(R (R Z5410 u20 20) u84 84)⟩,⟨(R u107 Z556 107),Z2082,Z3460,Z5720⟩,⟨(R u86 Z1076 86),(R u109 Z2313 109),Z3861,Z6296⟩⟩,⟨⟨(R u65 Z128 65),(R u30 (R u14 Z1538 14) 30),(R u118 (R u113 Z2713 113) 118),(R (R Z5227 u23 23) u87 87)⟩,⟨Z383,(R u109 Z1925 109),(R u124 (R u107 Z3035 107) 124),(R (R Z5527 u23 23) u87 87)⟩,⟨(R u45 (R u14 Z627 14) 45),Z2155,Z3521,Z5956⟩,⟨(R (R Z1227 u20 20) u22 22),(R u45 Z2335 45),(R (R Z4791 u20 20) u84 84),Z6420⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1623 u87 87) u127 127),(R u63 Z2789 63),(R (R (R (R Z5328 u20 20) u23 23) u84 84) u87 87)⟩,⟨Z405,Z1991,(R u30 Z3177 30),(R (R Z5555 u23 23) u87 87)⟩,⟨Z772,(R u107 Z2227 107),Z3642,Z6048⟩,⟨(R u30 Z1312 30),(R (R (R Z2460 u16 16) u47 47) u64 64),Z4933,(R Z6544 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z7186 u16 16),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1397,(R u113 Z2550 113),Z4984⟩,⟨Z309,(R u43 Z1789 43),(R u128 Z2875 128),(R (R Z5373 u20 20) u84 84)⟩,⟨(R u43 Z519 43),Z2057,Z3352,Z5621⟩,⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R u107 Z2270 107),Z3763,Z6160⟩⟩,⟨⟨(R u65 Z70 65),Z1507,(R u113 Z2605 113),(R (R Z5195 u20 20) u84 84)⟩,⟨Z357,Z1877,(R u124 Z2976 124),(R (R Z5513 u23 23) u87 87)⟩,⟨Z579,Z2093,Z3467,Z5736⟩,⟨(R u118 (R u86 Z1125 86) 118),(R u109 Z2319 109),Z3875,Z6320⟩⟩,⟨⟨(R Z164 u20 20),(R u63 Z1579 63),(R u118 (R u86 Z2764 86) 118),(R (R Z5231 u23 23) u87 87)⟩,⟨Z388,Z1943,(R u124 (R Z3102 u92 92) 124),(R (R Z5534 u23 23) u87 87)⟩,⟨(R u109 Z659 109),Z2202,Z3555,Z5972⟩,⟨Z1247,(R u109 Z2356 109),(R (R Z4814 u23 23) u87 87),Z6440⟩⟩,⟨⟨(R u65 Z221 65),(R u30 Z1636 30),(R Z2834 u127 127),(R (R (R (R Z5332 u20 20) u23 23) u84 84) u87 87)⟩,⟨(R u65 Z440 65),(R Z2020 u47 47),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z5567 u23 23) u87 87)⟩,⟨Z776,(R u107 Z2232 107),Z3672,(R Z6064 u92 92)⟩,⟨(R u30 Z1319 30),(R u49 Z2492 49),(R (R Z4944 u20 20) u84 84),Z6608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7305 u16 16),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1409 u92 92),(R u118 (R u113 Z2554 113) 118),Z4991⟩,⟨Z328,(R u107 Z1827 107),(R u128 Z2883 128),(R (R Z5382 u20 20) u84 84)⟩,⟨(R u43 Z530 43),Z2062,Z3384,Z5654⟩,⟨(R (R (R Z957 u17 17) u20 20) u23 23),(R u124 (R u107 Z2276 107) 124),Z3773,Z6216⟩⟩,⟨⟨(R u1 Z91 1),(R Z1515 u94 94),(R Z2651 u20 20),(R (R Z5202 u20 20) u84 84)⟩,⟨Z366,Z1885,(R u124 Z2986 124),(R (R Z5517 u23 23) u87 87)⟩,⟨Z602,Z2099,Z3493,Z5745⟩,⟨(R u118 (R u86 Z1137 86) 118),(R u109 Z2326 109),Z3882,Z6340⟩⟩,⟨⟨(R Z188 u84 84),(R u63 Z1588 63),(R u118 (R u86 Z2773 86) 118),Z5245⟩,⟨Z393,(R Z1966 u54 54),(R u63 (R u45 Z3119 45) 63),(R (R Z5538 u23 23) u87 87)⟩,⟨(R u30 (R u14 Z688 14) 30),Z2206,Z3613,Z6008⟩,⟨Z1284,(R Z2381 u78 78),Z4834,Z6468⟩⟩,⟨⟨(R u65 Z239 65),(R u128 Z1661 128),(R (R Z2839 u87 87) u127 127),(R (R (R (R Z5336 u20 20) u23 23) u84 84) u87 87)⟩,⟨(R u14 Z472 14),Z2043,(R u128 (R u124 Z3302 124) 128),(R (R Z5577 u23 23) u87 87)⟩,⟨Z811,(R u107 Z2237 107),Z3684,Z6084⟩,⟨(R u30 Z1326 30),(R u113 Z2506 113),(R (R Z4967 u23 23) u87 87),Z6680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6919 u16 16),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R Z1354 u92 92) u94 94),Z2522,(R (R Z4973 u23 23) u87 87)⟩,⟨(R u14 Z265 14),(R Z1754 u33 33),(R (R Z2861 u54 54) u64 64),(R (R Z5352 u20 20) u84 84)⟩,⟨Z499,Z2049,(R u128 (R Z3314 u127 127) 128),Z5593⟩,⟨Z823,(R u43 Z2243 43),Z3735,Z6116⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7343 u16 16) u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1439 u20 20) u60 60),Z2575,Z5005⟩,⟨Z348,Z1850,Z2942,(R (R Z5398 u20 20) u84 84)⟩,⟨(R u107 Z548 107),Z2067,Z3433,Z5685⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),(R u45 Z2310 45),Z3842,(R Z6264 u16 16)⟩⟩,⟨⟨(R u65 Z118 65),(R u30 (R u14 Z1529 14) 30),(R u49 Z2694 49),(R (R Z5224 u23 23) u87 87)⟩,⟨Z380,(R u45 Z1904 45),(R u63 (R u43 Z3018 43) 63),(R (R Z5524 u23 23) u87 87)⟩,⟨(R Z617 u92 92),(R u109 (R u107 Z2129 107) 109),Z3501,Z5818⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R u45 Z2332 45),Z4740,Z6384⟩⟩,⟨⟨Z194,Z1610,(R u118 (R u86 Z2780 86) 118),Z5287⟩,⟨Z400,(R u118 Z1985 118),(R u109 Z3150 109),(R (R Z5552 u23 23) u87 87)⟩,⟨(R (R Z748 u16 16) u47 47),(R u43 Z2224 43),Z3635,Z6036⟩,⟨(R Z1306 u81 81),(R (R Z2457 u16 16) u47 47),Z4924,Z6508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7177 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1360,(R u49 Z2531 49),Z4979⟩,⟨(R u86 Z289 86),(R Z1780 u97 97),(R u128 (R u118 Z2868 118) 128),(R (R Z5367 u20 20) u84 84)⟩,⟨(R Z506 u78 78),Z2054,Z3322,Z5604⟩,⟨(R Z829 u78 78),(R u43 Z2249 43),Z3760,Z6144⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7371 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1475 30),(R u49 Z2591 49),Z5024⟩,⟨(R Z352 u87 87),Z1866,Z2965,(R (R Z5509 u23 23) u87 87)⟩,⟨(R u107 Z557 107),Z2084,Z3462,Z5723⟩,⟨(R u86 Z1077 86),(R u109 Z2315 109),Z3866,Z6300⟩⟩,⟨⟨(R u65 Z130 65),Z1572,(R u118 (R u113 Z2714 113) 118),(R (R Z5228 u23 23) u87 87)⟩,⟨Z384,(R u109 Z1930 109),(R u107 Z3041 107),(R (R Z5528 u23 23) u87 87)⟩,⟨(R u45 (R u14 Z628 14) 45),Z2177,Z3545,Z5960⟩,⟨(R u86 Z1241 86),(R u45 (R u14 Z2336 14) 45),(R (R Z4792 u20 20) u84 84),Z6424⟩⟩,⟨⟨(R u1 Z206 1),Z1625,(R u63 Z2792 63),(R (R (R (R Z5329 u20 20) u23 23) u84 84) u87 87)⟩,⟨Z429,Z2006,(R (R Z3179 u54 54) u64 64),(R (R Z5557 u23 23) u87 87)⟩,⟨Z773,(R u107 Z2228 107),Z3654,Z6052⟩,⟨(R u30 Z1313 30),Z2483,Z4935,(R Z6548 u92 92)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7296 u16 16),Z35,Z35⟩,Z1398,(R u113 Z2551 113),Z4986⟩,⟨Z318,(R Z1807 u33 33),(R u128 (R u118 Z2877 118) 128),(R (R Z5375 u20 20) u84 84)⟩,⟨(R u43 Z521 43),Z2058,Z3357,Z5628⟩,⟨(R u86 Z926 86),(R u124 (R u107 Z2271 107) 124),Z3764,Z6184⟩⟩,⟨⟨(R u65 Z71 65),Z1509,(R u113 Z2614 113),(R (R Z5196 u20 20) u84 84)⟩,⟨Z359,Z1879,Z2978,(R (R Z5514 u23 23) u87 87)⟩,⟨(R Z587 u16 16),Z2094,Z3488,Z5738⟩,⟨(R u118 (R u86 Z1128 86) 118),(R u109 Z2320 109),Z3878,Z6324⟩⟩,⟨⟨Z172,(R u63 Z1582 63),(R u118 Z2768 118),(R (R Z5233 u23 23) u87 87)⟩,⟨Z390,Z1950,Z3105,(R (R Z5535 u23 23) u87 87)⟩,⟨(R u109 Z660 109),Z2203,Z3557,Z5976⟩,⟨(R (R Z1252 u84 84) u87 87),(R u109 Z2357 109),(R (R Z4815 u23 23) u87 87),Z6444⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1650 u16 16) u64 64),(R (R Z2835 u87 87) u127 127),(R (R (R (R Z5333 u20 20) u23 23) u84 84) u87 87)⟩,⟨Z459,(R Z2021 u47 47),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z5568 u23 23) u87 87)⟩,⟨Z808,(R u107 Z2234 107),Z3675,Z6072⟩,⟨(R u30 Z1320 30),(R u49 Z2495 49),(R (R Z4947 u20 20) u84 84),Z6620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7312 u16 16),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1410 u92 92),(R u118 (R u113 Z2555 113) 118),Z4997⟩,⟨Z330,(R u107 Z1828 107),(R u128 Z2884 128),(R (R Z5383 u20 20) u84 84)⟩,⟨(R u43 Z531 43),Z2063,Z3385,Z5655⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),(R u107 Z2277 107),Z3800,(R Z6236 u16 16)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1516 u94 94),(R u124 Z2662 124),(R (R Z5203 u20 20) u84 84)⟩,⟨Z372,Z1887,(R u124 Z2988 124),(R (R Z5519 u23 23) u87 87)⟩,⟨(R Z612 u92 92),Z2100,Z3495,Z5748⟩,⟨(R u118 (R u86 Z1140 86) 118),(R u109 Z2327 109),Z3884,Z6352⟩⟩,⟨⟨(R Z190 u84 84),(R u63 Z1591 63),(R u118 (R u86 Z2776 86) 118),Z5253⟩,⟨Z394,(R Z1967 u54 54),(R u63 (R u45 Z3121 45) 63),(R (R Z5540 u23 23) u87 87)⟩,⟨(R (R u14 Z693 14) u16 16),(R u43 Z2213 43),Z3614,Z6012⟩,⟨Z1287,(R u109 (R u107 Z2409 107) 109),Z4838,Z6472⟩⟩,⟨⟨Z244,(R (R Z1672 u92 92) u94 94),Z2840,(R (R (R (R Z5338 u20 20) u23 23) u84 84) u87 87)⟩,⟨(R u14 Z478 14),Z2044,(R u128 (R u124 Z3303 124) 128),(R (R Z5579 u23 23) u87 87)⟩,⟨Z812,(R u107 Z2238 107),Z3708,Z6092⟩,⟨Z1341,(R u113 Z2508 113),(R (R Z4968 u23 23) u87 87),Z6684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13325 ok13325)
