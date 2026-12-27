import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s13076 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 62127843418129) (lf 900799095143366672) (lf 7822320312737077985344)) (node (lf 10035389073414974177288) (lf 7315693605) (lf 1144001175226662940) (lf 129753781469226)) (node (lf 11342766217) (lf 2072827) (lf 864777994169171998) (lf 11342766217)) (node (lf 614467) (lf 3473749) (lf 7822338316140471222316) (lf 614467))) (node (node (lf 1122439) (lf 8855446076609906933904) (lf 9371657637358869921808) (lf 8855355999663247949896)) (node (lf 954862087049461892) (lf 110016382146554406048989228) (lf 113254932627484) (lf 954862087049461892)) (node (lf 1466419) (lf 3178765) (lf 7600959365160463040542) (lf 1466419)) (node (lf 12101460473106039078920) (lf 3457393) (lf 7600923348458071916596) (lf 12101460473106039078920))) (node (node (lf 13624500363) (lf 614427) (lf 1080943082922786832) (lf 8855392031758801862734)) (node (lf 1302559) (lf 140203907735759) (lf 1144024264971190300) (lf 1302559)) (node (lf 1556658) (lf 3522847) (lf 9298167906335885885470) (lf 1556658)) (node (lf 59928551710733) (lf 3473791) (lf 9371954894725486215220) (lf 59928551710733))) (node (node (lf 7527046280383705464964) (lf 15101305045) (lf 9298113855443775946768) (lf 90169349013516)) (node (lf 417827) (lf 2056315) (lf 9297915704756752678942) (lf 417827)) (node (lf 16912908460) (lf 3522881) (lf 7822338313941447966760) (lf 16912908460)) (node (lf 1504262754050629646) (lf 105564055535674) (lf 1135019264605519930) (lf 1504262754050629646)))) (node (node (node (lf 1204359) (lf 62128917192721) (lf 1080943082922541072) (lf 7822338327135587500096)) (node (lf 9731940489) (lf 16107765928) (lf 810742494416699420) (lf 114362363281476)) (node (lf 10994736873683535806474) (lf 1720444884832141374) (lf 954849988058759198) (lf 10994736873683535806474)) (node (lf 46734143692805) (lf 3391835) (lf 9372080991117006307372) (lf 46734143692805))) (node (node (lf 13490004103) (lf 1531274456747122708) (lf 9297915697060171284496) (lf 8855392028460266979400)) (node (lf 1212552) (lf 130307900154029) (lf 138546787074076) (lf 1212552)) (node (lf 1482805) (lf 3457297) (lf 9371846796239801221150) (lf 1482805)) (node (lf 1646729) (lf 3187075) (lf 8265042163909842763828) (lf 1646729))) (node (node (lf 24740957921293) (lf 1663131) (lf 7822284257551779889168) (lf 9372081009808703979598)) (node (lf 1288063580368977934) (lf 1974385) (lf 1080977167783411740) (lf 1288063580368977934)) (node (lf 4362510377) (lf 3309867) (lf 9372080983420424912926) (lf 4362510377)) (node (lf 59928551661581) (lf 954852740864573456) (lf 927847081589604410) (lf 59928551661581))) (node (node (lf 17043571204107) (lf 16980353229) (lf 9372080975723843518480) (lf 107761535320076)) (node (lf 1466531) (lf 8523833459) (lf 8264916051025648255006) (lf 1466531)) (node (lf 69823350956063) (lf 3244363) (lf 8265096200508301541416) (lf 69823350956063)) (node (lf 44535523156041) (lf 954868685058244672) (lf 1144027563506122810) (lf 44535523156041)))) (node (node (node (lf 9463472261) (lf 123709085573321) (lf 711647909854298128) (lf 8265096213702441074752)) (node (lf 12013756563) (lf 7449960491) (lf 98959939239964) (lf 129755526299716)) (node (lf 1417261) (lf 17114808558) (lf 1144001175226892318) (lf 1417261)) (node (lf 112163609419908) (lf 3408225) (lf 927840484519788596) (lf 112163609419908))) (node (node (lf 13490069641) (lf 729111) (lf 8264952072126085890064) (lf 9372026963314640552008)) (node (lf 3959676955) (lf 1957999) (lf 927847081589604380) (lf 3959676955)) (node (lf 12148170917) (lf 3440925) (lf 9298077834343338311710) (lf 12148170917)) (node (lf 5302231115) (lf 3416479) (lf 9371864822732938641460) (lf 5302231115))) (node (node (lf 95117487743115) (lf 8389402717) (lf 7822320286348798918672) (lf 9372026969911710318676)) (node (lf 1843359) (lf 1990835) (lf 1135030259721961500) (lf 1843359)) (node (lf 94905178124557991190806554) (lf 3506491) (lf 927833887450021928) (lf 94905178124557991190806554)) (node (lf 8117504253868195217548) (lf 139648916504604) (lf 1135012667535654970) (lf 8117504253868195217548))) (node (node (lf 9961593089371192508422) (lf 193520556802136) (lf 864777994168942620) (lf 90169885884436)) (node (lf 810742502202319010) (lf 17114816755) (lf 7379508364282998194206) (lf 810742502202319010)) (node (lf 17114341567) (lf 3490125) (lf 9371954888128416448552) (lf 17114341567)) (node (lf 53331750412361) (lf 1144026463994478659) (lf 1144030862041055290) (lf 53331750412361)))) (node (node (node (lf 13221601413) (lf 114912724066449) (lf 7822131135164449013776) (lf 9298167925027583557696)) (node (lf 46732801187861) (lf 9224444023324234301610) (lf 1144013269854748700) (lf 46732801187861)) (node (lf 59926403915789) (lf 3195139) (lf 8855301933377975222302) (lf 59926403915789)) (node (lf 13826064518) (lf 3514795) (lf 1135006070465839156) (lf 13826064518))) (node (node (lf 2885787659) (lf 6510288969) (lf 918813493921529872) (lf 9371900864724097204300)) (node (lf 10478164980977407000588) (lf 69826438291535) (lf 1135012667535654940) (lf 10478164980977407000588)) (node (lf 12148170901) (lf 3359007) (lf 8855392005370522796062) (lf 12148170901)) (node (lf 13758980235) (lf 3539325) (lf 8855392017465150701620) (lf 13758980235))) (node (node (lf 112711552868493) (lf 6241820701) (lf 9371864802941729341456) (lf 9372081028500401651824)) (node (lf 1843393) (lf 2072789) (lf 6641584558137745408030) (lf 1843393)) (node (lf 16980025517) (lf 3408193) (lf 1134999473396072488) (lf 16980025517)) (node (lf 8707854109071898083468) (lf 1134996726899245086) (lf 1135017065582231610) (lf 8707854109071898083468))) (node (node (lf 13892837519) (lf 106994141370981130044981282) (lf 954849988058529820) (lf 97867541135396)) (node (lf 1384615) (lf 208915598884956) (lf 8264952079822667284510) (lf 1384615)) (node (lf 17114325151) (lf 3539279) (lf 954857684640153644) (lf 17114325151)) (node (lf 53331750395977) (lf 711647907975233552) (lf 1135039055815114810) (lf 53331750395977))))) (node (node (node (node (lf 1138821) (lf 62128917192777) (lf 927820693310242832) (lf 8855337980866691924032)) (node (lf 1225023080250851340) (lf 1974473) (lf 1008898681950502940) (lf 1458226)) (node (lf 11342749833) (lf 2072813) (lf 900806791725006878) (lf 11342749833)) (node (lf 1613893) (lf 3490133) (lf 9371864818334892130348) (lf 1613893))) (node (node (lf 1122313) (lf 1744981) (lf 756683906128085008) (lf 9371864833728054919240)) (node (lf 2080563219) (lf 139104396091627) (lf 116553870163996) (lf 2080563219)) (node (lf 12148170899) (lf 3211535) (lf 7822320294045380313118) (lf 12148170899)) (node (lf 13490495625) (lf 3482023) (lf 8265006135112823734324) (lf 13490495625))) (node (node (lf 1155085) (lf 1007643) (lf 1134986279256539152) (lf 9298113889528636407886)) (node (lf 1288046537603203086) (lf 17114734831) (lf 954875276826345500) (lf 1288046537603203086)) (node (lf 1458342) (lf 3227941) (lf 9371954882630858309662) (lf 1458342)) (node (lf 59928820162629) (lf 3506559) (lf 9372026952319524274228) (lf 59928820162629))) (node (node (lf 918828891648401546) (lf 15101305037) (lf 9371900831738748370960) (lf 93467883945996)) (node (lf 1351843) (lf 8523849851) (lf 9371702681051725103134) (lf 1351843)) (node (lf 1564735) (lf 3547567) (lf 9298077839840896450600) (lf 1564735)) (node (lf 1504262753983479822) (lf 116559171977274) (lf 1144026463994478650) (lf 1504262753983479822)))) (node (node (node (lf 1204363) (lf 123709085573325) (lf 1134986279256293392) (lf 8855355995265201438784)) (node (lf 114908697043081) (lf 1925227) (lf 94561892663324) (lf 1704016)) (node (lf 11611234443) (lf 1720444884832075838) (lf 1008893184392511518) (lf 11611234443)) (node (lf 117111747322053) (lf 3490139) (lf 864790088797077556) (lf 117111747322053))) (node (node (lf 9731907717) (lf 1531274456545656852) (lf 810727101656629264) (lf 9298113886230101524552)) (node (lf 1269787) (lf 139104396091597) (lf 139646432919580) (lf 1269787)) (node (lf 3557187621) (lf 3522833) (lf 7822338308443889827870) (lf 3557187621)) (node (lf 13490495625) (lf 3219847) (lf 9371846808334429126708) (lf 13490495625))) (node (node (lf 42333143965709) (lf 137453719077018) (lf 8855301925681393827856) (lf 8855446078252865290324)) (node (lf 104464276209806) (lf 62129856946257) (lf 1144027563506122780) (lf 104464276209806)) (node (lf 11585104751532957909018) (lf 3326251) (lf 7084360464600666636328) (lf 11585104751532957909018)) (node (lf 100344237589254090412032012) (lf 1144003925214478352) (lf 954868679756480570) (lf 100344237589254090412032012))) (node (node (lf 17043571204103) (lf 1843297) (lf 756691601501437980) (lf 114358605185036)) (node (lf 29140078370853) (lf 8523833403) (lf 9297933719155262193694) (lf 29140078370853)) (node (lf 69823216705567) (lf 3293515) (lf 8855392010868080934952) (lf 69823216705567)) (node (lf 53331750412365) (lf 1008911880586788928) (lf 1008922871206674490) (lf 53331750412365)))) (node (node (node (lf 10000343173) (lf 132506252353743) (lf 7084261372214724771856) (lf 8855392024062220468288)) (node (lf 1220629) (lf 16846282987) (lf 864790088797028380) (lf 129756331606096)) (node (lf 24741897609229) (lf 17114808510) (lf 7379562407478526738462) (lf 24741897609229)) (node (lf 116561655931012) (lf 3440993) (lf 954862082686664756) (lf 116561655931012))) (node (node (lf 13490266249) (lf 974871) (lf 9371756716550672252944) (lf 9372081006510169096264)) (node (lf 10671579283) (lf 69826572574827) (lf 954868679756480540) (lf 10671579283)) (node (lf 12148170901) (lf 3473693) (lf 9371864810638310735902) (lf 12148170901)) (node (lf 99740291179273090748661770) (lf 3441021) (lf 7822347327737772490804) (lf 99740291179273090748661770))) (node (node (lf 112711552835723) (lf 6510321693) (lf 8855337954478412857360) (lf 9372081013107238862932)) (node (lf 12953313425) (lf 2072819) (lf 1144037459110920220) (lf 12953313425)) (node (lf 12953493677) (lf 3522875) (lf 954855485616898088) (lf 12953493677)) (node (lf 8707800064226900869260) (lf 89620801339422) (lf 1144019866924613690) (lf 8707800064226900869260))) (node (node (lf 13892722831) (lf 193520556802128) (lf 900806791724777500) (lf 1212436)) (node (lf 810740302977712260) (lf 17114816747) (lf 7527082316872943042590) (lf 810740302977712260)) (node (lf 1564831) (lf 3359055) (lf 810742494819418156) (lf 1564831)) (node (lf 62128917192783) (lf 1008922875703066708) (lf 1080987063388209210) (lf 62128917192783)))) (node (node (node (lf 11074183301) (lf 132506252353741) (lf 8264852992934283558928) (lf 9371954901322555981888)) (node (lf 14295408787) (lf 1941613) (lf 105557411708956) (lf 14295408787)) (node (lf 1062944631225090188) (lf 3227907) (lf 9298023791147809767454) (lf 1062944631225090188)) (node (lf 1477229061658452036) (lf 3539297) (lf 1144013269854797876) (lf 1477229061658452036))) (node (node (lf 5033517067) (lf 1007709) (lf 927820693310488592) (lf 9371954907919625748556)) (node (lf 1279072873654468628) (lf 140203907735787) (lf 1144019866924613660) (lf 1279072873654468628)) (node (lf 1482917) (lf 3408159) (lf 9298113863140357341214) (lf 1482917)) (node (lf 15772278987) (lf 3359103) (lf 9371900851529957670964) (lf 15772278987))) (node (node (lf 112711552835717) (lf 8389369933) (lf 7822347307946563190800) (lf 93467615510536)) (node (lf 123158188507280) (lf 2072757) (lf 756691602709479454) (lf 123158188507280)) (node (lf 12886376620) (lf 3440961) (lf 1144006672785031208) (lf 12886376620)) (node (lf 61028197556239) (lf 1135001675037114412) (lf 1144024264971190330) (lf 61028197556239))) (node (node (lf 1187857) (lf 1990891) (lf 1008893184392282140) (lf 129753378816036)) (node (lf 1368199) (lf 1711436586065690716) (lf 8855247890182446678046) (lf 1368199)) (node (lf 1581121) (lf 3375445) (lf 1008900880973905964) (lf 1581121)) (node (lf 44535388905489) (lf 756683904920027152) (lf 1144046255204073530) (lf 44535388905489))))) (node (node (node (node (lf 1204357) (lf 53331750363153) (lf 954842291477118992) (lf 9371846814931498893376)) (node (lf 1225023080250851336) (lf 1974441) (lf 1080956277062172700) (lf 129755123646526)) (node (lf 92919873962120) (lf 2072797) (lf 918821190502924318) (lf 92919873962120)) (node (lf 46734412161093) (lf 3539285) (lf 9298167914032467279916) (lf 46734412161093))) (node (node (lf 40134926016521) (lf 1531274456747122756) (lf 7822176171160722800656) (lf 7822347338732888768584)) (node (lf 2080563207) (lf 132507057873101) (lf 123151745237020) (lf 2080563207)) (node (lf 16308936883) (lf 3375377) (lf 8855337962174994251806) (lf 16308936883)) (node (lf 1712329) (lf 3252619) (lf 8855301945472603127860) (lf 1712329))) (node (node (lf 15944059559947) (lf 1558312547454107674) (lf 1143993478645497872) (lf 9371900865823608832078)) (node (lf 1288063580369010710) (lf 16175194319) (lf 1080976068271767580) (lf 1288063580369010710)) (node (lf 1556646) (lf 3375401) (lf 9298239963929923944478) (lf 1556646)) (node (lf 44535388872717) (lf 734173610343907344) (lf 900825483422728250) (lf 44535388872717))) (node (node (lf 918828891648401540) (lf 16980386013) (lf 9371954874934276915216) (lf 107761535320076)) (node (lf 1368227) (lf 8389615723) (lf 6641602572536254922782) (lf 1368227)) (node (lf 35738356244511) (lf 3408201) (lf 9371864816135868874792) (lf 35738356244511)) (node (lf 1071971074416656526) (lf 139646432919587) (lf 954876376337989690) (lf 1071971074416656526)))) (node (node (node (lf 729663413244969092) (lf 132505178595533) (lf 1143993478645252112) (lf 7822347334334842257472)) (node (lf 14026940553) (lf 7315742795) (lf 1135001672419213340) (lf 114361960628286)) (node (lf 15772000427) (lf 1720444884563640382) (lf 1080950779504181278) (lf 15772000427)) (node (lf 117111747289221) (lf 3318163) (lf 900818886352912436) (lf 117111747289221))) (node (node (lf 13490004101) (lf 120960574849172) (lf 7084360451406527102992) (lf 9371900862525073948744)) (node (lf 2080612379) (lf 139104396091565) (lf 900825483422728220) (lf 2080612379)) (node (lf 3557187605) (lf 3375389) (lf 8265060166213724373022) (lf 3557187605)) (node (lf 14027399305) (lf 3375485) (lf 7822338320538517733428) (lf 14027399305))) (node (node (lf 42334217805837) (lf 6510321749) (lf 9371810759746200797200) (lf 9298167936022699835476)) (node (lf 1302673) (lf 202317723697232) (lf 1135023662652096540) (lf 1302673)) (node (lf 11585104751532957843482) (lf 3359035) (lf 9371756729744811786280) (lf 11585104751532957843482)) (node (lf 100344827939109294114947084) (lf 89620801110044) (lf 1008911876090232890) (lf 100344827939109294114947084))) (node (node (lf 43432789811215) (lf 1585320401323098192) (lf 810734797835190300) (lf 129751768203276)) (node (lf 88255274414894044026257412) (lf 17114833147) (lf 810734798238023710) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 3342667) (lf 9298113868637915480104) (lf 1581247)) (node (lf 62127843434573) (lf 954875282128011340) (lf 1080980466318344250) (lf 62127843434573)))) (node (node (node (lf 11074084997) (lf 123709085556937) (lf 7379409277394614468624) (lf 9298113881832055013440)) (node (lf 46731190509587) (lf 16040943819) (lf 954862082686615580) (lf 46731190509587)) (node (lf 59926403964965) (lf 17114710206) (lf 7822284265248361283614) (lf 59926403964965)) (node (lf 1695945) (lf 3473761) (lf 1008905279020417076) (lf 1695945))) (node (node (lf 7379454313395251101828) (lf 6510288981) (lf 864770297587777552) (lf 8265096220299510841420)) (node (lf 10671579275) (lf 69826572574799) (lf 1008911876090232860) (lf 10671579275)) (node (lf 1482931) (lf 3490077) (lf 7822347315643144585246) (lf 1482931)) (node (lf 13893214411) (lf 3473789) (lf 9371873829932193398836) (lf 13893214411))) (node (node (lf 95117487743109) (lf 6241820749) (lf 9371846788543219826704) (lf 9372026976508780085344)) (node (lf 1581201) (lf 1990869) (lf 1144046255204073500) (lf 1581201)) (node (lf 16980123829) (lf 3350935) (lf 1008898681950650408) (lf 16980123829)) (node (lf 8707854109071898132620) (lf 900809546275553310) (lf 954873077803057210) (lf 8707854109071898132620))) (node (node (lf 10671480971) (lf 193520556769360) (lf 918821190502694940) (lf 97866467393556)) (node (lf 810742502000967812) (lf 1711436586065690716) (lf 7600869293167915466782) (lf 810742502000967812)) (node (lf 2089151) (lf 3408207) (lf 8264952087519248678956) (lf 2089151)) (node (lf 53331750412305) (lf 1144046255204073507) (lf 1135030259721961530) (lf 53331750412305)))) (node (node (node (lf 13221798021) (lf 132505178579089) (lf 8855148803294062952464) (lf 9372081002112122585152)) (node (lf 12147925125) (lf 68727060930637) (lf 109955995090972) (lf 12147925125)) (node (lf 12819194023) (lf 3293443) (lf 9371810767442782191646) (lf 12819194023)) (node (lf 12101460473106039078920) (lf 3309923) (lf 7379562419573154644020) (lf 12101460473106039078920))) (node (node (lf 10403029131) (lf 761883) (lf 954842291477364752) (lf 9372026965513663807564)) (node (lf 1279072873654468620) (lf 132507192090831) (lf 927851479636181020) (lf 1279072873654468620)) (node (lf 1482901) (lf 3473695) (lf 9371900839435329765406) (lf 1482901)) (node (lf 1679437) (lf 3383707) (lf 8855446060660679245876) (lf 1679437))) (node (node (lf 774698310208405636) (lf 6241755165) (lf 8265096187314162008080) (lf 114358336749576)) (node (lf 303139) (lf 1745077) (lf 7822176178857304195102) (lf 303139)) (node (lf 16913006772) (lf 3473729) (lf 9371810772940340330536) (lf 16913006772)) (node (lf 1504262754050629706) (lf 98959939239971) (lf 954875276826345530) (lf 1504262754050629706))) (node (node (lf 9346855575561) (lf 1925283) (lf 1080950779503951900) (lf 1343524)) (node (lf 2751766537) (lf 1711436586065690716) (lf 9297969747952281223198) (lf 2751766537)) (node (lf 21475369022) (lf 3391829) (lf 1135001672419328044) (lf 21475369022)) (node (lf 62128917192781) (lf 79168729743376) (lf 1144052852273938490) (lf 62128917192781))))) (node (node (node (node (lf 1138823) (lf 62127843385361) (lf 1008885487810871312) (lf 7600977398250670227520)) (node (lf 1225023080250834952) (lf 1646761) (lf 1144006672784883740) (lf 1556542)) (node (lf 1400875) (lf 1720444884832141422) (lf 927828389891883038) (lf 1400875)) (node (lf 55531042054213) (lf 3359067) (lf 9371954890327439704108) (lf 55531042054213))) (node (node (lf 9731907719) (lf 12544200349672429617172) (lf 8264898028930557345808) (lf 9371873840927309676616)) (node (lf 1220745) (lf 132507057873069) (lf 131948912001052) (lf 1220745)) (node (lf 1089970077883973778) (lf 3408145) (lf 9298059819944828796958) (lf 1089970077883973778)) (node (lf 14027399305) (lf 3449251) (lf 9371810779537410097204) (lf 14027399305))) (node (node (lf 15944059559941) (lf 1810635) (lf 7379562399781945344016) (lf 9372026966613175435342)) (node (lf 1288063580369010702) (lf 17114718443) (lf 1144026463994478620) (lf 1288063580369010702)) (node (lf 12752142502) (lf 3162411) (lf 9372026940224896368670) (lf 12752142502)) (node (lf 59928820162573) (lf 89619861815312) (lf 918839882200645690) (lf 59928820162573))) (node (node (lf 1171471) (lf 14832804045) (lf 9372026932528314974224) (lf 129751768203276)) (node (lf 1400995) (lf 8389615675) (lf 774706001218994206) (lf 1400995)) (node (lf 69823350956091) (lf 3424585) (lf 7822347321140702724136) (lf 69823350956091)) (node (lf 1712209) (lf 139646432993338) (lf 1135020364117164090) (lf 1712209)))) (node (node (node (lf 1409392645) (lf 114912858316945) (lf 6641539514444890226704) (lf 9371873836529263165504)) (node (lf 12013707411) (lf 7315742763) (lf 1144008871808172060) (lf 114362363281476)) (node (lf 1053936882281627786) (lf 14093884496544902529086) (lf 1134993975837933598) (lf 1053936882281627786)) (node (lf 116561924391109) (lf 3375457) (lf 918833285130829876) (lf 116561924391109))) (node (node (lf 11342585993) (lf 974937) (lf 7822230214356251344912) (lf 9371954905720602493000)) (node (lf 3959660571) (lf 139104127393965) (lf 918839882200645660) (lf 3959660571)) (node (lf 3557072917) (lf 3391773) (lf 8855355976573503766558) (lf 3557072917)) (node (lf 1663051) (lf 3391869) (lf 8265060178308352278580) (lf 1663051))) (node (node (lf 81000834017446539126980612) (lf 6510321741) (lf 7527172381168909221904) (lf 9371954912317672259668)) (node (lf 1581215) (lf 132507124990160) (lf 1144030862041055260) (lf 1581215)) (node (lf 11585104749883086422042) (lf 3391803) (lf 864783491727310888) (lf 11585104749883086422042)) (node (lf 8707854109071898132676) (lf 123156241842204) (lf 1080969471201902650) (lf 8707854109071898132676))) (node (node (lf 43432789794827) (lf 1585320401323098192) (lf 86865311154204) (lf 90169885884436)) (node (lf 99517413531813) (lf 16980599019) (lf 7084360459103108497438) (lf 99517413531813)) (node (lf 17114341567) (lf 3457357) (lf 9371900844932887904296) (lf 17114341567)) (node (lf 44535523155985) (lf 1144026463994478627) (lf 1135023662652096570) (lf 44535523155985)))) (node (node (node (lf 13221568645) (lf 132505178579145) (lf 7526983229984559317008) (lf 9371900858127027437632)) (node (lf 46731190509573) (lf 15772246187) (lf 1008905279020367900) (lf 46731190509573)) (node (lf 59926403964941) (lf 140204511707326) (lf 8265006123018195828766) (lf 59926403964941)) (node (lf 1646727) (lf 3490145) (lf 1080962874132086836) (lf 1646727))) (node (node (lf 1006739467) (lf 5973385289) (lf 900799095143612432) (lf 9298113888429124780108)) (node (lf 1279038238836817932) (lf 69826438324303) (lf 1080969471201902620) (lf 1279038238836817932)) (node (lf 12148170917) (lf 3522845) (lf 8265096195010743402526) (lf 12148170917)) (node (lf 15772262603) (lf 3506557) (lf 8265096207105371308084) (lf 15772262603))) (node (node (lf 112709673787525) (lf 8389369941) (lf 8855355968876922372112) (lf 9372081019704308629600)) (node (lf 1843345) (lf 1990837) (lf 1144052852273938460) (lf 1843345)) (node (lf 16980123821) (lf 3375425) (lf 1080956277062320168) (lf 16980123821)) (node (lf 8707854107422429315212) (lf 954852741804097566) (lf 1008916274136809530) (lf 8707854107422429315212))) (node (node (lf 10671480967) (lf 15101296848) (lf 927828389891653660) (lf 93469494558756)) (node (lf 1368103) (lf 208915598884972) (lf 7822230222052832739358) (lf 1368103)) (node (lf 17114325151) (lf 3457359) (lf 9371756731943835041836) (lf 17114325151)) (node (lf 62127843434513) (lf 1144046255204073539) (lf 1144037459110920250) (lf 62127843434513)))) (node (node (node (lf 11208302727) (lf 132506252353737) (lf 9297870661063897497616) (lf 7822338331533634011208)) (node (lf 14295408773) (lf 68727060930605) (lf 112155286781980) (lf 14295408773)) (node (lf 12819161231) (lf 3326211) (lf 7527172388865490616350) (lf 12819161231)) (node (lf 1477229061658451976) (lf 3244397) (lf 7527136372163099492404) (lf 1477229061658451976))) (node (node (lf 13624254603) (lf 1007691) (lf 1008885487811117072) (lf 9372081008709192351820)) (node (lf 1279072873654419468) (lf 16175194347) (lf 1080973869248479260) (lf 1279072873654419468)) (node (lf 12148056213) (lf 3490079) (lf 8855446048566051340318) (lf 12148056213)) (node (lf 44535388921869) (lf 3408255) (lf 9298167918430513791028) (lf 44535388921869))) (node (node (lf 918813498284261508) (lf 8389369885) (lf 8855391997673941401616) (lf 1114120)) (node (lf 352291) (lf 138554707181748) (lf 8264898036627138740254) (lf 352291)) (node (lf 16913006764) (lf 3506497) (lf 9298059825442386935848) (lf 16913006764)) (node (lf 1504246261309063182) (lf 98960543268916) (lf 1008918473160097850) (lf 1504246261309063182))) (node (node (lf 44531361898509) (lf 16242262178) (lf 1134993975837704220) (lf 104465013653546)) (node (lf 1333088032240467976) (lf 208915598770268) (lf 9371756724247253647390) (lf 1333088032240467976)) (node (lf 1581247) (lf 3424597) (lf 1144008871808286764) (lf 1581247)) (node (lf 53331750395921) (lf 864770297587531792) (lf 7527172407557188288576) (lf 53331750395921))))))
set_option maxRecDepth 524288 in
private def p13076 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb323b7c2e701620d523b6c2eb03b91dae058876982d61aea3b3c23301891cce11b836c8e1705ac3994395849a1c2c1ca42ff84c208b2149c29304fd0bde17b823b05fd1d9615f827e8ec703e40a14133826605023b0c1b105c60772147c28f01d91d7e11c86008e83094439f46d982c6050233cc33902f90f0612f82e70db10aa6154827e872b08d43a04307825e09be0968678835706ac00b819283bb07cc15a83c1060e08bc137839503b90f061e0837703b91d76195839a8eb7012c0434759841609da071c683025a04ac33980e30cf902fe057836c816f02dc11e80be803b006c00e822c8eaf08fc0ee46fb8df607323a9c29d0ea51d56025825d01791d4e17382fa81c7006c0714751847609c23a7c24d0451089e0c282268e9b02bc12f80bc8e970824139472184a61c823a4c0af01791a66155869886fb1abc1be474784b21d1c01f434b869603b21d9c2e307651d1e1c886af0e411d161238276841b08341674743804a02123a0c24d04dd1cfe058816b05d60f0a39ec16f06270bc4189473b815a03121c0c06d03bd072e12a81cb07020892197c1b100da077c197837486a7052c1a983b88e731bcc138438d8d5e1b2c1c64737847e073239ac3b70de609ca399c06d018d01de126823503f206141ce407580ea01dc0064731841a06d41d14699841a1a62146c28d06a91cbe01780a880030c6c000472d87260d9c0cf439586ee0e52395c2b503c11c3616386b08df304d40a146ab80ce032a34fc06d0e551a5e1bb833c8033073c00c8192877b06dc13f43b182e60c42030c243061100f601e8060875706841b2c36504490e96132827687470b140f242f585c60bd21c0c36907010e7611386a9072209ba1ccc2e306110e3638382f882f305e437c431d82c6032a13cc31d04f10e2e12f86dc862303e40a242ed85da0c421c4c29b03a9004e009801704590e1e130827686df058c05a436d84b21c3213ec25f04f90dae12686aa86c705ac34b410981a21a7a076c0df0211037606e80ec86a70d8c1a942458732091219ac39906690a5e1d2829686330eac18c436987460dba194c3a306510c861d8832086ab0ef41b4434d877a0d3218dc355063506ce1c681b284f30e7413c4245871609121b4c38704890c861c4824483670dac0d9431f86d206ca18dc36d0365000618f8000852f0c6c000413781d20a5a07ac1370641038e07180f481e7038c079412781d2049a073c16f0df1010607380408e57030c394c24103bd1c9e0da81d4806300c4054472584be1bc2391c3b706e30e641b843b384be0eca390c0ad01751c7e171825f05f10ece17c809907651ace16b86b2874f097c38641f183e2067a078c0e301e10d9e1d38366866f0d8c19b471d84ca1c02151c2a304fd0eee1de83bb06111b7e17686de8e3708e438cc025033d1c5e12982eb0db302bc0b583c38db208c411783c28e2b06c40ee46e385da1b8a389c6af06b102e612e80b88d73096435c471182d205f2387c09901751c3604c86b8863b00041c6831c8e170e44197c3b1065e02f2384c6af064d0e0e1cc838286570d8c1954373877a0dca383c243047602ea1d0c3a3074102e602580b88e0b0cd41cc83b687870f0c06242f385e605f2015c0930175009e015802700190d3e1d8834e8e0706141124701843e09da1b0c36306c11bfe1e0837787460dda37ec2ab043a075237dc24101791be6176831284db08e4101826c8daf098c10d827684fb02b4171816b017609f436b46e58472081413743978242050219cc35706be0ef41cc8339072e1b94062434186c60d0237bc38f0deb0ef41a6814b02421b321d4c35706be0ef41cc8339072e031411e827085e70ea41dd42f185e60bc413f46f387320e5a378c0af01751bbe0b1817c8ddb0b0c18a46eb82f20c4a374c339077a1b9e1ab817c8dcb08c413846e382ea0c4a370c2d704fd1b7e161831085770b4c17682ba8dbb0b9c17c46db85f20ebe1d783b106b205f215dc311057609fa36cc271071e0ef436bc33907761aea35ec25f0d791b561cb839906bd1b4e1de83ba8da30e3c01f46bd82d21af2367c16d02811b1e128839f0d7e0ebc11786c68d9b05cc0a046cb87620eba364c165016203121d9c3b306fe08a21bec391007d0d961be83b106c91ade17386b68d8f0ec41c8827086ff0e9c1bf46c5826a0502361c2590d551b060af82db02b51aae11a82290d5600fa35fc2e3073e0c241d783b1077d1af6171839f075e0ec419d83bf0d771a7406246b984520dfc1d3833101751ade11a86b585f209c4350c6a1075d1ace13f82f305760c42358c2d304fd0cfe1cc833e8d5f0ec419743a9877a0d5a1cfc2e305f10d1e19c827d877a0cb213dc267031608b2032c27b04fa0244093406380c6000c032413981d2023c09c8296832f065c006431986320002190c0e30d5d07660ec8320868700740c841d987520d1a0e9c1d9048e074a14bc2d1024d043e1cf83a50685010614b8041021d1abe1688127000a03d2356c3bd067102d605980cb016a003214ac2950526092a355c3910d530ec41be46a786fe0e9c19846a584de1a8e19786a187620e420e5c1b103951a7e06c84708d3b08cc184469b842a098c13b4699836a073a34bc0b105d6031c1e1c309067e0e641e14695815e052a059c0b3019500fe11a824d04e100f601e803f0495) (ReplayFast.packedGroup 6 0xa520c6c2670319003e3ba800e845b0cb41cb413f827e08b2063c0ad018d1ca6357839683db096c0f64723812600c2127c24f0ec10dde133822c867b024c147c25f0e4a0cdc1dc86dc83b30bac0b382b505e5013e1178308807301b40fb833d06ee1caa007c2e704be1d3439282fb001e00e402781d9051d1aae17582b50615040e081801483e308e40f8464788ce151c0368646810302f404080ab0d550136026804908b11c6e19687548e2b0e44357874c87331e4c11783988e1b019c0f246eb80f21cc2351c2eb0f41162611b80be89d70bac17943db8d820f6c06784ea8b0b1c340f1457d8096078c35180b6891b0e4c1b382050e350f6e1b885850e2a123412983db0182036c39e85890e7e15f2368c6eb0da11c5606a86c08e1f02c40b282530cf11a7613882310d9103260fb80c886e3036436043158da60dcc0fb8756819305a406441ed83da0a7417a82b5062a0eb2064c2b50d3a01b40644347853a08041b842f385e60c2a0cdc16702f9064e11b818503d2066a062c0ad0e420d1c062405780ae064a386c6a30ea91bee0c1869984d21a6237bc025079309541e4432f84ba0cba377c0fb033101d603a80b48dd705a4394469d867a0ddc37e430d83ca0ac4186433b877e0cec175869d0d9109e61ba833b04f11a2605787ba88c705a4230c7690dcd117e05686e902fa08cc1ab83590da61abc3838308885f094c024842e88bb1c8c17d445b815a1daa228c6ad0e75112605d843d865a1abc3698391061208bc138439f8e0a0e7a217c75d04e5109611f80848833019c37780ca865f02b402581ef065d0bb638682ec880b061434441a789e2061427b4021834e00840cc43c983f606141d543a7815a0e9c1cb83a984621e9c196439784b21c3a1b8c25f00960bd41db833506e21bea18ac3730e290a7e12f829e85370a6c3b84191887a0c54224819108c605b40a08121067e033c20c433f85d602c40b5833e86730b9c34a431586720c540b3843c862b10f418a838f080a0bac3b480af0dee106218ac397062a1174138823908a20a0c22f819508b50e5e18a845d04a6101218bc73902f90bc60ba82c785e20504163812504fd0bc60ba82f1062d0b0e1618782862b10f40688419072e118c175831508c20594058833f02420b6c2178763029210921cbc3150dc6118218ac31506730ce4231431581a2106435e840483cb082c0f2415184be02bc1cb8150852705dc375829306290ce61e48175062506461e4873c82a30b9c0a8406186ae0ea419c86d3045e0182087c1690e521b9a06ec0130321001e08780dc8007001c00180348ceb04bc09586748f7f0934127825309851d763ae8082802b005407946a584b6012c352874c81c304fc07047bd83ea1ec20cfc231033d1eee1c7834d072e052a3dcc3ad07151ede01f86a18d420e2a37fc3730701078e12781ff04e5032606480c70466090412181e30dfe0c3a3dac0ad0dd11afe11786be8f67094c138475181620594063462782d21d421a5c6270506191a18dc31b06951d4636986ad0ea10b7e09a82de8f630944139474f846a1d3a3d5c2350f55089e11b82268ed709443b540e38252038a1d5c23707551ebe0db82988efb09443be87928f370b4416f476981621b4c35682eb0ed1116e139803f08b51d9e3cd839a8ea3031c06482430d391ca635686d306160c341218766875305a41ab835f07521b4c37987510d391b5603f827285730dcc356806d04f31ca4063427584121b5413a406f80de0ae413c445b83e6116a110c7af088e082430141d383ae074c0da82208f5f0814101844a8f5b09441cf420f804200d2039c073041e07960da81e48f570934112479d85ce0a7e14f82fa847f008c05441df86e608fc0ef418d831a08b237ec06d0e550e2609c827a820b010c1c440a184d21bf2047c2b50961006e082808f003602820c8c19104591ce639c835e828f05940b484aa81d309a402c82af0f39039607480e5028d1ea60b281690bb51e9e35686c88f4b06542c8419d83d20672389c17d0e2602f23c2c5d90f0a17823d1c0bb0e2605f23d0c0b1067d1e7e10e81d28eff0d5c090877e8f3b06d410781d48f370d840be470b81621c2a3ccc38b00860edc19a874c8f2f012405e473782ca1b6a374c6e901890da614e825f0096080405e8333066e0da41dc87368db70b9c36d479580da0e823c9c25104e11e461b083848383070417d47058e0a02f23c4c1b10f111a5e03681b10d2d1e3e10882768d2f032434b87888f1b01b40d8825b0162059417380c706420cea3c5c1650ea51e260f781de8f0f07ec0d8838085ef0a6c17b4785830a17ba3c1c17506290d4e1a985cd02d217da1a9c16502d6186a0a8c3530db9038600d80f281bf037c07081508f03023c093477f869a052a3bec6a10db91bb6153827e82df05bc376401f803e00d2229c1f908a51d4e12d83af0ea51cde17d823b0e6d03be14e82f680ab03bc082405180a20154006477b81d203940a1477982d2059c276436584aa0c820cdc36503351dde0ba8310844f0954113477584b61d4a3b9c16d062106ce0c081b2863f060418f431b83020c6a35ec0ad0d791d661318758873b08d4126839c8ee304840a781070262046a3abc2b50eae0c2a3a3c0990e8d1dae171816907850cfe0a58351069e0cfc1df876a87431ba406342cd8742)) (q (ReplayFast.packedGroup 6 0x7e431442558ed21c6a124c0ad015e142201cc0390e15044e119836281e71b2c36e40f1804a1cb202cc0f3010603d4078811300b10876310814a80b3016410cc173028204d43cd405982f201643608253019a06441d88159043215bc0a485ba8433059c07e827e80b3086402c86c08433184c30a80cd032202d635080e880b305e430982530c2e01641c8839b0d5e0cac0668191041205cc0668191055e09a41f480af028a03ec37880bd012602a40218023010a019c06580b503af092400b81d680b3094c13680e90c0201640c84113858603cc089808301e203340c882190dd605cc10e86530c8a1a843de421d84a6059c0db827303ea1cc43214219810603d410e4113810603cc07880f5019a064412981130c2a04641c8827303ea1bac306411387d2044a074c2530e950166157805901d2086422e860d035e1db20f9c0490e2503c604180f301ea09d412a81f30a7214ec12986a101e107ce04180f301ea09d438781f284ff16e40a4856a83e7095430986150a2a0fa40f9815d04fe058c163427f84a61a84138827304da08c41048601018a1c8c0c84275810603cc07a86e303e509560f9877b05761e0c14186b305821e6c382424b82ca19e2106c32d0d5e1ab41c8869c83e7094c10682550e1e14e429e816702fa07cc1af420d84aa092c02b820d01c614f4137c1670e61015e3bd805684ab145438b8616849709ac06d421d8ef6044a106c6530e2e14ea0f9c6f301e106de17581670d1104b6057879682331b2c1c540f3894603cc08c812d0be205d42e587770aa605243628592827f09ac06080da825b17b42e58253025a0644104874b07220e6c35786cb06c204fc28482e50af2172c1d885530292164c0ac81558e3e17ba09fc5cb0bda02b40b48274825b04b40668508825b094c0b4806102f904661f181190e7a17c208cc119019e142208cc5ed04a603540c8820904e60e3c1b986fd0bca05b40ca8115828a03e414440fd8ece1d2a079c2c3010617c407e81150a120f8c066819101e605ec08981190bdd03ce10281f501e6175208cc7b1022f0e44365871e82271ac41778112822b03f40bd83e304a602b422d81690bde0f0c170811385561ac416d81b7057e0a64086815a81fb172c07ac16d02820b4400582de81e706542f240f184da09cc29181f3032a14d2075c2a504fd02861eb86b280af0a0c35881b7055609a410e80a100ae073a073c3910f65034e3cb8243053d020e078860901d614ac2ee80e70c72059c069863505d6130c3df80af087a03340c887970b0203cc2d68159010503ce078860901d614ac06986350986039c31c85dd0f7e02bc1758167087a02ec04980a9019a06440a4812d0ac2052c01983510de6187a078c0f1019e14aa078c0d30c6a039c31c85dd0e2e130a073c0f10a56039c30483ed0e7903c60bb872a81a7034c06c860881d7130c069863501ce18e438b85dc81cf039c371863681cf1774069863501c7059414a4083810618da069c5dd01c6059406940e382fa0d5c1ac86cb09860e2c31b86e30c721da4069c0d10a55020e2ee816701061cc431a408381a2118c295401d803a0d0c09f401d803a03ca031c67d01fa197a02ec255038d01062c7859103261632005c77302ae0554078800a807b19d4137867080171dcc005815702aa03d42b9849101b2033c06a859509da10ac12980ad009202f4357839105b200fc2c9400b82ae038c005803d015e039c0ab81550aee153406784ff01b203542e0843304a6012405e83330d5e0ca41c886690b56010403185b10cc207fc07e875a8083010404181f5041216d410685c2808301b40ca85b4801719f407a815702aa002c1b884890aea1c5c06784e480170c0c00581210d9d002e0aa815706020c1407a817f0d06045c0b58137000a002c020811900ba0454075811280830104048405d8cc60174069808909b203f432d41178122010434281150cfd03ae06a805c807b039c180830502aa12640ab848f02fe04bc188848701e203ac01e80410cde0c1c048c091049500f60aa80e70932055c247817f060a0c04181812f0622121c07580f107a21ac433b866f0cf60c1c08b813700ca198406a80050f5e00f2106c2ab058a0832097c1390d9d03d60ab80e381c604e433980e3025e03d433e410b8216046a333c009033110be011875a83a70abc13481d2863b09443ba81fd0e690b96129879702fa10bc055831c851b0b9414682fa863b019c18e436f810a05f4033836e822719ec34081130ccd1cc60be835706be1b4c3798398839b097c100804b053a07343aa47058dde050a1c6c25f07191c0e04c8397044f1a9c113445d84d207520e6c241048611740e64693815e0da2348c0af04be1c141c54451865a08c4228466d84721df2335c005006919a612986e4890709441d7c6cb05f10b2e16583af05f511ae23580d1090518861a683568543058c36d4019841606d400c87268503059c36d40078502001c150408b8116046a30fc03f0dca187a0e4c205041218820e3c2370e05071605683a08387070c334868f038e1a420e1c1c30d26071433641c383860724335406182d20182352c1ff0d490ade12f82f4832709540c9406f856e01ba37ec1f70df905c60b8872b81ca0c4a13ac6e902fa08c413a42958162094433c41198232044c3404091826a024409b406580ca) (ReplayFast.packedGroup 6 0xd4c2de80ad0e520cea035c167062d015637885fa809f059418b404780aa003413f806b074a034416d804704b201f404c80ab02c605f41ab83590da61abc3548707009e08a2055c14501f20694144407d83ce1de40be835706b20d6c18a86af06ce02ac05683a10dd21da405e807d033e1e942c640ab89da13d4057820b0eaa13ca023c2590156026406582df0302058c0a280f9008d032e28880bf046e14a414383b2815713fc2cd80ad02ca0a543ca804b0b6a082c2d8406b80aa003413f806b036a041403d817b01b6096407e816702c600fc1c886af02f61dec1d881450d8203ec0cd8099072e052438380ab0482032c0ee80790aa1066e12c80fd02ce058c01f839b06560d841c886af041207141ca805f0176010c2c780930335071605582410486032c0ee80790b2106d6082807b02f6036c0b98141076204840d38595029215520d3c0af05d6059c10e410580f609640bd810501fa058c09f814501f20ecc0d386c0820b05ec08280da834f00fc1cd832b06c20e44357820904b203f40b180e50762051402380fb015e1d24378839700be010c04985b1033702a42128269055e008c20c81d706dd04162e08149076215c203fc77b00d10156006827f005e035c06882db00aa02bc03a82eb02ce01fc05f839701bf08bc1dd832c80ff059c230840e80eb10cc210816505bd01562158445082205a416f402f84fe05ec035802f007e015406d83910d5e0ec40b98075015e06dc1cb843280eb10ac0a4842280ab09fc0178223019a006c01f839b06c209fc02a819b06ca0eca02ac27f008e015426d814909d9011e2ad81490b3500be017843f086211940578397065a1da420d81490762109a017c223019a00bc00d804702ce118427c814909bd00be0bd85950bee142c04c835308bd006e01780f90ec6006c054407381321bc2035c2db001901a60b98141028a048c02dc0fb00e9015611a825902d20c5a029c0af02ce0bac0b981410efe05f2023c5c1029215c200cc1a709e50036006801904fe08642fc865902ce05f41ab876901a21512014c1210ec50066006827f043201cc12c80190502006423383f507ee02bc12c80d10a8e05940e287b5052a05f4035806d00d2028c025804706ae0d6414b876f0d960a3418f40198bf603441af400d801a0864039827f04b200a402980af003202bc12c822301a215240b287130f2a0e84021804b0c9201f403f863f041606d432e826303560742029c27f00e60864006802904b217f4068850f0192179c0b480ad02fa0e84374871306ae019c119804b0da60c342f0402988d2110c0b380d108c2107a00cc16705d613ac389817d03e60acc15a804b008a0d5c1a6835506360532006c219003200a402986bd01a2015400684ec80ab014c35e831102c605240a280f909b500361a380530d7a1dec068850505c6096402a80930152008c006816302fa0bcc1ae82b1056a0b2c19485070e1a0212006c17b001a057a02ac3470d7a1dec068850504c60b8c1b8800d02c605f41798359056a1abc3658507016e0adc0da820b020900361318145028203ec07c812505520a2410a800c80a70964140400d83aa016c006402980320864039802902ce0ea2014c0d10d7a104200cc3b9043209fc068801900aa014c01483b280a702bc12c829f02ca0a5404b809502fa07143ca804506ae0d6403586cb01bd00a61b886930ef609642998263051e024c05482890052085401682a1001b050409281230552003402981d480ab034400c855b0a2201540e680990b35073606880190a2202b41b485e304c61dec12c8289032a08542f4879503be058c05e83710282010c09282a903a90156056825901760cc40ef83670bd206542ed8237040e1c6200cc2230ef61d8c07c8121028a058c0be835706b20d34357838d067207341b8859b0a22178c02a8125015a1e5401985e9055200620eac3bd03a90ee6039827f088a086412c80d10556108200cc26300310ece27f814909c50e3604c838c843301cc0bd82230432036a039c0d700e50d7e35e850c80e70d7c1d980cd00e6059c1dc82eb02ce1e840c0812101261d8c018828887730964112c541046a0c5a039c0cd04b2088c2fc85f50a1e08d401f86d107220ac415a86a90bce01cc0ca878504490ece1af80cd06d6059c1d986bd0d8e14fa1d9c36b02ce01ec1d4c259001d0dae35e850b022f045c01f435f84fe0d7c2fe8657007e03341cd854906c20d960b2817c86bf09fc1af80cd06ca1edc32a436580f609fc12c82ab04b20d8e35b854286bf17dc01f8391019a1abc288872101260d46018872f05110d0e0b981b68623096435f83b285f31e6c0a041df865a0cdc1dc806d03ee077c17c421d843a05f2079c25901e50c1e03386ad0ea1017e0ff804b0729000e008800300bd08ae12c87ab0456026427c42e58ef61aca170c1a50ddd0b7e056839708a20db2163c179058b05ec0ae429381320a3a0bbc177028204943bd8292858313e42ca8181815a096405d83a90d71037e146834d015a0964173878b0ede037c0c0800085570594007c2e7015e05f41ab8359069a1abc365814d0f3a003a152c09906d50706173874d015e07041b2429f82ca02b43d1427f82ea1caa087c0ad021e05f41d082b106b2019c35781e504fd0a5605681650e2509fe3aa808284eb06ec14c426d83fa))) (q (q (ReplayFast.packedGroup 6 0x17bc38b86528033006422d85f1009a1a8431682390f65006628480190a79014e29b864d0bd60fcc359864f009f1da43dc40118002001c124805304a601640278011049617ba008c057002217b202bc05904a6083439286a1012609cc018826c802301641298010809f013c29d40538002001c03d85370c9a17ac325825f0555013e29c831d0a11001e06880068083084c03c874507450086130827704261c040cc4007819a0004003804105b20082023c77b009d008602382530322016402581ff03c60e441cd86af065615f404981730041011e16c8046809f05cc02d814480830004066800700820644023805903c616141c880af0d960552023c0530bd500be01680a8800f0334000802f05b206440bc80070c9e17c40578584808b078c2c2839104860eba017c02f008305ec16e815c805f03340008191005e001c32786530be2012c0ff87150f6100be0bb82c6804308fc040401982ce1a841cc8119077d00460fe827307221b2c077400d867a09ea003c0590c9d0006006801100020114003801902d20b7c00c86d7058a1c741d282130082060404980210151006606b86d704b2006404c804f0e3a0e94109802f015e0bac0b386f1017e0cb4117823706e61b4c1aa851f082a14843c481db061d00be2088505008e140a00cc0d70dae088c20784f30096013c38e83a509e200640f38213046e072c27a4007808a0004008800d04b200bc056816900be001c39f86d1007e0f0c1c7839105d21ab431386a90e760294051874707be0f74141858d0f56071c0c48183030e163c03786990b21001e017816905be00bc02f80ad044605ec2ca82eb050616a416080930152036c0118057000e16ba02fc25900be116c39f87470b31017e0b482df0d7a16fa017c22302f600bc141805f007e1b0c1c880990d5208ac06d80570031017e142805f00d500be01782a5007e0e4400b84fc805f13e4285802f0a8101ae12c84df09b6136405782eb02ce0264224405f829213e2022c0010022003402286d701ae0a0c16d804f050a1af402f806b0302024c05482d70ef605ec16d876502be1bb41678213004101ae22185d90dee178202fc259085215642b1855f0096071c3538748809f1b5c14180d7050a013c2708531083e1bdc293404f84b21c7c1db83830502140c0e38504808b000416d804502d2013c11a8070809f1af416d84630be901160088001008a096411280450e62096436d850a809b0cf4018404582ce0dac28740018022003413f8001008a1b5c06b8283050a01ac0578075009a059416f85ab0a9a1bdc2d8404d89fe14cc3818528808b1dec111817b008a02b4026828305a6017c11a836d0d7216ac04986b1054602a406d808d00ae0b3c2d882bd032616d2026c04d009e08d40b2807184b20c5a027c657074e1702026c5f7054a166a022c51109fe150c01bc0af013208d435c400185b609fc0068011006e1b5c06b8283009e0a140358181012602a401180010c6618fc1e4846880031b5c14180d7009e0a140358181012602a40118095012e1dec37080ad059209641738001000e11543c6875506960cb410981bb060e0e8a003c259030a071c1d5837b070a0d5419b81bf017900061738165051602b41f883ef08b21594003874d065a0d341aa800100760532003c45907de0fc4173828b015a04a4164804d008a00041a283ad05fa001c07f80f70df1000635683550d921d44052806d000101ae2ad85db0bc61bdc222404f8dae0a0c06b85110a66108429480af0eaa0a1419984e30652015201bc27f001a01ac039823504b200dc02785fc806f088c01f83910d5e1c84049817b027e00c405481ab011a008c03d80ad04b202f40218095012e0e4c1b386cb071e1ab411a807d00fe1cec06380a5006e03cc1f383e50bb6178c18c8185033a0c8c038407f82ca1ea42f181f9080901f617b879e80e7195c2fb82590e6d01ae13f801104b214441b1854880bf1704399862e8023003402f8010808f012c023405f85b605cc1418141028a04dc377807901650046068817b0022057200bc2e30905004602f800d04b2004411a801700fa01ac01f839b0656003403f8073013a178405bc0a903fe10ba03ec1170021005e008803f022e0d0c0668442802301fc0b98073013a05040548121002200b400b807d034e177c2eb804b030a199203ec1a7019a10fa02fc00d04fe033403e86570bfa11a4057805f0c7e01ce03f8173013a0514054802d00e501f6006827f019a096403f8173076202740a0814501520044016807300fa08d43c9838f07220e6c1a686af0d960cac05b80cb015e0b9c352812d05f60a6c2c140cb8bb6156c02a85e2816f1b2c3578259088a070422c407d8bee11942b8862f0c7601f4384805480fb02bc3aa863b00e71bac377405583f600943ad4047844e02da017c16706210036006802f074a011c13f80d101ae0b6c02a80ab02c601f416f850d00e60bac06f80be80fb13ec230859680ab151c2e180ad072e0cb4356836d046208dc06186310422191a017c047001a09fc017807b05b60154065817b00fa00fc1c886af027e01ca065c6550a8e1d1c2e1405585b60154065803f02e60ec40db85570292165a065c5f30b7a02bc1758167072e1bd4196405584b219542e1803f01320e44357805480e70964286807309f501f60bd853f0be6) (ReplayFast.packedGroup 6 0x35c03a83ff096200a425d804f03c20de41a0870b093501d63ac86d701b2035c03a806b080610340ec83fc80eb1d64047804b0d36036413186d70eb209dc0f3808f012a00d403a4095806a135425f84c9094e01b415c80b105d609e4192834f0e8602540a5407580ea1b9a047c7590dae034406c8471079a023c17680d101b21b5c3ac8471011e11bc1e6847f02ba0b74044831304ae0a82047c08f08f90286058849a813f146c000847e813709ac002404f809e12da04bc001094e11f423184d4812b04843b18484811f0344047404b8002012c250408f8002120423781d908ed023623f84630951022628a800108f1020e21a800107f90206209800107f101fe289800108e501f62238001080101e609a86cc80430a74010407583ee0ae2039c3cf00020faa035c4090002112a032c1a9041d017e02f81ff0391017e02f81fd08a5017e22b8203089d0166354805c809f023c25d404b88c6132a01dc47508e6061423c4039898e06142604035828e126c0b584ba80530ffc03684b08043096c17a401b86420dd41c0401384be0e7a002c01300160014088815a802700140888160800b004c00d8021000a161c2bd816b00be002c1ed40058042006c009803902da0504090833f02da051407d80f9001602b42fa814101aa10fc17c8139026e1c7c0548005076e00d419a827b005100e60ab816d028a03e407d81410cae17dc06a828f08ca0be4049813701521a44002804b006a003431d40298eaa177a010c01b002600042d1861b004218442e680ad00c9008616c80010c32186c02785cc8037004c010800b015a000401d83a501ae0b6400d858b085a05ac3b486a3065a04843aa87630b3e00a410a8288803702b4000801b086a01940c8401b84ca000402c803900e6006c196833106e61da41bf86fd0b96171c02e806b0f1e01d201cc0ad00020854105807900720e5c399832d0ed2171201cc5cb0072183203cc0010b9e184c2c4860280b3000436b8059003601ac196832f0ed2171a03ac0ad000217fc12a85c480e702b400085cf04aa182a035c0ad0002172412a860680cb1da4116403b815a00042d383a501ae0b640f3844d0c2e0e5c1b6832d046208dc35683730d3e1814108860e804303640ae401b815a1d541cb80828027004c00d802102ae033c27440218026006c00085a30a2e186c16c861104b202642e680af05d605cc0a086f1065a04842e683eb069a0d540a781af020e1ac41818301060a019414c401b80020e9406c80d109de147416c851504b2026428082eb0de20cb436980bf045e08dc184851302c61c7405540138036057406784f90a82142c0b6814501f203ec00982930a6d004e285801304ce14b406a841b00961a42009c50b01aa106c14786910126012c054852d002609ec01a401b81b20004068850109de146c00d82930a29006e000851d0002140406b802102c605140a080f901f604e400d40218f721b4c1a6800101ae104c12f82e7015e1a54185814d02420a440a1835501f600ec01080ed0a320d2434986ab0365017e0bf815080b3084c1d2402984360e92008c0eb039d003e07a84b2800f06e413d809b032d000600080070022003c0148261070e0b74380821300ab0b840a18667026d00a606b8191050a0a0c01480590d7a02b436b80830eaa0cbc199832900be0e94109856700aa189202fc56d00aa18aa02cc6d705060a1404180d70322012c12e84dd0a46015419386af0e921422014c6d705060a1406b8191010600a4056875506660ca4161856f00aa18b2014c77b02f614f402f82bb02b9006e13082ff005202a2007c01b001d00a600981a30069006e16e82d90589003e00880070002003c1d281e705b6035c0c8801b015a01642dc86e30ca201ac2f682eb00e619043ac80830eaa0cb40a4834d005101ce32885ed05d601b413c834f029200a60a580290ad501661d282db0036035c0c886e300d6079c02c80730192043c23185e480e702b403986450eb2020c3aa833302920ca42b7875b0ec6008c09c80a880e70ae40368325010a0524011856f00e302a4037c1390ec501ae0b281690be101662dd81690192043c2d9401b81ae064429c86e30a7a006c0be835706b20c5435785350eb2020c1248754801f00040038011001e016413f85ef08c6194a02cc0010022001c007805904fe000435e817d0be204641ac40598ef6058c0b28169062617c2007c5390a7609fc29e80590a120b8c12f82f3034e003c15882b502420d1c29a81410286020c08f81e480b309fc29e801b82ce1422008c01105b2004400d8007000201ac02c81bd00de02b43bd828305a6063c038807302d2016c00c80930152023404482a3038501ce36f8285029215ba038c0110036000400386df00de01ac12982db0b761cfc2c9406f85b613dc142814909b901ae16d85b7050a05242b4401b8022001c00082d9003601bc12986e300d6194439f85ec80d701bc00d86e300b2094c0fe827307360d843888070803701bc16d84f70292137400d806a80e30164129865103fa09cc1cd836106ca17c2037c6e30a6e193c23185ea8023001c0bd801101b501ae124805b80b6064202fc0a10a79016e2c2805880af1e043b14053813e0632026c76302721cba008c2c505ba004416240198e420314357823101cd004600380010022014c17280190a76)) (q (ReplayFast.packedGroup 6 0x107c1e28007005500c611c8034805300a4020802900620354234403181ea003406a802f8cda1152014c0290e2e00bc06a8442805f03d4056825305c60f0c0b18141028a03e41c482888053004400d80110052035420f402981ea0044014802d81aa00ae3368414805304bc13d4009801219aa013c1710a21006e06a84108023006c0678001005200440164025804a0682008c02b032a004401f839b065600ac00d80cf000200a413585c5040a0b6c2c58099073a01dc0c185c70d32009c03d80250d82021c02181d28057006c0678001005200ac016c2d90b9500ae12980110036033c00085c903ea09cc1c886a9001e162c04c874e8047094c02240118002033c00d80cd0869001e10b82670316001c16a80108037006c14180cf00460b6400e4023819a02bc02d80230002033c00780af006e00ac2c2859e8057033c0078001006e1674102803904a609c41c98367003600a4142854b004a07c41d586fb0b41008e0678001001e033421680370321006e066801b005202bc011809305b200ba011c02b015200b4011802905b202bc0678001005e016c04c803f085a16941cd82090656021403381730166011a015c0af019e094c000822104e60e44357802b019e00a416c80a90356094c000822104e60e4435780af04d600bc05e805b0086026421685850d82074c2cf4029819e007200dc0290ef6006c034402f84a602ec1be805a80530ec414440278762153a00ec00f02b9001e0298006801f0b6c001800f0052003c017801d00ca00bc00e800f00ae187200ec01d000205ec00784a900f2027c39f824d05ba133200ec00f00ae12e403c85d10e2e146a007c05702be000c007807300f2007406d86e1027a04ec153810d057e013c054400f805e003c013803b005e003c013805d0ba600bc00780270afe00bc0078079004e144425580ad003a0b742f880d5088a01241ca82050506176a013c079001e009c000846f02d21cc2013c2e300f2003c128801d0062016402580ad0786058c02b83e102be000c0a081450266048c098812501b603ec05486ed004e0144085405989ce054c280404b8936054c245403b800212aa007c00f005e00ec025800101c61202025c2dd001e012a027c08b059d00ee007802f00c600bc02b800f003a0334226825105ba185c11a82850506157430286e5040a03c2007c26f00760b7402c800e807700ec1e0805705ba0164044403b815e033416e805900b500c6088805702bd0076001801d006200a602b8028806300bc001801d0062015c30d800109a500c600e80570076007402b8031009e01e42318060809f000c25a4031803a01e402b800300c2036c13e80930062013a030c0030a2e000423d403b800600ec00085cc803b00bc00e805700d601e402b801d013e01b40b4817d06ae018435686d3047a08ec35d406d89721c5c2e8406b8c3a019600084d6803b007409a86d90d8d0076017801d000212ac031c00105ba133c02cc2350ef90076017805900ba00742e9405d82a6174a02cc2dd009703d4025405785ba03d2025c02f09761edc30b401d895617ec2bf801d00830354222403b8006129201cc2350ebd00d612886b4805f05d407282f08053186400084d0803b097c07483910d5e1b2c069400384fe000a00dc09d005d000e06c801b00060b6c04d4003803609ac002802905ae04d409d813d01ae1dec05481410286040408e815f0006013c016806480070a0c37680030235006e06b801d00360b64267840d074a028c16d82d3034a13041e48023004a02a402b8486803b007400d80a305b20424007849b0ed200d41bd808e803b007400d80a301a20e9401a82d9007200ec231817d00fe022402c835880771274251805d0f2205f201cc163015500d60d283a4803b006c1d280a304260074063840c803b006c1d282130e3a028c00e807d08060b640c98190803b006c1d282130e3a028c00e84ad09620b640c9800e803b006c05182d901a200741d28213006a012c23b4035832611e4251816900da044c34b401d874a084c38e81e7097a034405884728037028c00d801d0816103403581ed0806065403a401d8036028c00e84d709aa034424084bb095600d43a9401d8036028c00e80d1007600e425b403b812e00e61008021053a0b341da401d89720344046401b8146006c206801d0806084c14180d1070e01f4040819101061da41bd805c803b00a401c821f00fa064c0c88261012a0a141fd801d00c500e61c38283032201f40f4803a8037028c01480390976006c1098283070e12b400781fb0077061405f401b8972096c25881ef036212c425c82e30212028400d4039814600a40528213070e00ec2678283098200e4062403b814a028c020815d042609dc1238283007605a406481fb0d1a0e8c08f86f88193118c24e403b870e00a401d40a581460294063c4cb03de0344240806d0d16087c260878706f20cac3a18285090d029605180c70506057406482dd019605a4052804a819711cc044826b050a0f24012846a819307ec0f784bc807711cc01d80c4818f01e40ae40c583f602fe0c7868e816305a4052c2b90dcd028e01484af098e127c23180d108e9025605380dc811f0174256402984fe1a6c06c86d7005209ac360807502b2001203ac15d009f04d43b18288805309fc047826304ee079c3ac86d701b2) (q (ReplayFast.packedGroup 5 0x2a2008c0050006013406d400d807a0002005c0170001001e009877b05061ac4177800b057e09d402a82ce80030004001800f000a0032000c001000a003c008800704fe169c38b84928023006c0028001001e00442494007801e0004002858a800305ec00e800101820b640034001801e00040bd801b0922007400f86e30931007e000873f049a0b6424a40078036004400780030922125411a824d000a00742498179000e059c0078011062e124a00dc00f000a13bc000846c801704340054019800a007200bc67d02561a0a009c2ad001500362d18001092d002e360800581aa002c0024007893200442e040058ee605fc00780030e560014003800d019e11ec009847d041202ac345400d800605fc007872b000a001c006801382820a0c004400d8e56003426984a502d61a1a006c14105f20b443c08009015209ec0d6800d0d15001e06783fd07f2102c2038741081900160038004801b07fc10484c4800f05c402b80170022004c006850f015a001c2f082530bf207f4139839107361abc19580d5088602e404980b6801b015c006801785060a1406a86cf001304e409b8009015100360038013002e00342f1802300810036003800d0032035402f87b107221b2c01080230881006606a8195003207ac12781b10f62110437f838e8033008c21d400d81aa003421c401780221414011801a8027001c00980170e2e18fc05780d50b0a11a200bc013015e001c008853101aa161420f4013800e004c00b80af0b0a1c5c00c82830cda188a00cc0af0b0a1c5c05a863c802f004c003871705ce02bc129801705060e2c348877d076e08e437982450c4606fc13940178e2e005c18e80d508cd005e06a8458802702bc00380110026161400b82830cda147a00bc0af0b0a004405a852e8027001c0098011050600b2009c0110026035420e40138022035418e8416800f001c07a802900f60a0c029801e801b02b412982e30f5a004c01a83ad076e08c435686f30daa030a003c00701ea003413d809302721b6400c400d82da0452003c0f50022003428783d3002e05bc28882e3000e00c428140178022003428780290a1a009c07480170721003607a800d00220f640148253004a151400382850a4e138424686e4804b0044006802901ea094c10480e907220e4c35783670de2024c1bb827b0306149c11c80250ee61382006c02901ea099c0088253001a1df411c83d502320e4407482730a4a079c0fa852105aa03ac3cc8726803f0a140bf8141028a04e400f80a8805305c401480f50056035422284690796001c017402b81ea03540158443078e0b8c0038031086d00ae07a80110e2e) (ReplayFast.packedGroup 2 0xc066800f000e00041688781000a0022000c007000202a4070800a8003001c000800f002a029c01e4007803201bc0388033001e1dec18286b106020b4c00381030019001e0078127012206ec3334005835202a2001c005000600440078013003a036c003800b02720d42009c0e1002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13076 : (runProg 5 (evenMask 217) (s13076,get4 s13076 0) p13076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h24 h30 h64 h76 h78 h87 h88 h91 h92 h93 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u122 := (R (R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124) u128 128)
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have u28 := (R (R (R (R (R Z7651 u24 24) u64 64) u88 88) u92 92) u128 128)
  have u94 := (R (R (R (R (R Z7659 u24 24) u30 30) u64 64) u88 88) u128 128)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have u99 := (R (R (R (R u107 (R (R Z2241 u75 75) u105 105) 107) u108 108) u111 111) u123 123)
  have u114 := (R u122 (R u116 (R u113 Z2550 113) 116) 122)
  have u115 := (R u116 (R u113 (R u99 Z2604 99) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u99 (R u65 Z1720 65) 99) 113)
  have u35 := (R u99 Z1784 99)
  have good : Claims4 f s13076 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2065,(R Z4759 u78 78),Z5755⟩,⟨(R Z375 u16 16),(R u49 Z2529 49),(R Z5072 u78 78),(R (R Z7574 u24 24) u88 88)⟩,⟨(R u116 Z1025 116),(R u122 (R u94 Z3191 94) 122),(R Z5258 u93 93),(R u116 Z1025 116)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z3712,Z5482,(R u49 (R u1 Z1697 1) 49)⟩⟩,⟨⟨(R u99 (R u65 Z118 65) 99),Z2100,Z4783,Z5792⟩,⟨(R Z510 u78 78),Z2757,(R (R Z5141 u78 78) u93 93),(R Z510 u78 78)⟩,⟨Z1254,Z3372,Z5278,Z1254⟩,⟨(R Z1863 u52 52),Z3829,Z5610,(R Z1863 u52 52)⟩⟩,⟨⟨(R u65 Z239 65),(R u45 Z2310 45),(R Z4855 u93 93),Z5839⟩,⟨Z724,Z2821,(R Z5164 u78 78),Z724⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),Z3467,Z5305,(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,⟨Z1953,Z3884,Z5646,Z1953⟩⟩,⟨⟨Z296,(R u109 Z2356 109),Z4892,(R (R Z6934 u24 24) u88 88)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3105,Z5206,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u94 (R (R Z1570 u78 78) u93 93) 94),Z3619,Z5391,(R u94 (R (R Z1570 u78 78) u93 93) 94)⟩,⟨(R (R Z2021 u35 35) u47 47),(R Z4514 u93 93),(R Z5730 u93 93),(R (R Z2021 u35 35) u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2069,(R Z4764 u78 78),Z5762⟩,⟨(R u80 Z390 80),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z5089 u78 78),(R (R Z7667 u24 24) u88 88)⟩,⟨(R Z1065 u23 23),(R (R Z3234 u47 47) u64 64),(R Z5262 u93 93),(R Z1065 u23 23)⟩,⟨Z1746,Z3735,Z5508,Z1746⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z2178 u41 41) u58 58),Z4797,Z5803⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z2770,(R (R Z5146 u78 78) u93 93),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨Z1307,Z3395,Z5284,Z1307⟩,⟨(R u116 (R u99 Z1873 99) 116),Z3866,Z5620,(R u116 (R u99 Z1873 99) 116)⟩⟩,⟨⟨Z261,(R u109 Z2326 109),Z4862,Z5852⟩,⟨(R (R Z749 u16 16) u47 47),Z2840,(R Z5174 u78 78),(R (R Z749 u16 16) u47 47)⟩,⟨(R u28 Z1424 28),Z3524,Z5312,(R u28 Z1424 28)⟩,⟨Z1962,Z4026,(R Z5710 u93 93),Z1962⟩⟩,⟨⟨Z302,(R u109 Z2363 109),Z4903,(R (R Z7021 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z3117 45),Z5217,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,Z3665,Z5403,Z1582⟩,⟨Z2050,Z4566,(R Z5737 u93 93),Z2050⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2080,(R Z4773 u93 93),Z5774⟩,⟨(R u65 Z449 65),(R u49 Z2694 49),(R (R Z5116 u78 78) u93 93),(R (R Z7829 u64 64) u128 128)⟩,⟨Z1095,(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z5267 u93 93),Z1095⟩,⟨(R (R Z1780 u97 97) u114 114),Z3759,(R Z5601 u93 93),(R (R Z1780 u97 97) u114 114)⟩⟩,⟨⟨(R u76 Z185 76),(R u43 Z2214 43),Z4833,Z5813⟩,⟨(R u45 Z634 45),Z2787,(R Z5150 u78 78),(R u45 Z634 45)⟩,⟨(R u94 Z1338 94),Z3454,Z5290,(R u94 Z1338 94)⟩,⟨(R u45 Z1892 45),Z3875,Z5631,(R u45 Z1892 45)⟩⟩,⟨⟨Z276,(R u45 Z2332 45),Z4870,Z5859⟩,⟨(R u80 (R u76 Z810 76) 80),(R u122 (R u113 Z2928 113) 122),(R Z5185 u78 78),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1492,Z3595,(R Z5366 u93 93),Z1492⟩,⟨Z1991,(R Z4186 u78 78),(R Z5715 u93 93),Z1991⟩⟩,⟨⟨(R Z323 u23 23),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5063 u78 78),(R (R Z7201 u64 64) u128 128)⟩,⟨(R Z931 u114 114),(R u109 Z3143 109),Z5238,(R Z931 u114 114)⟩,⟨(R u87 Z1607 87),Z3677,Z5411,(R u87 Z1607 87)⟩,⟨Z2054,Z4647,(R Z5742 u93 93),Z2054⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2088,Z4778,Z5781⟩,⟨Z478,Z2731,(R Z5126 u78 78),Z478⟩,⟨Z1114,Z3319,Z5273,Z1114⟩,⟨(R (R u99 (R Z1833 u97 97) 99) u115 115),Z3763,(R Z5606 u93 93),(R (R u99 (R Z1833 u97 97) 99) u115 115)⟩⟩,⟨⟨(R u1 Z200 1),(R u43 Z2247 43),(R Z4851 u93 93),Z5827⟩,⟨(R Z693 u16 16),Z2804,(R Z5155 u78 78),(R Z693 u16 16)⟩,⟨(R u122 Z1343 122),Z3460,Z5299,(R u122 Z1343 122)⟩,⟨(R u109 Z1925 109),Z3879,Z5639,(R u109 Z1925 109)⟩⟩,⟨⟨Z289,(R u45 Z2336 45),Z4882,Z5871⟩,⟨(R u80 (R u76 Z822 76) 80),(R u124 (R u122 Z2984 122) 124),Z5195,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u94 Z1563 94),Z3615,(R Z5371 u93 93),(R u94 Z1563 94)⟩,⟨Z1995,Z4246,(R Z5723 u93 93),Z1995⟩⟩,⟨⟨(R u87 Z346 87),(R u49 Z2505 49),(R Z5067 u78 78),(R (R Z7423 u24 24) u88 88)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R (R Z3181 u30 30) u58 58) u64 64),Z5242,(R u91 (R u87 Z967 87) 91)⟩,⟨(R u87 Z1618 87),Z3688,(R Z5458 u93 93),(R u87 Z1618 87)⟩,⟨Z2060,(R Z4751 u78 78),(R Z5748 u93 93),Z2060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2066,(R Z4761 u78 78),Z5757⟩,⟨(R (R Z377 u16 16) u24 24),(R u124 (R u116 Z2671 116) 124),(R Z5083 u78 78),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u116 Z1031 116),(R u122 (R u94 Z3202 94) 122),(R Z5259 u93 93),(R u116 Z1031 116)⟩,⟨Z1731,Z3713,Z5487,Z1731⟩⟩,⟨⟨Z141,Z2155,(R Z4788 u93 93),Z5795⟩,⟨(R u43 Z525 43),Z2762,(R (R Z5142 u78 78) u93 93),(R u43 Z525 43)⟩,⟨(R u91 Z1283 91),Z3384,Z5279,(R u91 Z1283 91)⟩,⟨(R u99 Z1867 99),Z3830,Z5612,(R u99 Z1867 99)⟩⟩,⟨⟨Z247,(R u45 Z2311 45),(R Z4857 u93 93),Z5841⟩,⟨(R (R Z746 u16 16) u47 47),(R u87 Z2822 87),(R Z5166 u78 78),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),Z3491,Z5306,(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,⟨Z1955,Z3885,Z5649,Z1955⟩⟩,⟨⟨(R Z297 u78 78),(R u109 Z2357 109),Z4893,(R (R Z6959 u24 24) u88 88)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z3108 45),Z5207,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1572,Z3620,Z5395,Z1572⟩,⟨(R (R Z2022 u35 35) u47 47),(R Z4530 u93 93),(R Z5731 u93 93),(R (R Z2022 u35 35) u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2077,(R Z4766 u78 78),Z5764⟩,⟨Z392,Z2681,(R (R Z5091 u78 78) u93 93),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u87 Z1071 87),(R (R Z3235 u47 47) u64 64),(R Z5263 u93 93),(R u87 Z1071 87)⟩,⟨Z1768,Z3739,(R Z5598 u93 93),Z1768⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z2180 u41 41) u58 58),(R Z4827 u93 93),Z5805⟩,⟨Z618,Z2774,(R (R Z5147 u78 78) u93 93),Z618⟩,⟨(R u28 Z1309 28),Z3399,Z5286,(R u28 Z1309 28)⟩,⟨(R u116 Z1879 116),Z3868,Z5624,(R u116 Z1879 116)⟩⟩,⟨⟨Z262,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z4864,Z5853⟩,⟨(R (R Z776 u75 75) u111 111),Z2843,(R Z5177 u78 78),(R (R Z776 u75 75) u111 111)⟩,⟨(R Z1489 u30 30),Z3525,Z5342,(R Z1489 u30 30)⟩,⟨Z1965,Z4046,(R Z5711 u93 93),Z1965⟩⟩,⟨⟨Z305,Z2435,(R Z5057 u78 78),(R (R Z7026 u64 64) u128 128)⟩,⟨Z894,(R u45 Z3121 45),Z5220,Z894⟩,⟨Z1588,Z3668,Z5404,Z1588⟩,⟨Z2051,Z4570,(R Z5738 u93 93),Z2051⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2083,Z4774,Z5775⟩,⟨Z459,(R u113 Z2718 113),(R Z5117 u78 78),(R (R Z7839 u64 64) u128 128)⟩,⟨Z1101,(R (R (R Z3260 u111 111) u123 123) u128 128),Z5268,Z1101⟩,⟨(R (R Z1781 u97 97) u114 114),Z3760,(R Z5602 u93 93),(R (R Z1781 u97 97) u114 114)⟩⟩,⟨⟨(R u76 Z187 76),(R u43 Z2224 43),Z4837,Z5816⟩,⟨(R u109 Z657 109),Z2789,(R Z5151 u78 78),(R u109 Z657 109)⟩,⟨(R u94 Z1339 94),Z3455,Z5291,(R u94 Z1339 94)⟩,⟨Z1913,Z3876,Z5632,Z1913⟩⟩,⟨⟨Z283,(R u45 Z2333 45),Z4872,Z5862⟩,⟨(R u80 Z811 80),(R u124 (R u122 Z2973 122) 124),(R Z5186 u78 78),(R u80 Z811 80)⟩,⟨(R u94 Z1556 94),Z3596,(R Z5367 u93 93),(R u94 Z1556 94)⟩,⟨Z1992,(R Z4210 u93 93),(R Z5716 u93 93),Z1992⟩⟩,⟨⟨(R u87 Z336 87),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5064 u78 78),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R Z933 u114 114),(R u109 Z3145 109),Z5239,(R Z933 u114 114)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z3680,(R Z5432 u93 93),(R u91 (R u87 Z1615 87) 91)⟩,⟨Z2057,Z4674,(R Z5743 u93 93),Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2089,Z4779,Z5782⟩,⟨(R u76 Z489 76),Z2734,(R (R Z5138 u78 78) u93 93),(R u76 Z489 76)⟩,⟨(R Z1144 u88 88),Z3321,Z5275,(R Z1144 u88 88)⟩,⟨(R (R Z1858 u35 35) u52 52),Z3764,(R Z5607 u93 93),(R (R Z1858 u35 35) u52 52)⟩⟩,⟨⟨(R u1 Z213 1),(R u45 Z2300 45),(R Z4852 u93 93),Z5831⟩,⟨(R (R Z694 u16 16) u30 30),Z2815,(R Z5156 u78 78),(R (R Z694 u16 16) u30 30)⟩,⟨(R u122 (R u94 Z1351 94) 122),Z3462,Z5301,(R u122 (R u94 Z1351 94) 122)⟩,⟨(R u109 Z1930 109),Z3880,Z5642,(R u109 Z1930 109)⟩⟩,⟨⟨Z292,(R u45 Z2337 45),Z4883,(R (R Z6806 u24 24) u88 88)⟩,⟨(R u80 (R Z827 u78 78) 80),(R u124 (R u122 Z2985 122) 124),(R Z5197 u93 93),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u94 (R (R Z1566 u78 78) u93 93) 94),Z3616,(R Z5372 u93 93),(R u94 (R (R Z1566 u78 78) u93 93) 94)⟩,⟨Z2012,Z4362,(R Z5724 u93 93),Z2012⟩⟩,⟨⟨Z353,(R u113 Z2515 113),(R Z5068 u78 78),(R (R Z7430 u24 24) u88 88)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z3182 u30 30) u64 64),Z5243,(R u91 (R u87 Z979 87) 91)⟩,⟨Z1625,Z3707,(R Z5459 u93 93),Z1625⟩,⟨Z2062,(R Z4752 u78 78),(R Z5749 u93 93),Z2062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2067,(R Z4762 u78 78),Z5760⟩,⟨(R (R Z378 u16 16) u24 24),(R u124 (R u116 Z2672 116) 124),(R Z5084 u78 78),(R (R Z7663 u24 24) u88 88)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u122 (R u94 Z3203 94) 122),(R Z5260 u93 93),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1742,Z3715,Z5501,Z1742⟩⟩,⟨⟨Z160,(R (R Z2176 u41 41) u58 58),Z4793,Z5796⟩,⟨(R u43 Z530 43),Z2763,(R (R Z5143 u78 78) u93 93),(R u43 Z530 43)⟩,⟨(R u91 Z1284 91),Z3392,Z5281,(R u91 Z1284 91)⟩,⟨(R u116 (R u99 Z1869 99) 116),Z3854,Z5613,(R u116 (R u99 Z1869 99) 116)⟩⟩,⟨⟨Z249,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R Z4858 u93 93),Z5842⟩,⟨(R (R Z747 u16 16) u47 47),(R u87 Z2823 87),(R Z5168 u78 78),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),Z3508,Z5308,(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,⟨Z1956,Z3982,(R Z5708 u93 93),Z1956⟩⟩,⟨⟨(R Z299 u78 78),(R u109 Z2358 109),Z4897,(R (R Z6975 u24 24) u88 88)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z3113 45),Z5209,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,Z3653,Z5396,Z1575⟩,⟨(R Z2046 u111 111),(R Z4549 u93 93),(R Z5732 u93 93),(R Z2046 u111 111)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z2078,(R Z4767 u78 78),Z5768⟩,⟨(R u80 Z397 80),(R u49 Z2687 49),(R Z5100 u78 78),(R (R Z7807 u64 64) u128 128)⟩,⟨(R u87 Z1072 87),(R (R Z3236 u47 47) u64 64),(R Z5264 u93 93),(R u87 Z1072 87)⟩,⟨Z1775,Z3756,(R Z5599 u93 93),Z1775⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z2203 u105 105) u108 108),Z4828,Z5806⟩,⟨(R u45 Z622 45),Z2775,(R Z5148 u78 78),(R u45 Z622 45)⟩,⟨(R u28 Z1310 28),Z3451,Z5287,(R u28 Z1310 28)⟩,⟨(R u116 Z1882 116),Z3873,Z5626,(R u116 Z1882 116)⟩⟩,⟨⟨Z267,(R u45 Z2330 45),Z4867,Z5855⟩,⟨(R u80 (R u76 Z808 76) 80),(R (R (R Z2866 u24 24) u52 52) u64 64),(R Z5181 u78 78),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1490 u30 30),Z3589,Z5351,(R Z1490 u30 30)⟩,⟨Z1967,(R Z4122 u78 78),(R Z5712 u93 93),Z1967⟩⟩,⟨⟨Z309,(R (R Z2456 u47 47) u64 64),(R Z5060 u78 78),(R (R Z7033 u64 64) u128 128)⟩,⟨Z908,(R u109 Z3134 109),(R Z5236 u93 93),Z908⟩,⟨(R u91 (R u87 Z1603 87) 91),Z3670,Z5406,(R u91 (R u87 Z1603 87) 91)⟩,⟨Z2052,Z4626,(R Z5739 u93 93),Z2052⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2086,Z4775,Z5777⟩,⟨Z466,(R u113 Z2719 113),(R Z5121 u78 78),Z466⟩,⟨Z1102,(R (R (R Z3262 u111 111) u123 123) u128 128),Z5271,Z1102⟩,⟨(R u107 (R u99 Z1815 99) 107),Z3761,(R Z5603 u93 93),(R u107 (R u99 Z1815 99) 107)⟩⟩,⟨⟨Z190,(R u43 Z2243 43),(R Z4849 u93 93),Z5823⟩,⟨(R u109 Z659 109),Z2795,(R Z5152 u78 78),(R u109 Z659 109)⟩,⟨(R u122 (R u94 Z1340 94) 122),Z3456,Z5292,(R u122 (R u94 Z1340 94) 122)⟩,⟨(R u109 Z1918 109),Z3877,Z5637,(R u109 Z1918 109)⟩⟩,⟨⟨Z285,(R u45 Z2334 45),Z4875,Z5865⟩,⟨(R u80 (R u76 Z820 76) 80),(R u124 (R u122 Z2975 122) 124),(R Z5189 u78 78),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u94 Z1558 94),Z3613,(R Z5368 u93 93),(R u94 Z1558 94)⟩,⟨Z1993,Z4218,(R Z5719 u93 93),Z1993⟩⟩,⟨⟨(R u87 Z340 87),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z5065 u78 78),(R (R Z7247 u64 64) u128 128)⟩,⟨(R Z934 u114 114),(R (R Z3179 u58 58) u64 64),Z5240,(R Z934 u114 114)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z3682,Z5438,(R u91 (R u87 Z1616 87) 91)⟩,⟨Z2058,Z4717,(R Z5745 u93 93),Z2058⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2091,Z4780,Z5788⟩,⟨(R u76 Z499 76),Z2748,(R (R Z5139 u78 78) u93 93),(R u76 Z499 76)⟩,⟨(R u87 Z1185 87),Z3325,Z5276,(R u87 Z1185 87)⟩,⟨(R Z1859 u35 35),Z3773,Z5608,(R Z1859 u35 35)⟩⟩,⟨⟨(R u65 Z225 65),(R u45 Z2301 45),(R Z4853 u93 93),Z5834⟩,⟨(R (R Z695 u16 16) u30 30),Z2816,(R Z5158 u78 78),(R (R Z695 u16 16) u30 30)⟩,⟨(R u122 (R u94 Z1352 94) 122),Z3464,Z5302,(R u122 (R u94 Z1352 94) 122)⟩,⟨Z1943,Z3881,Z5643,Z1943⟩⟩,⟨⟨(R Z294 u78 78),(R u45 Z2338 45),Z4889,(R (R Z6823 u24 24) u88 88)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u124 (R u122 Z2988 122) 124),Z5202,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u94 (R (R Z1568 u78 78) u93 93) 94),Z3617,Z5381,(R u94 (R (R Z1568 u78 78) u93 93) 94)⟩,⟨(R (R Z2017 u35 35) u47 47),(R Z4425 u93 93),(R Z5726 u93 93),(R (R Z2017 u35 35) u47 47)⟩⟩,⟨⟨Z354,(R u113 Z2517 113),(R Z5069 u78 78),(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u28 Z1003 28),(R (R Z3183 u30 30) u58 58),Z5245,(R u28 Z1003 28)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z3708,(R Z5462 u93 93),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2063,(R (R Z4757 u78 78) u93 93),(R Z5752 u93 93),Z2063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2068,(R Z4763 u78 78),Z5761⟩,⟨(R (R Z379 u16 16) u24 24),(R u124 (R u116 Z2674 116) 124),(R Z5087 u78 78),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128)⟩,⟨Z1042,(R (R Z3232 u47 47) u64 64),(R Z5261 u93 93),Z1042⟩,⟨Z1745,Z3733,Z5502,Z1745⟩⟩,⟨⟨(R u76 Z172 76),(R Z2177 u41 41),Z4794,Z5801⟩,⟨(R u80 (R u76 Z602 76) 80),Z2764,(R (R Z5144 u78 78) u93 93),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1305 u93 93),Z3393,Z5283,(R Z1305 u93 93)⟩,⟨(R u99 Z1870 99),Z3861,Z5616,(R u99 Z1870 99)⟩⟩,⟨⟨Z258,(R u109 Z2315 109),Z4859,Z5849⟩,⟨(R (R Z748 u16 16) u47 47),(R u87 Z2828 87),(R Z5171 u78 78),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),Z3517,Z5309,(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,⟨Z1959,(R Z4006 u93 93),(R Z5709 u93 93),Z1959⟩⟩,⟨⟨Z300,(R u109 Z2360 109),Z4900,(R (R Z6978 u24 24) u88 88)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z3115 45),(R Z5211 u93 93),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1576,Z3654,Z5397,Z1576⟩,⟨Z2049,(R Z4551 u93 93),(R Z5736 u93 93),Z2049⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2079,Z4771,Z5773⟩,⟨(R u65 Z440 65),(R u49 Z2688 49),(R Z5101 u78 78),(R (R Z7822 u64 64) u128 128)⟩,⟨(R Z1093 u93 93),(R Z3237 u47 47),(R Z5266 u93 93),(R Z1093 u93 93)⟩,⟨(R (R Z1778 u97 97) u114 114),Z3758,(R Z5600 u93 93),(R (R Z1778 u97 97) u114 114)⟩⟩,⟨⟨(R u76 Z184 76),(R u43 Z2213 43),Z4832,Z5810⟩,⟨(R u45 Z628 45),Z2780,(R Z5149 u78 78),(R u45 Z628 45)⟩,⟨(R u28 Z1321 28),Z3452,Z5288,(R u28 Z1321 28)⟩,⟨Z1890,Z3874,Z5627,Z1890⟩⟩,⟨⟨Z270,(R u45 Z2331 45),Z4868,Z5856⟩,⟨(R u80 (R u76 Z809 76) 80),(R (R Z2890 u88 88) u128 128),(R Z5182 u78 78),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1491 u30 30),Z3591,(R Z5363 u93 93),(R Z1491 u30 30)⟩,⟨Z1990,(R Z4170 u78 78),(R Z5713 u93 93),Z1990⟩⟩,⟨⟨Z315,(R (R Z2457 u16 16) u47 47),(R (R Z5062 u78 78) u93 93),(R (R Z7190 u24 24) u88 88)⟩,⟨Z920,(R u109 Z3139 109),Z5237,Z920⟩,⟨(R u91 Z1605 91),Z3675,Z5407,(R u91 Z1605 91)⟩,⟨Z2053,Z4645,(R Z5741 u93 93),Z2053⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2087,Z4776,Z5778⟩,⟨Z477,(R u113 Z2726 113),(R Z5122 u78 78),Z477⟩,⟨Z1105,(R (R Z3263 u111 111) u123 123),Z5272,Z1105⟩,⟨(R u107 (R u99 Z1819 99) 107),Z3762,(R Z5604 u93 93),(R u107 (R u99 Z1819 99) 107)⟩⟩,⟨⟨(R u1 Z195 1),(R u43 Z2244 43),(R Z4850 u93 93),Z5826⟩,⟨(R (R Z692 u16 16) u30 30),Z2801,(R Z5153 u78 78),(R (R Z692 u16 16) u30 30)⟩,⟨(R u122 Z1342 122),Z3458,Z5298,(R u122 Z1342 122)⟩,⟨(R u109 Z1924 109),Z3878,Z5638,(R u109 Z1924 109)⟩⟩,⟨⟨Z286,(R u45 Z2335 45),Z4879,Z5868⟩,⟨(R u80 (R u76 Z821 76) 80),(R u124 (R u122 Z2976 122) 124),(R Z5192 u78 78),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u94 Z1560 94),Z3614,(R Z5369 u93 93),(R u94 Z1560 94)⟩,⟨Z1994,Z4230,(R Z5720 u93 93),Z1994⟩⟩,⟨⟨(R u87 Z343 87),(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z5066 u78 78),(R (R Z7411 u24 24) u88 88)⟩,⟨Z936,(R (R (R Z3180 u30 30) u58 58) u64 64),Z5241,Z936⟩,⟨(R u91 Z1617 91),Z3684,Z5442,(R u91 Z1617 91)⟩,⟨Z2059,Z4719,(R Z5746 u93 93),Z2059⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2092,Z4782,Z5790⟩,⟨(R u76 Z500 76),Z2749,(R (R Z5140 u78 78) u93 93),(R u76 Z500 76)⟩,⟨(R u87 Z1191 87),Z3327,Z5277,(R u87 Z1191 87)⟩,⟨(R (R Z1862 u35 35) u52 52),Z3813,Z5609,(R (R Z1862 u35 35) u52 52)⟩⟩,⟨⟨(R u65 Z227 65),(R u45 Z2309 45),(R Z4854 u93 93),Z5837⟩,⟨(R (R Z697 u16 16) u30 30),(R u87 Z2817 87),(R Z5161 u78 78),(R (R Z697 u16 16) u30 30)⟩,⟨(R u122 Z1353 122),Z3465,Z5303,(R u122 Z1353 122)⟩,⟨Z1947,Z3882,Z5645,Z1947⟩⟩,⟨⟨(R Z295 u78 78),(R u45 Z2339 45),Z4890,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u122 (R Z2997 u114 114) 122),Z5203,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),Z3618,Z5388,(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨(R (R Z2018 u35 35) u47 47),(R Z4427 u93 93),(R Z5727 u93 93),(R (R Z2018 u35 35) u47 47)⟩⟩,⟨⟨Z357,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R Z5071 u78 78),(R (R Z7570 u24 24) u88 88)⟩,⟨(R (R Z1012 u24 24) u52 52),(R (R (R Z3184 u30 30) u58 58) u64 64),Z5246,(R (R Z1012 u24 24) u52 52)⟩,⟨(R u94 (R u80 Z1654 80) 94),Z3710,(R Z5463 u93 93),(R u94 (R u80 Z1654 80) 94)⟩,⟨Z2064,(R Z4758 u78 78),Z5753,Z2064⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13076 ok13076)
