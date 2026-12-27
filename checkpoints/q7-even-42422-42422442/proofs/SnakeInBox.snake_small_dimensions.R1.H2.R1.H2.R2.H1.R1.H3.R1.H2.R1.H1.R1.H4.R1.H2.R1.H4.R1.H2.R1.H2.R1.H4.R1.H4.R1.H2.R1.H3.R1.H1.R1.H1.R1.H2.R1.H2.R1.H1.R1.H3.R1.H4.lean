import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s17181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552290541646) (lf 57349) (lf 57349)) (node (lf 92919873962120) (lf 801730904363253796) (lf 92919873962120) (lf 92919873962120)) (lf 6510288969) (lf 3522881)) (node (node (lf 92918464454789) (lf 14966816928) (lf 92918464454789) (lf 92918464454789)) (node (lf 1107989974220062870) (lf 1044926379994841126) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16443580645) (lf 138551552344092)) (node (node (lf 88520417976457) (lf 1062965523690389572) (lf 88520417976457) (lf 88520417976457)) (node (lf 97926681079912863791333380) (lf 1062977062656868408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449944145) (lf 837753097467166744)) (node (node (lf 8191210140627843072142) (lf 9002812825677532119052) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 114912858267791) (lf 139104664527037) (lf 864793387331960860))) (node (node (node (lf 1597587) (lf 7600959383852160712768) (lf 1597587) (lf 1597587)) (node (lf 3288637453) (lf 10737877040) (lf 3288637453) (lf 3288637453)) (lf 1728715) (lf 3514795)) (node (node (lf 13624254603) (lf 1098994318561935396) (lf 13624254603) (lf 13624254603)) (node (lf 103916399583387) (lf 1062952877561839658) (lf 103916399583387) (lf 103916399583387)) (lf 16040911047) (lf 13826023502)) (node (node (lf 83418980840614172431630340) (lf 846770197561163784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 13893165191) (lf 1071984267280367720) (lf 13893165191) (lf 13893165191)) (lf 9224480056519836713138) (lf 138548666662936)) (node (node (lf 1368227) (lf 1062937482520002574) (lf 1368227) (lf 1368227)) (lf 5436448785) (lf 2089153) (lf 954876376337989660))) (node (node (node (lf 13221601413) (lf 1062965519663857672) (lf 13221601413) (lf 13221601413)) (node (lf 102816485367955) (lf 1071964474192019524) (lf 102816485367955) (lf 102816485367955)) (lf 1827023) (lf 3359103)) (node (node (lf 112159850864778) (lf 1062965521945559082) (lf 112159850864778) (lf 112159850864778)) (node (lf 35738356244535) (lf 104466221613104) (lf 35738356244535) (lf 35738356244535)) (lf 16846266603) (lf 900827140743299136)) (node (node (lf 1253401) (lf 765688905285664780) (lf 1253401) (lf 1253401)) (lf 7969930299079227113608) (lf 9298262528114529304756) (lf 1134993975837704220)) (node (node (lf 88859811120682653817520134) (lf 765702099425329172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1008921229187940496) (lf 3293455) (lf 7084387480700872769566))) (node (node (node (lf 1122313) (lf 14966587412) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 846774597486788644) (lf 64324987297813) (lf 64324987297813)) (lf 1892547) (lf 878307490654584856)) (node (node (lf 26939175854093) (lf 14966816824) (lf 26939175854093) (lf 26939175854093)) (node (lf 1144019321196298398) (lf 1071986461069115440) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 138554371817700) (lf 810727101253779472)) (node (node (lf 12550660251) (lf 765688905688498188) (lf 12550660251) (lf 12550660251)) (lf 114912724082829) (lf 16980599027) (lf 14227767324)) (node (node (lf 57728185999399) (lf 1062947375842476052) (lf 57728185999399) (lf 57728185999399)) (lf 974871) (lf 3309861) (lf 138550679928886)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138553498501216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 765703206855852070) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 14564368585) (lf 3293509)) (node (node (lf 110512261177481) (lf 134155385176180) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737953558553) (lf 93462246850602) (lf 35737953558553) (lf 35737953558553)) (lf 15906676933) (lf 954870333990141982)) (node (node (lf 720655664502898824) (lf 720654014831771656) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 125908377247941) (lf 1044939579771912254) (lf 125908377247941) (lf 125908377247941)) (lf 7315726385) (lf 954846689523630104)) (node (node (lf 123705863954577) (lf 882808890453426188) (lf 123705863954577) (lf 123705863954577)) (lf 8191291231262545068174) (lf 210015244697662) (lf 927847081589604380))) (node (node (node (lf 2483101701) (lf 9298077853035035983936) (lf 2483101701) (lf 2483101701)) (node (lf 401449) (lf 127554087092272) (lf 401449) (lf 401449)) (lf 1663131) (lf 3342697)) (node (node (lf 11476885643) (lf 116011094556710) (lf 11476885643) (lf 11476885643)) (node (lf 102816351084699) (lf 9003074050948594499626) (lf 102816351084699) (lf 102816351084699)) (lf 1908841) (lf 17047249022)) (node (node (lf 2080579607) (lf 936823494652854280) (lf 2080579607) (lf 2080579607)) (node (lf 57729796874309) (lf 8781695128555888640080) (lf 57729796874309) (lf 57729796874309)) (lf 112434676543674628493180980) (lf 7822284261949826400280)) (node (node (lf 88255274414891845003001860) (lf 936852086116188174) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 114912858317001) (lf 139654889996480) (lf 1144030862041055260))) (node (node (node (lf 2617319431) (lf 116007872430092) (lf 2617319431) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 8560036937906308562980) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15101272225) (lf 3506559)) (node (node (lf 43432789811215) (lf 14161510448) (lf 43432789811215) (lf 43432789811215)) (node (lf 69823350956087) (lf 129754989428784) (lf 69823350956087) (lf 69823350956087)) (lf 16040943819) (lf 1135014321366990912)) (node (node (lf 10330428896601853558792) (lf 103363488415756) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8560262142083443753096) (lf 2023655) (lf 837761893560287260)) (node (node (lf 1035920284480454790) (lf 103365233393684) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1728659) (lf 3277077) (lf 100066832859176))) (node (node (node (lf 79791760533807327459983364) (lf 14160363540) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 134702859460773) (lf 1062939679261130788) (lf 134702859460773) (lf 134702859460773)) (lf 1990851) (lf 1008913529116033048)) (node (node (lf 44533509398543) (lf 134154579509304) (lf 44533509398543) (lf 44533509398543)) (node (lf 175926223028280) (lf 855787295239290930) (lf 175926223028280) (lf 175926223028280)) (lf 138554371768524) (lf 918813493921284112)) (node (node (lf 1302559) (lf 7231889365801174908940) (lf 1302559) (lf 1302559)) (lf 114912724033677) (lf 17114816747) (lf 900818886352863260)) (node (node (lf 57727649128485) (lf 107764756545556) (lf 57727649128485) (lf 57727649128485)) (lf 1777863) (lf 3309863) (lf 109964048269376)))) (node (node (node (node (lf 1335429) (lf 9371954894725486215220) (lf 1335429) (lf 1335429)) (node (lf 1053944578863022218) (lf 801734202898137130) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1843417) (lf 3359055)) (node (node (lf 7379454313395251101828) (lf 950357388916310052) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1531963) (lf 1098971775351783466) (lf 1531963) (lf 1531963)) (lf 15369543845) (lf 918841537642201128)) (node (node (lf 3422724115) (lf 103364831543304) (lf 3422724115) (lf 3422724115)) (node (lf 8412670170696942895236) (lf 936856487249707076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1657385143260282928) (lf 86871619387416)) (node (node (lf 1008911880453079192) (lf 1071960074803331084) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1712209) (lf 17114816703) (lf 927851479636181020))) (node (node (node (lf 4630618117) (lf 9372081002112122585152) (lf 4630618117) (lf 4630618117)) (node (lf 4362477609) (lf 1098976176351641650) (lf 4362477609) (lf 4362477609)) (lf 1024097) (lf 3457393)) (node (node (lf 1946296333) (lf 950357389318963242) (lf 1946296333) (lf 1946296333)) (node (lf 9224218816401005428890) (lf 1062947375842476080) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15638257833) (lf 900827140072210486)) (node (node (lf 10671562903) (lf 1044909887320424456) (lf 10671562903) (lf 10671562903)) (lf 99135754527527676485877768) (lf 16443662517) (lf 9298086838244058185752)) (node (node (lf 1026919682362613922) (lf 90170691190804) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 114912858284177) (lf 3350935) (lf 102265185058846))) (node (node (node (lf 11208302727) (lf 1004407179904008204) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 8707628904894762926116) (lf 31339638579221) (lf 31339638579221)) (lf 942183) (lf 878301992559493136)) (node (node (lf 113809185431691) (lf 116012436029488) (lf 113809185431691) (lf 113809185431691)) (node (lf 69823216705567) (lf 1044942872669356080) (lf 69823216705567) (lf 69823216705567)) (lf 1941613) (lf 1008922877850550356)) (node (node (lf 87971199107208) (lf 87970325856268) (lf 87971199107208) (lf 87971199107208)) (lf 13893197963) (lf 16577781943) (lf 1144006672784883740)) (node (node (lf 26940786663461) (lf 97859890708500) (lf 26940786663461) (lf 26940786663461)) (lf 134704738771141) (lf 3522841) (lf 8265042157312772997160))) (node (node (node (lf 79791760605869320014209028) (lf 116009483894820) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1499191) (lf 1044938478649671716) (lf 1499191) (lf 1499191)) (lf 7047258149) (lf 1335324)) (node (node (lf 44533509398537) (lf 116012436914256) (lf 44533509398537) (lf 44533509398537)) (node (lf 106115691421857) (lf 8781713126461723738162) (lf 106115691421857) (lf 106115691421857)) (lf 139654017663206) (lf 123154966773776)) (node (node (lf 88521357615255) (lf 76969572433932) (lf 88521357615255) (lf 88521357615255)) (lf 936861435992506508) (lf 9372081034555501134010) (lf 1008905279020367900)) (node (node (lf 31339370061833) (lf 134153036005396) (lf 31339370061833) (lf 31339370061833)) (lf 1728663) (lf 3195187) (lf 123158187999296)))) (node (node (node (node (lf 1597575) (lf 9298023804341949300790) (lf 1597575) (lf 1597575)) (node (lf 7315267627) (lf 1044928582776586282) (lf 7315267627) (lf 7315267627)) (lf 1777817) (lf 3473751)) (node (node (lf 2885804043) (lf 122608164306980) (lf 2885804043) (lf 2885804043)) (node (lf 138001528627387) (lf 855787294702420010) (lf 138001528627387) (lf 138001528627387)) (lf 7986798631) (lf 13087719478)) (node (node (lf 29139004497941) (lf 846766899026231304) (lf 29139004497941) (lf 29139004497941)) (node (lf 13893181639) (lf 1044949475376562256) (lf 13893181639) (lf 13893181639)) (lf 7852679219) (lf 102264782405656)) (node (node (lf 319523) (lf 765699907113009166) (lf 319523) (lf 319523)) (lf 6510223439) (lf 2089213) (lf 954875276826345500))) (node (node (node (lf 9463472261) (lf 116007603994632) (lf 9463472261) (lf 9463472261)) (node (lf 92487031301390908245950482) (lf 114361827065936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1024077) (lf 3342709)) (node (node (lf 112709673787531) (lf 950363986388828202) (lf 112709673787531) (lf 112709673787531)) (node (lf 105565801365684) (lf 127550328602672) (lf 105565801365684) (lf 105565801365684)) (lf 15638012073) (lf 1135014320695902262)) (node (node (lf 12282159251) (lf 1062952875280138248) (lf 12282159251) (lf 12282159251)) (lf 114912455598217) (lf 16443547861) (lf 837756396002066460)) (node (node (lf 1368103) (lf 12617777172) (lf 1368103) (lf 1368103)) (lf 123709085556881) (lf 3260681) (lf 139648580960286))) (node (node (node (lf 13355835527) (lf 116008006582286) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412501) (lf 103365099257892) (lf 64324987412501) (lf 64324987412501)) (lf 1876163) (lf 1144021517400522768)) (node (node (lf 927820697673220230) (lf 116010422566962) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 140200551833759) (lf 1062963868517138480) (lf 140200551833759) (lf 140200551833759)) (lf 8389501005) (lf 1144052856904466556)) (node (node (lf 972865490711134344) (lf 6272631652368769122316) (lf 972865490711134344) (lf 972865490711134344)) (lf 44535388872717) (lf 2007257) (lf 12885426204)) (node (node (lf 31339370061863) (lf 129749620228116) (lf 31339370061863) (lf 31339370061863)) (lf 1098997070630109380) (lf 3522847) (lf 138550545711156))) (node (node (node (lf 92919001325703) (lf 116010423418930) (lf 92919001325703) (lf 92919001325703)) (node (lf 855784546461073558) (lf 846770199574429734) (lf 855784546461073558) (lf 855784546461073558)) (lf 7852564549) (lf 116559171977244)) (node (node (lf 88520417992845) (lf 129757338894444) (lf 88520417992845) (lf 88520417992845)) (node (lf 565315) (lf 127555966140472) (lf 565315) (lf 565315)) (lf 1144045712696983758) (lf 711652306021744664)) (node (node (lf 105014032031887) (lf 1071933684510490636) (lf 105014032031887) (lf 105014032031887)) (lf 1695823) (lf 16980598973) (lf 864791188308672540)) (node (node (lf 92919941079177) (lf 1071986461069115412) (lf 92919941079177) (lf 92919941079177)) (lf 1630359) (lf 3375425) (lf 138552156323916))))) (node (node (node (node (node (lf 90119) (lf 123159530176596) (lf 90119) (lf 90119)) (node (lf 127554691580068) (lf 103365100175396) (lf 127554691580068) (lf 127554691580068)) (lf 6510288921) (lf 3547567)) (node (node (lf 92919001325701) (lf 122608298491966) (lf 92919001325701) (lf 92919001325701)) (node (lf 9076653868811560468630) (lf 936852087726800934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638241477) (lf 139648916504604)) (node (node (lf 114908697043081) (lf 1099008065611399276) (lf 114908697043081) (lf 114908697043081)) (node (lf 97926681115941660810297348) (lf 1071984262045827128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449944113) (lf 900803493189877784)) (node (node (lf 8191210140077751713934) (lf 1062926485121597452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 113813078204559) (lf 1139548161054703804) (lf 1008908577555300380))) (node (node (node (lf 7158066364012550996100) (lf 8265042170506912530496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315267621) (lf 12617777200) (lf 7315267621) (lf 7315267621)) (lf 2056403) (lf 3539297)) (node (node (lf 10403045515) (lf 1099000915631702052) (lf 10403045515) (lf 10403045515)) (node (lf 105015911276715) (lf 1071960076816597034) (lf 105015911276715) (lf 105015911276715)) (lf 16040911015) (lf 14228676692)) (node (node (lf 83418980840616371454885892) (lf 74770549178376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15503777927) (lf 1071986466303623276) (lf 15503777927) (lf 15503777927)) (lf 13724936101522781798452) (lf 7379508360984463310872)) (node (node (lf 1400995) (lf 1071944681774759950) (lf 1400995) (lf 1400995)) (lf 6510223433) (lf 2072801) (lf 1008919572671741980))) (node (node (node (lf 13221798021) (lf 116007872135180) (lf 13221798021) (lf 13221798021)) (node (lf 133603213615283) (lf 1099008062188847212) (lf 133603213615283) (lf 133603213615283)) (lf 2089183) (lf 3383707)) (node (node (lf 112159649513604) (lf 1071972721200316458) (lf 112159649513604) (lf 112159649513604)) (node (lf 35738356244511) (lf 107764756545584) (lf 35738356244511) (lf 35738356244511)) (lf 15906726091) (lf 918841539252813888)) (node (node (lf 31337759301653) (lf 76969035333644) (lf 31337759301653) (lf 31337759301653)) (lf 8560226109437932765320) (lf 8523800631) (lf 1144001175226662940)) (node (node (lf 100616656707719) (lf 90163174998036) (lf 100616656707719) (lf 100616656707719)) (lf 1745107) (lf 3457297) (lf 7822284265248361283614))) (node (node (node (lf 40133852274697) (lf 116009482878996) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915996995749) (lf 8707664933691781955620) (lf 103915996995749) (lf 103915996995749)) (lf 1990891) (lf 900827138058944536)) (node (node (lf 44531361898509) (lf 116011227922488) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581121) (lf 1099008059235991600) (lf 1581121) (lf 1581121)) (lf 130307833233612) (lf 819734300642738192)) (node (node (lf 12550627475) (lf 6567806579146423091212) (lf 12550627475) (lf 12550627475)) (lf 130305886871749) (lf 16980599019) (lf 15033171996)) (node (node (lf 57727112241161) (lf 12616925204) (lf 57727112241161) (lf 57727112241161)) (lf 1540295949652901910) (lf 3326245) (lf 105565599039546)))) (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (node (lf 102266058326154) (lf 91270202916902) (lf 102266058326154) (lf 102266058326154)) (lf 1777877) (lf 3342661)) (node (node (lf 110512261243017) (lf 950350791846445092) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737953542169) (lf 103365501911082) (lf 35737953542169) (lf 35737953542169)) (lf 15906676901) (lf 1008913529518686238)) (node (node (lf 936828446616682632) (lf 846754804398145544) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 117111747289221) (lf 1062953978281427006) (lf 117111747289221) (lf 117111747289221)) (lf 7315529777) (lf 1008889885857382424)) (node (node (lf 123705863905425) (lf 936852085981970444) (lf 123705863905425) (lf 123705863905425)) (lf 8781650092566125297806) (lf 210015244632126) (lf 954868679756480540))) (node (node (node (lf 4630585349) (lf 8265069192104676802624) (lf 4630585349) (lf 4630585349)) (node (lf 4362477585) (lf 129753110380592) (lf 4362477585) (lf 4362477585)) (lf 2056347) (lf 3285391)) (node (node (lf 13624500363) (lf 1062965521677123622) (lf 13624500363) (lf 13624500363)) (node (lf 138001260109995) (lf 97860293378096) (lf 138001260109995) (lf 138001260109995)) (lf 7047028777) (lf 1144021519816441908)) (node (node (lf 3691192343) (lf 1044909887320358920) (lf 3691192343) (lf 3691192343)) (node (lf 44535120437257) (lf 8781713142954398154832) (lf 44535120437257) (lf 44535120437257)) (lf 13724936101521842143284) (lf 8265006119719660945432)) (node (node (lf 99517145063557) (lf 1062952875682791438) (lf 99517145063557) (lf 99517145063557)) (lf 123709085573325) (lf 3285391) (lf 1135030259721961500))) (node (node (node (lf 2617368583) (lf 122604942196748) (lf 2617368583) (lf 2617368583)) (node (lf 8929061901273685835922) (lf 765702099828031524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15101206689) (lf 3539327)) (node (node (lf 9961376916589078724614) (lf 14966816816) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 69823350956063) (lf 130854501072944) (lf 69823350956063) (lf 69823350956063)) (lf 16040943787) (lf 1144021520621748288)) (node (node (lf 10330573028832560988180) (lf 1062926485121302540) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 13893214411) (lf 2023607) (lf 900812289282998300)) (node (node (lf 8486322021408760414342) (lf 93461709930516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1744981) (lf 3293461) (lf 105564391079976))) (node (node (node (lf 79791760605864921497911300) (lf 14160429076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134153036538034) (lf 855787294299766820) (lf 134153036538034) (lf 134153036538034)) (lf 8929278100447367282850) (lf 1135014318682636312)) (node (node (lf 26939175837705) (lf 122608298721342) (lf 26939175837705) (lf 26939175837705)) (node (lf 175926223028272) (lf 1098981675117740082) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 1134986279256293392)) (node (node (lf 157234323775510) (lf 8707628891700623392780) (lf 157234323775510) (lf 157234323775510)) (lf 130306155323533) (lf 17114816699) (lf 918833285130780700)) (node (node (lf 31338833158153) (lf 114361826410516) (lf 31338833158153) (lf 31338833158153)) (lf 1777815) (lf 3326247) (lf 112163071557696)))) (node (node (node (node (lf 1597573) (lf 7084387493895012302902) (lf 1597573) (lf 1597573)) (node (lf 1053944578863022218) (lf 93469226237994) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 15101272217) (lf 3457359)) (node (node (lf 7379454317793297612932) (lf 1004400584444756004) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105016045559987) (lf 8707664936990316838954) (lf 105016045559987) (lf 105016045559987)) (lf 7449944167) (lf 1008913530189774888)) (node (node (lf 12013723795) (lf 1062937482117349384) (lf 12013723795) (lf 12013723795)) (node (lf 8412670172895966150788) (lf 1044942878306795588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1657385142991847472) (lf 6641539518842936737816)) (node (node (lf 1008911880453079184) (lf 1098981672567603212) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 5436465229) (lf 17114783983) (lf 954873077803057180))) (node (node (node (lf 2483200005) (lf 9298167931624653324364) (lf 2483200005) (lf 2483200005)) (node (lf 4362477585) (lf 12617777208) (lf 4362477585) (lf 4362477585)) (lf 794653) (lf 3482023)) (node (node (lf 42333143965709) (lf 116009885696042) (lf 42333143965709) (lf 42333143965709)) (node (lf 9224227823600260169882) (lf 1071954575231434800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 128108608430249) (lf 918841538581725238)) (node (node (lf 10268893319) (lf 882808890184990728) (lf 10268893319) (lf 10268893319)) (lf 110514274869385) (lf 139104664576181) (lf 9371900836136794882072)) (node (node (lf 1026913085091496068) (lf 93469226123284) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 123709085573265) (lf 3547567) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 1062965519932293132) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 9002776810074652622884) (lf 64325255864371) (lf 64325255864371)) (lf 1892581) (lf 878304191582781456)) (node (node (lf 87420906365063) (lf 127557509644336) (lf 87420906365063) (lf 87420906365063)) (node (lf 69823216672799) (lf 1062957271447273520) (lf 69823216672799) (lf 69823216672799)) (lf 8389501005) (lf 1144030866671910996)) (node (node (lf 972865490711134344) (lf 87970325921804) (lf 972865490711134344) (lf 972865490711134344)) (lf 15772246155) (lf 2023669) (lf 12080021532)) (node (node (lf 31338833174565) (lf 3758489620) (lf 31338833174565) (lf 31338833174565)) (lf 1098997070630109380) (lf 3359007) (lf 9371900844932887904296))) (node (node (node (lf 84122371432583) (lf 122606553661476) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339772796967) (lf 1062952877159186468) (lf 31339772796967) (lf 31339772796967)) (lf 7852630117) (lf 1597468)) (node (node (lf 10035389090457605750792) (lf 127557510332520) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953575585) (lf 9003074055346641010738) (lf 12953575585) (lf 12953575585)) (lf 131407344877774) (lf 138548129792016)) (node (node (lf 88521357615247) (lf 103363488645132) (lf 88521357615247) (lf 88521357615247)) (lf 1062963875027697804) (lf 2072701) (lf 1135006070465789980)) (node (node (lf 57728186064937) (lf 1071971067906097172) (lf 57728186064937) (lf 57728186064937)) (lf 2023647) (lf 3178809) (lf 138551351017536)))) (node (node (node (node (lf 1204363) (lf 9371900852629469298742) (lf 1204363) (lf 1204363)) (node (lf 2885984269) (lf 1062942981286101034) (lf 2885984269) (lf 2885984269)) (lf 1827019) (lf 3318163)) (node (node (lf 9597722763) (lf 1044951123033391140) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648939) (lf 882808892466692138) (lf 103916399648939) (lf 103916399648939)) (lf 6912794663) (lf 13087752250)) (node (node (lf 46731190542357) (lf 747672308155727880) (lf 46731190542357) (lf 46731190542357)) (node (lf 15503794375) (lf 1062963873886077008) (lf 15503794375) (lf 15503794375)) (lf 16846332147) (lf 105563317338136)) (node (node (lf 352291) (lf 87970460073998) (lf 352291) (lf 352291)) (lf 5436465169) (lf 17114833121) (lf 1008918473160097820))) (node (node (node (lf 11074084997) (lf 116011094310920) (lf 11074084997) (lf 11074084997)) (node (lf 102816619602099) (lf 127555966599272) (lf 102816619602099) (lf 102816619602099)) (lf 630813) (lf 3449251)) (node (node (lf 112709673787525) (lf 950367284923760682) (lf 112709673787525) (lf 112709673787525)) (node (lf 1135012671898730676) (lf 129749620293680) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1049465172316979368) (lf 1144021519950659638)) (node (node (lf 10671546503) (lf 1071960074534895624) (lf 10671546503) (lf 10671546503)) (lf 128106595131529) (lf 16443416757) (lf 864777994168942620)) (node (node (lf 10846928731713944436742) (lf 129753110380564) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 123709085524113) (lf 3293449) (lf 6715425577628246376478))) (node (node (node (lf 11208417415) (lf 116008006647822) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 1044925280483147812) (lf 31339638464533) (lf 31339638464533)) (lf 1876131) (lf 107212584484888)) (node (node (lf 927828394254614662) (lf 116011094655026) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 864796144299327646) (lf 1071971067906097200) (lf 864796144299327646) (lf 864796144299327646)) (lf 139104127639757) (lf 684626310076760080)) (node (node (lf 118757994471560) (lf 738667307924226060) (lf 118757994471560) (lf 118757994471560)) (lf 59928551661581) (lf 1908953) (lf 13422362652)) (node (node (lf 26940786663433) (lf 130849266073620) (lf 26940786663433) (lf 26940786663433)) (lf 974937) (lf 3178789) (lf 105565330604086))) (node (node (node (lf 110511187370119) (lf 122607493185586) (lf 110511187370119) (lf 110511187370119)) (node (lf 1107989974220161190) (lf 91263223595046) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7852564517) (lf 116561319460892)) (node (node (lf 114908697059469) (lf 130856045215854) (lf 114908697059469) (lf 114908697059469)) (node (lf 1614019) (lf 129754989428792) (lf 1614019) (lf 1614019)) (lf 7449976937) (lf 10200776728)) (node (node (lf 8191075032088930599054) (lf 1098955282677366796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1504262754050629702) (lf 16980549869) (lf 927841584031383580)) (node (node (lf 128104447402149) (lf 1099008059235991572) (lf 128104447402149) (lf 128104447402149)) (lf 2023575) (lf 3440961) (lf 139651667968076))))) (node (node (node (node (node (lf 155655) (lf 138552693194836) (lf 155655) (lf 155655)) (node (lf 127554691580040) (lf 1062939682751217700) (lf 127554691580040) (lf 127554691580040)) (lf 5973286937) (lf 3195205)) (node (node (lf 92919001391241) (lf 129756533358700) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737953558581) (lf 1062952877293404198) (lf 35737953558581) (lf 35737953558581)) (lf 15638241445) (lf 139651063988252)) (node (node (lf 114909770817677) (lf 720652915320127496) (lf 114909770817677) (lf 114909770817677)) (node (lf 97926681115943859833552900) (lf 1071986461069115448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449747505) (lf 918817891967795224)) (node (node (lf 88521357598865) (lf 1098955282677432332) (lf 88521357598865) (lf 88521357598865)) (lf 131405532684431) (lf 2089087) (lf 1144016568389681180))) (node (node (node (lf 872488965) (lf 7600977398250670227520) (lf 872488965) (lf 872488965)) (node (lf 7315267597) (lf 107762877497392) (lf 7315267597) (lf 7315267597)) (lf 1728667) (lf 3211625)) (node (node (lf 11476787339) (lf 950352991003951142) (lf 11476787339) (lf 11476787339)) (node (lf 105015911211163) (lf 1098981674580869162) (lf 105015911211163) (lf 105015911211163)) (lf 15503777959) (lf 15033983072)) (node (node (lf 83418980840616371656237060) (lf 103363220209672) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8486430125394151096454) (lf 1099008064067895404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13724936101522781667380) (lf 9297978751853001097240)) (node (node (lf 1466531) (lf 846770197963816974) (lf 1466531) (lf 1466531)) (lf 5436416017) (lf 2072769) (lf 1008922871206674460))) (node (node (node (lf 1105927) (lf 950352989259120652) (lf 1105927) (lf 1105927)) (node (lf 8929061901273753084066) (lf 747687701318516772) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1826975) (lf 3441023)) (node (node (lf 112159850864772) (lf 1098994318964588586) (lf 112159850864772) (lf 112159850864772)) (node (lf 69823350956091) (lf 114361826410544) (lf 69823350956091) (lf 69823350956091)) (lf 15906726059) (lf 954870336271843392)) (node (node (lf 31337759285257) (lf 801717702841499660) (lf 31337759285257) (lf 31337759285257)) (lf 8560262138234951729288) (lf 2023667) (lf 11274616860)) (node (node (lf 127005875314855) (lf 103365099159572) (lf 127005875314855) (lf 127005875314855)) (lf 1728707) (lf 3178773) (lf 9298023791147809767454))) (node (node (node (lf 40134926082057) (lf 122606552645652) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702859460787) (lf 103365099323428) (lf 134702859460787) (lf 134702859460787)) (lf 1925315) (lf 918841536568459288)) (node (node (lf 26939175854089) (lf 127557509644344) (lf 26939175854089) (lf 26939175854089)) (node (lf 35738356228145) (lf 1099009158747635760) (lf 35738356228145) (lf 35738356228145)) (lf 138554371817676) (lf 837748699420655632)) (node (node (lf 12550627467) (lf 765688906225369100) (lf 12550627467) (lf 12550627467)) (lf 130305886871693) (lf 16980598971) (lf 16912449564)) (node (node (lf 31339370061861) (lf 129749620293652) (lf 31339370061861) (lf 31339370061861)) (lf 1777875) (lf 3162407) (lf 138550948364346)))) (node (node (node (node (lf 1138821) (lf 139654889193596) (lf 1138821) (lf 1138821)) (node (lf 128655344099490) (lf 103365234393126) (lf 128655344099490) (lf 128655344099490)) (lf 14564368537) (lf 3424585)) (node (node (lf 6198790635083801870468) (lf 950352990869733412) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 94298575369917379513745432) (lf 882798990016774186) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 16443547845) (lf 1134996726899245086)) (node (node (lf 936836693155233928) (lf 765699906710355976) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7822338331541218279556) (lf 1071961177536184382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047094321) (lf 1134990677302804504)) (node (node (lf 864779649745617040) (lf 1044938477039058956) (lf 864779649745617040) (lf 864779649745617040)) (lf 8781650092566125265038) (lf 1720444884563640382) (lf 1008911876090232860))) (node (node (node (lf 1409392645) (lf 8265096213702441074752) (lf 1409392645) (lf 1409392645)) (node (lf 532529) (lf 134151156957232) (lf 532529) (lf 532529)) (lf 1126021966727823514) (lf 3375473)) (node (node (lf 1155085) (lf 1071972720931880998) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029082) (lf 103366038798384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13282128667113555558440) (lf 878304194132918326)) (node (node (lf 3691241495) (lf 1071931485487235080) (lf 3691241495) (lf 3691241495)) (node (lf 57729259970569) (lf 8781713156148537688168) (lf 57729259970569) (lf 57729259970569)) (lf 16980549875) (lf 9298059816646293913624)) (node (node (lf 125906229469349) (lf 8707800029585975410702) (lf 125906229469349) (lf 125906229469349)) (lf 114912858316945) (lf 3293443) (lf 1144037459110920220))) (node (node (node (lf 9597689991) (lf 116011094343692) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 765702100364902436) (lf 1482805) (lf 1482805)) (lf 1013431976446263456) (lf 878285499884830736)) (node (node (lf 9961593089371192508422) (lf 122608297689136) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638576148511) (lf 134153036005424) (lf 34638576148511) (lf 34638576148511)) (lf 16846250155) (lf 1144024269602144328)) (node (node (lf 10330573028832560971784) (lf 1098955282677137420) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 15772262603) (lf 16577880247) (lf 927833887449874460)) (node (node (lf 1035927981061849222) (lf 103365501861908) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 7852433477) (lf 3326229) (lf 138549740404776))) (node (node (node (lf 79791760605869319544422404) (lf 14161510420) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 134152566751396) (lf 882808892064038948) (lf 134152566751396) (lf 134152566751396)) (lf 7852597349) (lf 1144021517937393688)) (node (node (lf 44531361882121) (lf 116011631607876) (lf 44531361882121) (lf 44531361882121)) (node (lf 1441187619047669808) (lf 8707908135768241799218) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 8523735119) (lf 105562780467216)) (node (node (lf 157234323775502) (lf 9002776796880513089548) (lf 157234323775502) (lf 157234323775502)) (lf 130305886822541) (lf 16846315707) (lf 927840484519739420)) (node (node (lf 57728185999397) (lf 129754989428756) (lf 57728185999397) (lf 57728185999397)) (lf 1728711) (lf 3195179) (lf 113262583201856)))) (node (node (node (node (lf 1138823) (lf 7822284278442500816950) (lf 1138823) (lf 1138823)) (node (lf 3288686629) (lf 103365502828586) (lf 3288686629) (lf 3288686629)) (lf 1777865) (lf 3539279)) (node (node (lf 1138699) (lf 116009483042852) (lf 1138699) (lf 1138699)) (node (lf 105016045559979) (lf 103365501976618) (lf 105016045559979) (lf 105016045559979)) (lf 7047274535) (lf 12080930868)) (node (node (lf 12013756563) (lf 1071944681372106760) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 1062957276816310340) (lf 1630279) (lf 1630279)) (lf 1657384043480219696) (lf 7379454317788934766616)) (node (node (lf 1008911880453030032) (lf 8707800028486463782924) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 53331750412361) (lf 17114718399) (lf 1008916274136809500))) (node (node (node (lf 4630683653) (lf 9371954912317672259668) (lf 4630683653) (lf 4630683653)) (node (lf 32439284441139) (lf 129753110380600) (lf 32439284441139) (lf 32439284441139)) (lf 1024085) (lf 3277173)) (node (node (lf 5167521805) (lf 116011094589482) (lf 5167521805) (lf 5167521805)) (node (lf 139100906021045) (lf 1098976173398310960) (lf 139100906021045) (lf 139100906021045)) (lf 15638241449) (lf 954870335600754742)) (node (node (lf 12282175639) (lf 936852085713534984) (lf 12282175639) (lf 12282175639)) (lf 128107132035271) (lf 16980549845) (lf 10603446300)) (node (node (lf 8412526037914533249156) (lf 10737811476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 123709085556937) (lf 3178761) (lf 116558836432926))) (node (node (node (lf 10134610055) (lf 1098994316951322636) (lf 10134610055) (lf 10134610055)) (node (lf 29140480991253) (lf 801730896981262372) (lf 29140480991253) (lf 29140480991253)) (lf 1925349) (lf 878307490117713936)) (node (node (lf 113810124972175) (lf 127558314950704) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911309471) (lf 1071964470836232240) (lf 105015911309471) (lf 105015911309471)) (lf 1024109) (lf 1135030264486920288)) (node (node (lf 118757994471574) (lf 103364831576076) (lf 118757994471574) (lf 118757994471574)) (lf 1679437) (lf 2023657) (lf 12214255644)) (node (node (lf 22542605918217) (lf 12616859668) (lf 22542605918217) (lf 22542605918217)) (lf 118761551708356) (lf 3473695) (lf 105565196386356))) (node (node (node (lf 92918464454791) (lf 116009886548010) (lf 92918464454791) (lf 92918464454791)) (node (lf 34638441930791) (lf 1098981674178215972) (lf 34638441930791) (lf 34638441930791)) (lf 7315693637) (lf 107214597963804)) (node (node (lf 10035389090457605734408) (lf 127558315638888) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953559201) (lf 104466221613112) (lf 12953559201) (lf 12953559201)) (lf 139654017663182) (lf 7527136352371890192400)) (node (node (lf 105014166282395) (lf 882782497342357516) (lf 105014166282395) (lf 105014166282395)) (lf 1062962225558880396) (lf 16980599029) (lf 1144013269854748700)) (node (node (lf 57727649128457) (lf 1062977062656868372) (lf 57727649128457) (lf 57727649128457)) (lf 1826967) (lf 3277113) (lf 139650862661696)))) (node (node (node (node (lf 1335435) (lf 8265006138411358617658) (lf 1335435) (lf 1335435)) (node (lf 7315218469) (lf 1098971778305130538) (lf 7315218469) (lf 7315218469)) (lf 2056415) (lf 3375457)) (node (node (lf 10403029131) (lf 1062965521542905892) (lf 10403029131) (lf 10403029131)) (node (lf 103916399648923) (lf 936852087995236394) (lf 103916399648923) (lf 103916399648923)) (lf 16040927463) (lf 12886237248)) (node (node (lf 46732801155093) (lf 747672308692598792) (lf 46732801155093) (lf 46732801155093)) (node (lf 13490512007) (lf 1071971073140834384) (lf 13490512007) (lf 13490512007)) (lf 16443662515) (lf 116558433779736)) (node (node (lf 417827) (lf 103364831592462) (lf 417827) (lf 417827)) (lf 5436448841) (lf 17114833089) (lf 1135019264605519900))) (node (node (node (lf 13221568645) (lf 122608164077576) (lf 13221568645) (lf 13221568645)) (node (lf 100617462112403) (lf 129754989854828) (lf 100617462112403) (lf 100617462112403)) (lf 1024029) (lf 3187075)) (node (node (lf 79174300680324) (lf 950373881993625642) (lf 79174300680324) (lf 79174300680324)) (node (lf 138551351550132) (lf 130849266139184) (lf 138551351550132) (lf 138551351550132)) (lf 7315742763) (lf 878307492936286266)) (node (node (lf 12282224791) (lf 720654015100207116) (lf 12282224791) (lf 12282224791)) (lf 128107668971721) (lf 139104664461493) (lf 918821190502694940)) (node (node (lf 10847144912192706764834) (lf 130852622024724) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 1008921229322191048) (lf 3326217) (lf 7084369466302363254814))) (node (node (node (lf 13356032135) (lf 116011094360078) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 1062939679261065252) (lf 64325255864357) (lf 64325255864357)) (lf 1925351) (lf 13087473688)) (node (node (lf 1187857) (lf 1062965522482430002) (lf 1187857) (lf 1187857)) (node (lf 1144019871287689398) (lf 1062977062656868400) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 139104127590605) (lf 711647907975233552)) (node (node (lf 10671579283) (lf 846766899294666764) (lf 10671579283) (lf 10671579283)) (lf 114912724082885) (lf 135256306680024) (lf 13690830876)) (node (node (lf 57727649128487) (lf 134148203610132) (lf 57727649128487) (lf 57727649128487)) (lf 729111) (lf 3195173) (lf 116560447045686))) (node (node (node (lf 110512261111943) (lf 14966587448) (lf 110512261111943) (lf 110512261111943)) (node (lf 1107989974220161174) (lf 103365233475622) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6778560549) (lf 123158389325852)) (node (node (lf 88520417992841) (lf 134154580099188) (lf 88520417992841) (lf 88520417992841)) (node (lf 1630403) (lf 130854501072952) (lf 1630403) (lf 1630403)) (lf 7449976913) (lf 810731499300290584)) (node (node (lf 8191210140627843104918) (lf 801717703244398604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1504262754050629646) (lf 16980549821) (lf 1008906378532012060)) (node (node (lf 128104447402121) (lf 765702107344224292) (lf 128104447402121) (lf 128104447402121)) (lf 9076798002143725928598) (lf 3473729) (lf 116562057658446))))) (node (node (node (node (node (lf 155659) (lf 139652204838996) (lf 155659) (lf 155659)) (node (lf 127554691563656) (lf 1098968479770247204) (lf 127554691563656) (lf 127554691563656)) (lf 15101272277) (lf 3260741)) (node (node (lf 110511187435657) (lf 134154579869812) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737953558569) (lf 801734195516145706) (lf 35737953558569) (lf 35737953558569)) (lf 16443613413) (lf 13087522846)) (node (node (lf 114909770817673) (lf 846753704886501384) (lf 114909770817673) (lf 114909770817673)) (node (lf 117111747322053) (lf 1099008059235991608) (lf 117111747322053) (lf 117111747322053)) (lf 7315726417) (lf 927825091356753944)) (node (node (lf 123705863954585) (lf 855787292689154060) (lf 123705863954585) (lf 123705863954585)) (lf 8781650092566125297862) (lf 210015244697710) (lf 918839882200645660))) (node (node (node (lf 1409359877) (lf 8265060184905422045248) (lf 1409359877) (lf 1409359877)) (node (lf 7315169293) (lf 114359947362352) (lf 7315169293) (lf 7315169293)) (lf 2056395) (lf 3309929)) (node (node (lf 13624270987) (lf 116009617260582) (lf 13624270987) (lf 13624270987)) (node (lf 138001528610987) (lf 8707746001783609655338) (lf 138001528610987) (lf 138001528610987)) (lf 9076870068535266164902) (lf 16913031292)) (node (node (lf 1237015) (lf 882780298319101960) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 8707908152260916215888) (lf 1646665) (lf 1646665)) (lf 13724904574675183108148) (lf 7527136356769936703512)) (node (node (lf 1351717) (lf 103363622862862) (lf 1351717) (lf 1351717)) (lf 6510223377) (lf 1843393) (lf 1135023662652096540))) (node (node (node (lf 1006706695) (lf 122604942131212) (lf 1006706695) (lf 1006706695)) (node (lf 8929043885775664726162) (lf 747687701855387684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 193520556769360) (lf 3473791)) (node (node (lf 1171471) (lf 14160429104) (lf 1171471) (lf 1171471)) (node (lf 35738356211743) (lf 127555966140464) (lf 35738356211743) (lf 35738356211743)) (lf 16846282987) (lf 1008913531800387648)) (node (node (lf 48932092846101) (lf 76969572204556) (lf 48932092846101) (lf 48932092846101)) (lf 8560262142083443769480) (lf 2089207) (lf 810740295393411100)) (node (node (lf 1035927981128999074) (lf 1062939679260966932) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1990867) (lf 3195157) (lf 9372080983420424912926))) (node (node (node (lf 79790579942186610048679940) (lf 116009885581332) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 134702322573477) (lf 1044925280483213348) (lf 134702322573477) (lf 134702322573477)) (lf 1925283) (lf 954870333587488792)) (node (node (lf 44531361898505) (lf 129756532932664) (lf 44531361898505) (lf 44531361898505)) (node (lf 1441187619047669808) (lf 1062947375842525234) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1135037413930598604) (lf 864770297587531792)) (node (node (lf 837756402512576650) (lf 846770197829599244) (lf 837756402512576650) (lf 837756402512576650)) (lf 130306155323589) (lf 17114816755) (lf 17046683676)) (node (node (lf 26940786647049) (lf 104466221613076) (lf 26940786647049) (lf 26940786647049)) (lf 1827033) (lf 3211559) (lf 139650460008506)))) (node (node (node (node (lf 1204357) (lf 9298167918430513791028) (lf 1204357) (lf 1204357)) (node (lf 128654337392778) (lf 93469226172458) (lf 128654337392778) (lf 128654337392778)) (lf 15101272265) (lf 3457353)) (node (node (lf 7379382255801213173892) (lf 116009482977316) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11511056563710483300376) (lf 1062942977795948586) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 16443547813) (lf 1135014319085289502)) (node (node (lf 936836693155217544) (lf 87970057420808) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8412634141899923931268) (lf 1098982775300456510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1657385143260479536) (lf 1143997876691763224)) (node (node (lf 1008894837821472912) (lf 1062952875548573708) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8781650092016033906830) (lf 17114816751) (lf 1144019866924613660))) (node (node (node (lf 2483134469) (lf 9371954901322555981888) (lf 2483134469) (lf 2483134469)) (node (lf 401425) (lf 103366039699506) (lf 401425) (lf 401425)) (lf 794709) (lf 3441009)) (node (node (lf 5167489035) (lf 116009885630506) (lf 5167489035) (lf 5167489035)) (node (lf 9224227824150619963546) (lf 1044932977064558640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15638257865) (lf 878307492667850806)) (node (node (lf 10268893331) (lf 103363220275208) (lf 10268893331) (lf 10268893331)) (lf 57729796874249) (lf 16443662549) (lf 9298077831044803428376)) (node (node (lf 810740302977712260) (lf 8781587005880947834894) (lf 810740302977712260) (lf 810740302977712260)) (lf 123709085573321) (lf 3318163) (lf 100066161770526))) (node (node (node (lf 10134560903) (lf 122608164110348) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 846770199440212004) (lf 31339638579237) (lf 31339638579237)) (lf 843877) (lf 107212047613968)) (node (node (lf 87420906365067) (lf 116011630624816) (lf 87420906365067) (lf 87420906365067)) (node (lf 69823216705591) (lf 936856480001851440) (lf 69823216705591) (lf 69823216705591)) (lf 15772246187) (lf 1144026468625399884)) (node (node (lf 88520954929289) (lf 765699906978791436) (lf 88520954929289) (lf 88520954929289)) (lf 13758980235) (lf 17114783927) (lf 1008898681950502940)) (node (node (lf 1384489) (lf 1062942977795899412) (lf 1384489) (lf 1384489)) (lf 64327135043605) (lf 3424537) (lf 7822239234749645635624))) (node (node (node (lf 79791760605869320014209030) (lf 129756532932628) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 134153036538020) (lf 936852087592583204) (lf 134153036538020) (lf 134153036538020)) (lf 7047258181) (lf 107212987154460)) (node (node (lf 44533509398541) (lf 122608701374532) (lf 44533509398541) (lf 44533509398541)) (node (lf 175926222979120) (lf 8781695112063214223410) (lf 175926222979120) (lf 175926222979120)) (lf 1144045712696983758) (lf 116557896908816)) (node (node (lf 1288063580368977934) (lf 801717702841729036) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1062963875027697860) (lf 16846250171) (lf 954862082686615580)) (node (node (lf 57727112224777) (lf 130854501072916) (lf 57727112224777) (lf 57727112224777)) (lf 2023635) (lf 3162419) (lf 116561118134336)))) (node (node (node (node (lf 1204359) (lf 8265006136212335362102) (lf 1204359) (lf 1204359)) (node (lf 3288686605) (lf 882798996190953514) (lf 3288686605) (lf 3288686605)) (lf 14564270233) (lf 3424599)) (node (node (lf 1006739467) (lf 116011094540324) (lf 1006739467) (lf 1006739467)) (node (lf 105016045559963) (lf 1062942977796014122) (lf 105016045559963) (lf 105016045559963)) (lf 7449927719) (lf 12214362166)) (node (node (lf 945853788618670227) (lf 738665108900970504) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 5302198343) (lf 1071964476071067716) (lf 5302198343) (lf 5302198343)) (lf 1990771) (lf 7822176175558769311768)) (node (node (lf 303139) (lf 9003074034455920082956) (lf 303139) (lf 303139)) (lf 5436465225) (lf 9408965512754617893054) (lf 927853678659469340))) (node (node (node (lf 4630814725) (lf 950352988990685192) (lf 4630814725) (lf 4630814725)) (node (lf 92484965266054652776169490) (lf 107764757299268) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 696349) (lf 3309941)) (node (node (lf 5167620109) (lf 122608164356138) (lf 5167620109) (lf 5167620109)) (node (lf 139101174472885) (lf 12616925232) (lf 139101174472885) (lf 139101174472885)) (lf 128108474212521) (lf 1008913531129298998)) (node (node (lf 10671546515) (lf 1044938476770623496) (lf 10671546515) (lf 10671546515)) (lf 128107132035269) (lf 16980549813) (lf 819741997224149020)) (node (node (lf 1026919682161262724) (lf 97867272699924) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 114912724066449) (lf 3211529) (lf 138549069316126))) (node (node (node (lf 11208351879) (lf 950352989393338382) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412517) (lf 90163711967268) (lf 64324987412517) (lf 64324987412517)) (lf 1990885) (lf 1008913528579162128)) (node (node (lf 7600770206283894702214) (lf 134154579509296) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 140200551866527) (lf 1044949469739221040) (lf 140200551866527) (lf 140200551866527)) (lf 893005) (lf 1144037463741677664)) (node (node (lf 118757524684936) (lf 1062937482385784844) (lf 118757524684936) (lf 118757524684936)) (lf 59928820162629) (lf 2007273) (lf 12482723868)) (node (node (lf 57727112241189) (lf 127550328537108) (lf 57727112241189) (lf 57727112241189)) (lf 134154915848402) (lf 3490079) (lf 123157382692916))) (node (node (node (lf 110510650499207) (lf 14966587440) (lf 110510650499207) (lf 110510650499207)) (node (lf 34638307680295) (lf 9003074047650059616292) (lf 34638307680295) (lf 34638307680295)) (lf 7315693605) (lf 107215269134364)) (node (node (lf 79724190736521) (lf 129756533588076) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115624304800) (lf 114361826410552) (lf 106115624304800) (lf 106115624304800)) (lf 139654017630414) (lf 8265006115321614434320)) (node (node (lf 105014166282383) (lf 1062926485121531916) (lf 105014166282383) (lf 105014166282383)) (lf 1062963875027648652) (lf 16980599021) (lf 837769590141796380)) (node (node (lf 57728185999369) (lf 1071984262045827092) (lf 57728185999369) (lf 57728185999369)) (lf 2023623) (lf 3350935) (lf 116561923440716)))) (node (node (node (node (lf 1597579) (lf 9298023806540972556346) (lf 1597579) (lf 1597579)) (node (lf 7315218445) (lf 97867272699952) (lf 7315218445) (lf 7315218445)) (lf 1826971) (lf 3490145)) (node (node (lf 11476770955) (lf 1071972720797663268) (lf 11476770955) (lf 11476770955)) (node (lf 138001394393267) (lf 1044938479052324906) (lf 138001394393267) (lf 138001394393267)) (lf 15638257831) (lf 13087801408)) (node (node (lf 83417800140907063963435012) (lf 8560036922513145774088) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15503843527) (lf 1062977068025610344) (lf 15503843527) (lf 15503843527)) (lf 16846315699) (lf 123155503644696)) (node (node (lf 1351843) (lf 936836692953399310) (lf 1351843) (lf 1351843)) (lf 6510223437) (lf 2089185) (lf 1144026463994478620))) (node (node (node (lf 11074117765) (lf 1044951121154342920) (lf 11074117765) (lf 11074117765)) (node (lf 133602945179827) (lf 130854501482606) (lf 133602945179827) (lf 133602945179827)) (lf 1843423) (lf 3219847)) (node (node (lf 918813498284261508) (lf 1044951123436044330) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564735) (lf 134148203675696) (lf 1564735) (lf 1564735)) (lf 16040960235) (lf 1144021520219095098)) (node (node (lf 12282159239) (lf 846754804666581004) (lf 12282159239) (lf 12282159239)) (lf 8560262142083443769540) (lf 139104664330421) (lf 954849988058529820)) (node (node (lf 10847144904496058220550) (lf 134151156957204) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1008921229322190992) (lf 3162383) (lf 9297978755151535980574))) (node (node (node (lf 7305658333200028598407) (lf 14161281044) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864341) (lf 1098968476816900132) (lf 64325255864341) (lf 64325255864341)) (lf 1990887) (lf 878301993096364056)) (node (node (lf 9346855575561) (lf 14161510456) (lf 9346855575561) (lf 9346855575561)) (node (lf 1144019871287689374) (lf 1071984262045827120) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1135037413930598604) (lf 9663905808)) (node (node (lf 10671579275) (lf 8707601870102859120652) (lf 10671579275) (lf 10671579275)) (lf 130306155323595) (lf 17114833147) (lf 13825064988)) (node (node (lf 31338833174537) (lf 103366038798356) (lf 31338833174537) (lf 31338833174537)) (lf 974919) (lf 3260709) (lf 123157516910646))) (node (node (node (lf 84122371432581) (lf 14161510560) (lf 84122371432581) (lf 84122371432581)) (node (lf 1107986125593821334) (lf 1044926379994775590) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15906709733) (lf 138549404860444)) (node (node (lf 114909770817679) (lf 1062972120357503038) (lf 114909770817679) (lf 114909770817679)) (node (lf 1663171) (lf 134153036005432) (lf 1663171) (lf 1663171)) (lf 7449976881) (lf 819738698689249304)) (node (node (lf 8191210140627843104910) (lf 8707664920497642422284) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12322920481182758518798) (lf 16980484285) (lf 1144014369366392860)) (node (node (lf 128104447385737) (lf 90170691289124) (lf 128104447385737) (lf 128104447385737)) (lf 5973385241) (lf 3506497) (lf 123159127523406))))))
set_option maxRecDepth 524288 in
private def p17181 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfdc2ae4b5986960e225a4c35f085918fe276837a8c7b12e41a1463b807a0f52319c05307f916ae12985aa8c5711145a4462983462e6a30dc1a316d108de0ce82368c33078c5ac41bb833206ea11cc19d047106fe0cc81be837b06640de420983360822180c2f906010c0e17c8302860b0be418241a9832e06a2302c63f0c09171e31f85c68bbb18fc2ee45c38c66170a30bc63b0c2d17de2fb86288c1717dc30545c18c3617022ddc61b0b7517d631585f48b9318ac2e445bf8c7a16fa1f1c61907c5185e30b83e2981f12540e0c1990381303600d824887a710241e94bdd887e2f720a9c41702a52e0601a8b809723068c5c84b7583422dd25d4c1a317512d9e0d28b6696c3099c5b04c0b89462d3a48dc1a51235084e0d18212836f067c0db41b5833e06d2188c2fb062114861e38520967b068c59e41178792045a0d8c19f036106ce0cf81b2835f067c0d741cb8342072a0e6c1a10399082e0d1820a889b10fc22641c9834207220e3c1a1038d0f561e183d4861b0bec186430f85f60c3a1c4c44107110c9617e8324841b068c106421183460842107c1a3041d0e2e220838a870f11041c3438d88820e321c7c441071d165e221859684930694124424b834a092a123c1a5048d09160d28244830311140c0417b888a05ea0bec44502f905fe222817e8c5f103c3174be785aa2f9a5d0c1a317412d8e0d18b629677111459d4183888a060a604c31b07f9301e1a58372980b0edc1a04c0384be09845324621888a1882600c3cf11ad18be21f83b508991836289862f0c192ffe24284ba976704d40ab40cf819e034c0114b3782622cda5d6c43f030e2eb2598c19f16610b9e5d982e68ac7158c2b0846a97fb0eb41b746438856160a0a9c131030a021c0a946418c8619042c44bfb859e150c2c44bf1881a2fc25fcc0bb00452fde2fc82ea97eb18b42894bf3862e0cc2317c63b0c5d16b60c58b5487af102c1eb42ed850e0bb2004c0090c3616b25f8c53f17ad2d7e0d18b5e96db11fc23546038786180a308c165069e10b21eec6430c2105360d18b6c829305341ee814897df052c5f6c5cf0bf50f5e1e183d687a70f0c1e94bab87862eaa5f5c041017918c631986308bdf0f0c29f85ee87af14d41eb4be387fe2f8a5f4c131030a0552176c23105d913de53f81f709ed2f9e222813d02c2060a13dc34b085909e613c83fb04f52cfe59f816a978311145e0407f97660baa039c07f00e6008a301c40d07ad1806301860097cb191c309c6330c252f8e08d814a8c930b4c3244b37888a0b5c59b4be1878e10b25efcb2f00452cc624281b08c93192459845d98c0617625eec3b90899173e31d85ce978715242a2846a8c9319245e145d38ba605aa5dec2c9177a2f125d9cbb30c812f6e2fc82e68bff15a42b3846a87b30f0c1ec45d78bae17fc1754bd9888615ac16b859697af0f0c1eb43d3860e0f4a5eac3ad06960dc25e9c47f09c12f461e183d2974712fc5d14bb982522ee211ac23515d12f3e20c8154979b10645db462182be033c0bd461f8c3e17fe31085fe9797190c3204bc98a9604f45e3c23b04f92f162a182c90b112f0e2a182d30b112f0616a813d166d2efe2c48bbd8c82190c2fc82e897770c641a34bb9858605aa5dbc13502a92ed61638b350ba70ba42e98bb38c8617e25d8c135175f153c13e4bad82622cda1a9c16506a610b2274c43f09d12eae18383d49753027c5af4ba780d617962f2863d0b6913c626584f0894b15242524ba5813e02f25d1c47f09c52e86262809f04212e4e13a849717250316054842c8183030400680c4973f10541fe4b9d8832055a5b4c4a309962da40e64b9b898a08325ccc4190a8e15725cbc17705b52e562a58415097215725c9c19703a606f25c8c0a5041d182630d8608971f0d942164b8d86360d1a5c5c31d004518e617c83cf0605129625283fc8b6316c431c4b89897e13825c3c16502c6008a5c2c46309e12e0e24584e086270bec1b6831297030be423c83cf060917be20483d686c70d8c21645d18c7a17ba2d9c5b30ba12dfe21383728b5f16bc31b4b7d85f60c4a5bdc05d07f92de630386358c5618d22d5c5190c0e16ac31a852696ef067c01f81ae96eb015c0e44b61833e2d82250c63d0bc90e1617e8059070a12841924b738b2a13c25b8c4c1098610b25b7c557040917b631f85ec96db13141074237822208da5b5c2fb0086124418745cb85f6010c248831087b3102c1ec45af8b5e172a2f8c5e70c7e17c25b4c015041d2d9e28e824896cb067c021849103652d8e26780ab04212d86247851d0492003c0db4b5f8996083a274c40708991396272845509d12d760cd804b037d2d6e32185d296b3012424a81be96af02ac21644f9897e13e2307c6330c1d2d5621f840f077611325a9c43f0786101c1fe4b51887e0eac1a58388969f132c2794b4d899213ba5a5c56f0ada11aa5a4cb3b03060d260af802286870d241f4834289931324263842c968f105c0ab4b4588820c641a583a907112d0e2b28582923715ac28f824889ef246c49181e11255084e265821289eb13dc22e84f4968310640ac4b3f8b1219262eb86210c91056e267842c82a3056c1f58150967b0a840548210967704dc0ae81829673136c26e846a966f05840be4b35858e2cc2599c50109fa2c7a598c12d02d52cbe04e80a10859) (q (ReplayFast.packedGroup 6 0x137a05fc09f017d335e190838e86a30c641a84cd587160e3c18c83c096af110c2b58b57055d2eee20783af17752bde57b8a3299a708ac1774cd19456112c56c4ccf9446112c5624ccb88962c6a57bc44b15ed311e1088455036d2f9617e83c507f9045e120811694a7294c5f28223042a2aa25f2cae3043a2a42553c97b079e250a546ca8d044a085c5534a8d95a6087c5464117825e045a33dc3ef078e092413f467995862b341e789d480e319e433d802280df01bc000807086fb13b42c68be506f91a3e09a8c468d1b1a34347802298570ec4615477f858a0b043bf43b3876611341f483eb071210a40bd4ca584be329263ac21518e932c62218cb0992b027c64a4c39827a30e2626c40707a905b62eb816c97570e341c5832117550e561ca8c4c999305842228565085905660b0817a80e7061409881590c4201ca658c3c505fa10642a383fc87f70fec2ae4b2985f60bfc1dc836e8ae315c42164b27964e2b5c27f8b28995313b435442d185a216241f0816a854b0a9421649b793062a5c1118a889307085410e8aba92e3153c4db496592e2260c10c89649887102c1ea4c1f88320f1417e854b136f04d41fe49b1936e095c4d8435181a20d441c448eb8742307a44cc4b11885131e24e84c708d5144611784d50a21211e4658cc9116d0c4e020848906251f8e46587e311321f8c4708215194e1ec445b47e38fc622044238ca890a30d9c5b547e390a21f8c0d94851891e121442847e3807632a444046198016003406d42e58c32220417282e3087e0fd422283e70fc6040465847b1813e053230cc8eb0f6106660cc8618811b01440464cc9842a2262008c01101851f8e17187e2994f23e446582231131220e01f8c8c8f630b941718ca70f620b8c21f84450322220a65bc09f0415220e65b88829957121401f81b2994f10fc1fa844507ce33240aa48ff8afe16a2475c2e3088610fc15a85a8838f127c0e3487784d21572423c43f088a23fc0c942e585ca0b8c43b8846919b12144664877888610fc2228ccb0b51211e43b82e3108e238424587e3087e1114654803b11fe06ca470c84f1132088446548cd83fe212a428c3f307ce1572425c03b0365211e1718caa85cb2334428884b05ca211a466c8cd11c223ac15a87b091d70b8c65348cd85c623ac4668ca691ff02140c848cd919a15fc11288fe999b17842dd80668b6f171c2db487d88ba138a43bc87705c6110c222887d11020b944418ca719970ad416f4cc9832604040ab41cb893e072a3f3c4ed10011f6e276875e8f730b2c16987da8f63110c22287b90fce0b2c3d847b98886111416182c50f71331e02881c8998b0144661c49f03913306023806a997f037c0238066859b150c16648e191c2232a3f1c43f088a064a3d9c7e30f660b443fa4cbd85be09f265dc049037d32e602884a3039132de221844505bd32d602481c099571074221843f195616a2470c2e511c1125e02581bf892e06fa659c04b092a06fa658c157032132be276858a995b14ec3014cab8a6e160a654c43f088a06441fa83e702ad17ae2fb85ea994f110c21f85a8994b096c53a4ca386722daa650c02706562e040358c9f8c1616f264ec41303162f72323c40b0a6a2f4219dc33b090600f4188439d89da0e742a18646993725cc52c8227159132662628c978916138a64ac03f0185324e080810706e1324654f8a71042a2b1a647ca71131a08845634c8d891606ca645c48f03613226537898b04422b12529ca5314ee086452f4c87899608320becb2f02fa02f2642c48b0361320e02183d49903118423284f298ff101c5eb413b967604ec0c1862b08520c841c4413b87f204ec1c48bab86a2008a1a4c409175505f602083d4819f05f4067817d030205fc09d83488103020403a802298fb00fc6374c7b8136036263cc42706dd05f60ae813702f930660ae8c1898470574216463f8276308a1cec39d062e18fa639cc7318f631e45454c7b842a08844b34c79843625ca639ca5918e6293a63bc21504462a8263ac21d159131ce10b895c98e3123c0db4335867a0cd41fe4c6f891606da170c44508860b820a5c12b029531b6006820e927b24f448480eb1335318e631833e97c7173c5f14c6b801a023a634c03f0179319e2628b8298cb027c1074c63807a2df2630c49d090211aa62fc4cf0156083a62ec03f036d12de25984b708d5191625f846a864b0c941fe42cd825a0b3230bc5430c2e191262dc09b017931662b5859698af0c641c34c5580f204cc5ce4c538a8a1482628c041061912362468310989f03240b64c4d862e0dea625c31109120dca624c08502a1311e0428158988b0fa41fc8156988712d42354c4189222df261fc13102b130f6276837c86ff2f2c1ee84ed0b0e0f7c1bf4c3b897e138a61cc2d902f9191e30986470b190c3e020830e986f0b6413e4c35884e0dd22d9c5b317c530ce2b1842c97d70dbc2a6c09b17d508fe2a6823f0a4130c615f8c2f82c2060a2d9c5b30c9508f609c823c985b02945af4c2b86320e22614c03d0619309e24384e0984b0d342164c23826e008a610c17b02c20b7260fc4d30a212da620a84b916d20d1211ec23d022d3076246830e98370d2c1c34b3f862e0dfa166c2cd167d306609b8116982f120c1874c1588122f5a609c09f018530460218491036d2e6e25c834716d3) (ReplayFast.packedGroup 6 0x1c566b089fd008612440db824d16ca073c0a88327009226cc013814500da16d43058a1104c62852305c111193d16c613489b3143a18e41348a1d079e098c50885ab142505466b4890d1ac227f42688957141e253c2d88cab16ca286450b832d03ea26cc5098151028a1c522e6c4850a1228622d8cd6113fa13444ab894f007e28545e08a1d08e635a448689b3004e182c50b8b6b19fa0f2c68a824d04c6284450981110a32051409085b10b99182e01381cf1ac227f42688957129e00fc50a8bc1143a11cc1e78d6b0c1616f450981450b562664508832d04c628646b6c48518b935ae0138d6113fa13444ab894f007e28545e08a1d08e618e45c0832d09b2286424281b71426093413181450a5228426b4cd6113fa359e4668d65943214245074d6381ee316a6b0c223043a283a6afc01501792666036806f008e037462d89989a73123c62e8cd992ae253a63bc605182b135c18045eb8bd612b23ccc0c107a21e644aa8b7d842e28523cccc3d0afe13921e8c0c1187a283c4a8821b13fe122c51187990b0233641e84799891626d43cc8c6f04c6287c5108c7716fa30545b54c77945a26d451283d918ed1e665168c75008628941e786ef016202d43cc43d184d22f042a08d3907a2320a63bc3cf08f216ac37780b5170130f64ab80c1129d2f061348c7092af255c112821f141d255e50d82171455253e4a889570432253a5a0c0851681184e0c48bc08bab17543098c3c98eb010c1ec4bf78c7e0ff2168c2cb05a22fda5f4c53b1a1d0abe20c8be882ab04c40aa400782c215ac16b82ae8007001c0018273047211440e04bdf96c613140628210814f029c06c4bc992a2037c48740698c1616f40344971888625c2525c21f14951176229845c82c711ec0b142db826a04c416d412f825e2f7a5cfc2d517911a3e209818b0d1d12ee25d854b173d2cce63a8b33163213ec58d4c75963a2c842838b22949f293c63b8c751515293e52c8a730432293a601c15f02f52bfe4f18c0315fd35761428bb49a0f11ac5a585310486314a181c02708da0cb41e783031a0e12b26adc131030e0562475c4ed073623ac1efc62d07ba2f2c1bd83df0b0d35662a5827c9aaf04d413e4d55984a11aa6a9c3ab1a1905560c3841302a92f1e2a58bc6977b0a245de4d518516100c30f82e89a9f0b2c690cd2117ed336e66d83d917ae0db4204830e96f311e45bc4d4d89060c421abc35706560c0208fc007023d2de61e7863915d72de42954a0784aa09645034a758afe13822a8c135082e15422d8c5b10a4d298657589c514ea09645304aeb95d6277c12b89f095d7098412a8aea9a9704440904d498a3208e26a3c47b04c200cc0d44d4588e206a264fc273193d350e0e981a882970a240a542d385a60e722d7c15d02f50df61c9837c8a5304441e78519024216bc2944d0b8242342c1824d418222047a18dc31b068932d600b801b01b120ce21d843d10652d560c48b54993f12842e88cb508a208e2237c46f065a01bc64f8300836b00ec24281b49a7f14741224d3d808e009406f806a833311bc0cc83010c0a179a64dc0a50421257664d895c899b133410846418596175c17583e10c8134ee26284c1055d34e662185409a6f098c14d8d2d0492006c6234d3580a207e40494d3394ae299c0ee8a46993734cc64d8221131d34ce113822312e52576539895d19350c9625283249a6313341064c2187860f1c2a04181830e04c461081809a5f153c2cb43b381aa0eca0c0c131030e0602696c00f001a0a6c1088463049101fe164807f17890b1e163812d0bad2e462628b90861314e418443b383120eca0bec3c302f934ae25c83449a53099c693c51d0a810b465e58b5b05a113c625184f09a4b0b2c4034d2386360cfa320c6410bf134865e5858a9a3f123c2a04d1d850a2ef24aec22512b9346e26284e09a330a4c1404d17890e150268acc71061206da689c3c9078e091a688c2891769335e1a58cd69a0b0e8c6824d0f88162f5a30fc61f088d0d461d88350997b2c94552821915992d1e09a8cbc80f701ec5a34d0d86960e2a685c5c90c0d34261e483c7049509ee220827a86170c2c1ea4c3d819230f2683c6050c49337e1178cde98af0d2c1d48c5697c311ac5a58be09a0b0e644104bdf87e204cc5ef4d03965e030a680c02908ee06a20e1c1c300bd33fe3008cea99fb12441884cfb847e2ce42c14cf9885e1d82141c1a503420a0a67bc1db197533d62f9828c96b30eb45ac445d88ba1382679c46709c133c62688965043e0894544404d809a008a0b1c0290351045e0b181169897312c1b846f384661bca628c36918a11f3611887cc89d30ee4274430986120f62677c34b075a0dca676c22b05d52fb65f682ee99d708b417745d78bae05aa674c3ab0899339e1dd84e89813104c2264385870a0ff22a8c5511811318e09a8b8b81162d1a29ec53d0a6611aa0b7c3e102dd0ebe2078319075e0d024d7c2fd1715268e4d7844b13452eee1d78319081e318c5dd4ba7833201245d34ce5801217a2489c9130b69338e04483468ae311a423282ff0ae133860218c4099bf135c28a4cdd89ae08bc05a8976982f2d8c2164b05866e305a489c4a103750c7618e807d068909e651a89bb028a244a09cc279050204e41244b0195762c042818b0487cf0f9c2164cdb890e12241ec4cd988c6))) (q (q (ReplayFast.packedGroup 6 0x1a1417786b7136514663298411120a04b428c86ad05922f14325860119d914662c286530b46104448286a108ca118406c84ef0a321ae4294866a8a3308cc009801911d6195c317808f09da08cc1cd82fb1482245432d865f0cc60b24196851917e9196e03185290d61195e33286b30a530a2429446538822241409686530ca20364326859f177a1962176c15905da169c09686bd0cae0364330867712ae1b1408d869e8caf1954350839b030e19844ab86770d8a046c350846508c2167c22586cb09de13b44f942ed80e21b1c038867d0b421b5c0ac86570d42004c232801f08c202f405884ef045e13b44bc415980e2056432d86a482b301c434981590cce168c21c86a682b305640c4866682b31a942c2841117ba241435981590592192c3008bbd0cca0bb43454669882219a235bcbe30bf51a4e349890f0d511aae0f981ed122d0366098801f003203620acc6cf178a1aca06cc0d902b11a7e350890f190232a44de458789da150c2c3469b89da0e52349c12d0d351a461648cae8d1b12ac5f9466f823219bc3554689937a19ce22589f289d30624274466f85f6046c4a786d28ccf01c433e843d086e1b42096c667025a19bc038867d0b4a10f436a466f85f61b1c33786c90c8e10bc362466f88621b1a334c18917b9199e096865b8b4e1a7a2b8c43b0d090b964ab86c48583167c365412d8cde0b94160812d0b4619aa096c12d05820b9421f8c1f0b461ae2234c18b18910b0617282c10ae610fc14883c50042007c0b38570825b0b04096868885cb19bc038866908320b0434482e3052211a41e2802105fa04b435b897105c904b6161812d045a175a160c0710cde196c16282c10d76151c33986690e2a197a32dc0710cde1a3433489570cb610dc33345718b3e15c2346c44500e219cc60f81550dae1adc5fd864b0c020bb4349852b19da195a295c1850a551a2e0c38c9d0a561a42344c0710d16168c0388019003e004c010868d0d16255c21a86888d470b1465742e5983e152c1728249168d01c62188433085e01c2339c131196119be4cd866f0d41185e095861717f519be33782c3177217643258673086e10f465789508ce719bc5dc85d90c960b0c65786848cdf19cc33786a3086e26cc21986d092a30bec36986470db11b4617d86d08d771b5c35d813d121919be35182fb0026008400f80190cde1a3432384370d111a8e21a86a30cde1a244ab84330d151a8e22289b3136a04f44a886a2936b26d421886b6936b2ef421886d6936710444ab89050da62ef435a499b85f626cc2cf899b00e210cc368c6d50c8e1b42038c2fb0026008400f801900e2191c340499b886e266a4d9c59f136526664cc84370ce526ce21886a4933710bc33e49998d460bec621495785f63132486c54b12191c56208871492a3102c2a58be4929f102c29d8bd0921f151c6408bd8921b10fc2088be4836b07fc0da49058a961c56222813d17c918d608280c082c709740b14627891e34a2312c2630536311a303c43b0fed175607089048b9b16c42d385cd087a1d8a2e6c5b10b4e169440445b18b4a16ae21884330ec914ae0988b408a5308cc164851917b5149e0e98ab889b30e6c26c45238a7631fa28ccbcb195d136616584838baa313a23acc8318e10c965bd832488e70f24611415b82b60aca1e8c1fd19890f2e1348c8a861f2a040f48a7a846b0edc1b94151858208d2037cd6102a2086403789fe86070da4582412189060c3a037c30302a2086451285cd02a2087c10c849100862d940db8bc1039e09341318951144228b44da8a1f08e61464088806f144e141c51481ff03f6243c5058145004e182c02485b50b8a01b40908327079633f2037c043092206dc1268b65039e0da45b58c4119460f4419383cb121e0374293814500de16ec31b4357828a009c036430382a208646b0830313fd01a6023802b08ea0cac1ab80e700d10c0e1818151043228a429185cd02a2087c10c84d1129e12140158475007e31745e0824d04c628844da8a2d143e05141e781110a52136468545238606054410c8523121e233451445239ac2148c0a8430382a208644da8d6102a20c0c291c21913fd0c0e1818329065a11d40a8821f043213442918d39145a0f3c4a8890f144e2884081825f187a0d545c086070c6a135429545238b9a054410c8269145a054410c8a210b9a098c1e7803506060ca4196847502a2087c10c84d112a2243c5138a1f020616ac61e835506090c0e2e68151043e08646b0830313fe254401f8b771782093451685b113690c0e0a88d61060600ac29145eb8bee12b2291c1cf08ea087c10c89ff121e07e438a8a0b092a17ac5ae43038b9a054410f82191ac20c0c228849513fe2544505803f03f22f04510890f145a148c12f89b48607073c2e68151043e08646b0862513fe254438a803f121e2f045168303136918960e7890d08ea05445ae89570c4a189c30285bb06020d540e78151043235844ff8a0b07a207e406e8cc1121d255e0e784750959243623a8c770bcd1c564ff8951133600ec6b145cd82a2086451145b1806a13545bc452388ea00ac60a86070c6a13542914151942a35844fe8715142e11d40a883270b6213444ab8a0f129e173462e4639806a18e22d8c5b1006a26ca38acd6113fa1c546b3890c8e2b284c6b089fd16ca1c5450481fb1ac9) (ReplayFast.packedGroup 6 0xf941f8815703e20fb445d834508b20cb41ad87231182097c00188c4828f048c000888d116a050e1f283ef10ed048e41b8001111a22d4433814507ca0fc40ab88af03e20f0c0918845028607ec38b814704d223141e78b651175051e0008b311119050e4528049004a22bc07581f1116a051403385b50286051c45882510c15051e1e383c907de0fc41248d19048d050e45781f1116a0004446824d04c6182c4584123800222342428837115e07c445a803f195606dc0fd824d04c6219c45288b1004e0514305804904e616d42f9806704560a32059c3c307da0f941a2834706d23382036c3270b9500de247855c805312740144001800222ca019c3c3006d00be196819880530f1c1e2847f0c89001625f84f2800321d445781e5000a000445283c3005e00a402880390202219c0198223018223041aa836b062622f445d847d035217843048301064e0ca404881fd117d00a601788af03ca00140148836806f0c9c196832f1176314445e402980520f0c11188c1062600dc45d88bd08fa0cac0d485e10c1216ec180806d06aa215c07c80c080db011c072806a806f0dac31a402f915e0884422400987de0f942ae400584b6219a001c581088100060dc800100060934127857103ae22d414988b08007074c1e1844f0bc216ec001847d08ee11c445d88c1117e0c4c19d8845106e00bc024847b00ce051443340038002000c13988b1078e09c41e4824b052622d2001c003108a113c2ed85d10942074c0028837009206ea002c1bd03761144002804b0472215c45881a50099000e227806d117600dc2f085df0b92176c2e884a10002074c0cb8483116a21d403082f90c120f1c1e482f110ce000c149830d049623141388b81079e07540598359024a048c0a18147000a0704607849b09320f8c307833105c9000e0dc83ef07e209fc45882730006044411b80090522012c5cb8856861b0f1c1e4829304ca09220eac3c317020f3c1ac86ef020e22f2036c06d108a125400083c3061a075441b833b067230a445f831106ce114c22a88c109f62dcc4614495807a120e41b81d590ce01240ea847b81d622ba186c06d108a00bc0e988bd061a00f441b8867009203b40ea430d917a21142f185f70bc216ec21083c308f622fc24a84ad064e312c186447b87860cec6a68837064e0124241406d8bc617dc2f085bb03a60f0c0208529117a11ec45f833b1a9a20dc1938029009201b4433452980820f0c1818369117e0c3424a8327095911ee1e183130a0e2302227c47b089d0006000847b88f611c44628557117d000600085e70bba0fbc1f881b9050215c4227cd430066219a000c3ef07e206e41408571117209d40e983c30a5217442ed8001181e070445f844f1a8600dc01488bb067620da000c1d3078600040248d431a8a20dc23e88bf067622ea2c5c04b037515c6126824f1a2622c2294c8b904ea074c0de88b5117209d40e984510a5222c411c8005037514a624a88bf11722e4c461827507de0fc40dc828103a60f1c1e481a50496091c13282b510ce23141768d471182178430481bb0786012c0248857106e0cec02688bb108a0d6c5c0404d80720f141e4809b00990f9e1f283e683ab0754014825b028a33346a14527959225cc10f8a8a8a3333c44b28217152d13de6788aba89bf137c1108225042e294226fc4df12be08544b544df8432088c4ac44d38442089444e4441890e30821c1c44107da0e0c21642a795fe32944e2825d13e10a9615382a4890703b4035446f8b52155c2c14465954e25d2230c03516f10666015819888b300ac237430f804a32fa0ebc3c903ad073623e81cc82c707ac0b142fb85a61892176c4bf17a50b9623c863885c300ec69a42d384c634b2160c433106507b61d08cde83c305945ab41d787e219ea0e6c037060905ae17081cd00b62dea0acc03918b5052e01c809f020602f2036c14500d904b6096814b09ee07cc0f8891e829704b448e8a7b03ea2a02096c12d0296076c0ee8930829704b449181e3157104b60ec81e103be24aa06cc12d01b234cc0ec81e114b504b6096830f03ca07b453f412d948e29140f98a4881b307440eb852680e3251c4a682531289007e0428b9c8033099c1ec401380e21a1c33380130032036416040198b0a004c33380710d42119400f84610032036427784ed025a035c32a80c90736268a096c411087e04b40a58c1f0b5a327435786c105a61b0a096c2fb05fe0bf41c88393072e1134361812d0d81052e27682e50cc219dc08d868881b3169c33340138296199c21f80d9183e0b8c03886a108ca007c22c80191336056406b86590b4603241cd86d900261b3c26f84d3135a112c4d040138cb219b4009801902d60ed4366808f00c6112c484416b831a267a0acc46508b215c43678b290b4613820a5c6a10596199c06c890d024e052c165816a829713b42ec864b0b1504b6649834081b3036434c412b8736120a06cc99b0d522cd42ec864b178901c603880d90d4902d605a899481b303640c3895708222414176815900e21a8423284610b3e13bc09684ed02961944377864d0c9e0b242a18289025616cc2c6414b89da061c1cd86730cba14a433a811b0d6904b64ab86590d761a14369866d046619bc1ff828917da052a06cc2ed02b201c409686530a3208cc2cf86bf0d76036433682890256)) (q (ReplayFast.packedGroup 6 0x2fe2238c3f9185d101621e8804870710cc3b04065880a019434640a78826061c61f405980b20fb42168383014d117e4e98abf04b22aaa1e2c3c514dd1166431889104b22282228c89310ca0964451444f8016005406144418aca0ac2206c217153d0f8e19681a8878b2a7410a8ac4870f280c1c0ca15042a288a1adc2fd05fe0e1c00943398aca34c200ecc6d0365004600e801086632b344c9821715490c3646588b7042e213a180c52706020c3410b898e861b2a84180c2250432259a131c263138509a61e1842c846f09a411b8a5685e3103413842d380de0b941698a2a85cb01bc50d42d3842a28120ebc4df03ad09c660882708587089454342ad939608944a042a3952225b41128aa8851b0a3410b821f13b10a364a182191295092612482d3036d09de28c84f684e311d45e84227822a059a0ebc1d704e2089c525427192b608744b04269936e293410c8a6884c7086c10c89c684bb006c00780bc849f0894463424988aa115c6068210848b123c62e4239843a276211bc9831511086e4e789cb04462702099c45f170901ee099807a841b090c2904203840607ac0f88a5a84072ae40f38a6683fb104422641e986962ff20f1c08916d1075e26f8a5d151e086c4bb41d5841e317c10681650859074e14a8b3d182d074610681e1041d07160e281d1156a093c52f41d184ba094c52a41c5957e295c12b8aaa8383019c2f28cba8377114c43e41a983c606a20d6c52d0a4106a60128ba682ef10dc3b14151882a0d0209ccc5b001631ea010c021087a04e2010c5a100421d6209cc55f004216843f940218abe00843ec80210b3e10c43eb4113958e2b142808aca8043157c2b582e3057605442b381a9034a091448d80210226151c2b385690ad6108c2218591037604e44f3825f04b62c3c5358559091e05da0d4c55f0ad60b8c15d81510b1e16440dd8b0d15d2094c58785571612140c5604177894a11aa0a8c42b02a206a461c81770abe15ac17182bb137206b408c856b0e220b0c38c41ad85c610ac0a881a9187205dc2af856b057606b41458a32837b047438541ad8e020b0c37c41a982ee05442a782bf0abe15ac17182bb0ace15a421581bd035a04f40c18283027209f40e2891b0042167c2ff8899032a06a407f858f166506f60de81ad85c605dc0d641bd8b3e0afc2158151027a060c0bb855f0ad60b8c15d8569032a326c07c8baf1236003c0d78c7282ef15ac2b382bf02a2153c0bb81350506157c17182bb0ad210ac21184430832307c0de897102722ec40ab81850306129448d846b03520704240858f196a0e0459941c18aba06d415341bd8ad6159c2a781350846110c20c859f0272055c0c984a5010a331a0bbcbcd02a3157c2b582e3057605dc2b38245037a0afc0a8843d0ea906f60bb856b0b3e10f4218878282ef05dc2af859f086620220ddc59115e906b62cf81908353122c24382a682ef157c3b2414382ee03fc0c9402d8b02309a001c02d042e000426981ad000611fc2628a74800700b40018221113e140c44d403380963392016c143005a000c01988fa828f089447b4143805a050a036c86f12060f3c480402d828e085c000824d078e01b40d48d3704d2233411283e507e2055c05681bb078621bc420890111ba240c473802d079e05146a587170b8a07ec30588aa835301b400188f7033b13fc47d406d842e000464c835518ce06e424f88cd028e000c1e1857f0af622a441d886d11f623f4075802519ee01242f385e90c0a16ec5c0806c828f051c0e881d9112a051c0ee81db03b220e446688e4828f051c0ce88ab000613fc456419d833a051c0e782170002131424581b3001a084463382b5115106760a3888b03ca229a0a3c2170002051c0d4849f09a6068c1e383c5033906a60a381a903ca07a447241a9913607cc44a41478352051c10b8001035206e40de8225108106f610b8001035206e40f8822511cd06ee21083c319c2172c19b83728373068c1e383c5098a122c23541a9893e06a40f881f511c906a624f81a9107e07cc41c41a9839e114c425419d898a2db206cc1dd1965000e06c800304422252036c06b00da23b206cc2170002068c26581bb000609341e3886b11ca036447188df1a6e09a461681b911b223a442d88a7022209dc0ee8cb30be2352206cc2170002000c0d488de8007085c00084cb03460fbc1f880d9034e089461681bb037a321c10782950546005404a886d11ee217447988db000600b40f9819d022222a413f804b196609cc34b8ce4837b085c00080d9084a108c0de826904ce0ab464341bd842e00040d184cb01b200240ddc3c7078a1274242846a83730fbc1f881b881b3085c00084cb03460fbc1f881ad037609b406c81b98c3609f40d4c295190d03660d4820301b208840dc41bb8536321a0dcc88b07de0fc4132889104fe09cc3e441ad8442225a0d4c3c7078a31820ccc4bf032f121c2bd84e08007134425f8002828f07e4663412382ee0642019c50311e5000e1e383c50342128c0e4846b035a09b4243889c800300044468003119a000444688b500660022059c3ef0ab900ce1e383c3091e09a42be8540800722cc41b88b5000222341f883e510ce055c0a28123117e051c0018845007e02cc0198bc10e46097c4624003828e00044468c11115e20dc0758147024622fc45a8867028a) (ReplayFast.packedGroup 6 0x5ea073c4a3158e2adc0fb8924812311a4073892480bb12140fd81b300162ecc0e5405b893e330c02e805a811b064451e40518076014404685510121134e0058d5e81bf134c06f456d935608644d24567813e31a2073c0e7158912962528a228a9f1bb401086de809f013c319412984e604a467a452f820228f2029c0530a5d152620584150b95060e098818282ff06540bf454783260d6a29cc7f1097700843b1405b80b612ea29ac53516260cbc499453586520cac49b40df81be25ca073c0e7134d0d462658b4f06a20842297c44517ed13ce31f818288d311a449a80e912151296252899c811b00ec046437d86fa1cd226fc03f00860dd226cc02500d5000e001884c89a7134c48380e11215134e07280eb127d13260788a38895b23f447683cf10d9129607289108947128c49b81f115f1128e0fa81f3125d12561118b1e88e30a9465b446981e203944d44457828a350221dc10514791016066837909e50ff619b8b6a87c307e465c43db893a07fc5ff42cf859e1dfc3c282c90eed0b3e3c0878f059e1de21e9c759058b1d5c162876687671d6411986de873b1f6c3b342e985d2202a1bec6df01921d7a190c4d509ae1e72131c45708c6138211cc02108760c8210dc2630436085411c435b80de28f21a4c22114050d1e6088c42866708944a942e989da1ffa173c2e70b4a0ba2173c32505cd0ba617483258b4e168c21e830a864310f4414429d89aa135c41440b7804202c405b86f4852f169c3eb427d852e0a7413e431f89da1fb2185c0210fe50c0e01087d485d300843f842c780820dba06fc92501be269a143c00d069e312a13dc35b1755083607c8c5a8253094409441598ada083207bc0f702b108c6241878a82af0104181412f87ea04ba094c1df0c15049e49e8bc901ca175208cc9af068d03561208c1880430354010812902320a1c163823104f610f429a854b026a2d4c20882e90f9a353c09387e703160c840ab42e9887a0b2c34786f31a9e05b427587e7018e31345d98c631aa618ec60e427b8a6a09ea0abcc4d02ae18ec1998090858f008406a8129050e10f4118853b0a6a0b1c165872105021f62163c535063d08c60948c7f01a9046606a8129004208c4143843d0b4632b408c4287887a168c3db423181aa0a1c11885a3087a0462143c0d50b460084118828701a90a26044863c850f0a1c26f8d1d0acd0a1e2cf843d0f8d08c606a8523025310dc06a8231004204a43da859f095a15c437741298f6a167c692822d0c82175c094873284630354010843705121ed42cf8287103619041fe82310dde11a43e74287858e0a1c32487d3046611a43774289886e0a243ee8d110e390a2601084370f690356174843701a90a06094828b0ba504663f08d5d0fb1008614485a30512055421b802105120a04185843d063e1c841be852302321f6218fc59f10190c2e21b840485030554202827b087a255c1e18411088a0a043908bbd0fc10a0e18f8b508503152c09e82d505060b045eb853916961294140427b8b3e10f440641a188220ed418383d30a5e155c691827a82330a2c08c81a0851310dc06a82888583058422282c085130a2421b82e907ae16642d942e988660b9e21e88088583152c173427b87860c245a58d54830315245e18b4b1849008621b82e30042161416084110b460ecc0c48181061609ec21e84f505760ba2185c43706160b02174c7e7147d060633481890766168c2c2861305d20c2c673843d03021cc4397872d0e4a0b241ce430b8cd2181a174c5a3177a184c21e87e0858310dc010849507ae0a262c2854e83432efc17483e107b62fba010c0210342167c21d87fa84f714ec5eb41a1886e09ec0d083d7100d09ee2cc81a180420b02009c3890025008633482af086e008406ac3d70901008606a854f09a610cc1928be90816151c010815d17ae2d9c0d0813d186d068617182bb09921f7c14489e280430c945f480210786151c222827b085a0d340d0813d05b234bc25184f28343111419283c317d20084216834f04f6102c2a383490616343c0d084710993046421e880e88e334fc17182bb1392277c3ef827313c50c9621b84808343004c22281a10c7e0c9206ac0d50a9d0ace5b884e081ab0b5c15980d508e21362159c2e3086e12042a38bd90ad6058422283c3085a132462f84f3000e0acc24e82bd04ca102c2ae45b3870620d21fec2330c81008e4cc802285cf0ff45f34285850a0b9a2d6c2e305921ee43d7458d8a96355a177c28b05dd15161458cea835b15942a282430359150e1d58c1a86fb0b143f2418188322f7417183b303022eb406382bf0ff20df42a187e086fb0df4400457183162f32093c2cb0bae049c5e745678f762ef4389454f85c616a2296c37901990a1e1438bb48a53061c59b42479676091a159c2d702c20aca293c3f1165d0d861b0842c8a432ea44ae426d834a067c136451991e223cc28388f689ef0e9407944df887a1efa26cc0d516b101961cb80648947128c14044d388661c7a256c233100e0b2c26c87fd1a9e05b427580c71aa6181a1fec05907f9128624187ee893704a42eb40cf9332033a24cc80709da1ff21dfccd5077d12562198802890f2bec1118a648907169c240c38310050f4620c855d02ae0f44140447d884e0dc201bc485006d11ee0428bb288ef151c2cb44758172)))) (q (q (q (ReplayFast.packedGroup 6 0xf441288324851f0a3c1e98ae704b22c1a124c07f04910f4e147825f04a22bca1e8cab112fe085c54943b384be26ea192c28d139d0a3e4fd89e104a6279209ec13d051d0b4e17a82d2863f097c52943098b4a1392181ca8d12d10b8e17180210ce10b8e171869c85e3068c0cf8c7285c70b8c17a81a3033e0b4c233845b0b4a1382171c2e308ce068c0cf845b09c2293a171c6950346067c527819f034a15ec53042d586061d4a168cc85035e00fc18042bd857a0b22166c82700421e6a165c5af0f9508ee11d8ad715ba13f456f423b8476141c2808ae0847708ec56c42c9964e14142858b2c857b140c2868b2a857710cc3a942b9890e2ada15bc95d174a293a15acb6507a90a662908a4e850b100c200870285031dd4219881084ff143451d426f88660b9a135c5070a162b1a02fc05f004509961128ac4848f075c4668b9c847f14dc0eb423b89f62b6a0e1c051199504ee0288af68027004c09d405d919a017209fc13f038508e65f882f083db01fc13541d780fe09ba0d0c07f0571061e03f87e283030fbc0c0416f80fe33ea0adc56f02b505b60288cce82ab056444c855c829f0d2c1d48b4517d6301a03fc051029e01fc15b8538829f01fc0a7802107ae33e20a7c07f056e03ca0a4c81700421df209ec5f50b7101fe02885ab101210f42d5807e816b10bc24140a7814e01442d440a7827a029c05a413d816a00842188764826b276456983cf15c504ae11487ca823b266444c40f388661d62064c531047d02d62d080510fe2168405a40b7933217fa05ac4310fe5029e02884ba80ff01443b1405997ce091a029c02708ad01462d1805100b202dc2d985c90cd21442028c0b50b3e168c2d382bb00b2008405b8051014e0184064807f025619fc34087410dd61dcc5f382330516031c66985fb0bfa173c2e1814901e604741d087a700a61e72095c0a70b4e014405b80590576032403f85c9082204ac02c407f8b66008403f84f70d0a1a0c21a87a90872014c3cf407f80421d0c03f82808193016401080b700a21c3437e86f90db61c3c1198285027a1bfa05ac5a30a4601642d98059086a02d2047c3b906ed014e208863b0786058421f8309034206042b88053011d02de2cf8059004201443b3816902dd01462d185a700a20af202cc5a7064a1d62028c059004201442d1876480b301440aa85a7056a167c2d380590b4620c440f87c5059a206205ac0210ec1014602885a70b3e17143fa40598b3e04d41684051995a01440c581fd0b4e327402c8299045a15cc19084e50722334202cc573047101462d38573014e10fc13280c90896061c0a7816d0a962f1c11d82bf052a09fc02c80c109ca014419083b3016a0bac6688d210bfa14042a7875d0c6207b2028c4e500420a7405b81d710a607e402840598b4e10f41d980590eb105b60c3844b0b4e15cc0b680c109ca10f427b80b58f0e02d4373416d82da10f421a82308193169c2098bb702aa104c2eb8ce9087a05b437380c90f1109962d380a70596053c1648265030e161416f42d184ca169c16f42658a96163413283d08593061c2d382c905a210f439d82cd0ef10b2e0aa85a708262edc164843505960b44166881485971f0c010873e85930b243e080210e710b261688649102503261ef862d1796174c2c380c90f790b0623a837680cb12ac3068064856b0ad43f9429f940e28c41308a0084fb0c7c3fa40a784fa168c2d380a70fe50a6621c878684fb029c21e85a70eb1029e2ec80a704fa00842cf876684fb19a464e816f80421bec39a822d0935029e2cf85c5014e176413e829900ff008403f82330dc63474370407f8b5a008403f85df1a420bac39b84eb0bf2354c5ad8bcb018e05bc2c4429984fa17642088bb30822008417183b30e6a0b2c2ed427d8baa029c27b813d882204ae171857305760b5409e8021086a1d841e18d59053e0b02053c59f0b8a17542cf85d9014e0f4c095816d845a008403f873705920b2c6a783ab069613ac1c580c702d904ae116823b00b3152c2088021087e1b7c39a82cb1a9e04ac2ed84eb0ebe04d42c685431aa609f414c805887a7167c2ec80a707a60b4601082d104661b9437182cd0db90b46010807f0e6e0b443bb45df804201fc69084ed0ef50f4e2cf85d9014e104401082e307a60ecc5d985db80420b8c0c68ce90fb63482053c0a7173e13da164c0210dc60b243bd44f780420b8c1d9802100fe1d52053c0a700420b8c1e986fb00420b8c1d986df19da34842fe84eb09da170c3af8c571aa613dc3ad45d98a2217522ebc439086a1fda288c4390ba10a0621c80210f3e1cf4140876a89370b2c24d428185960a021efc4ed07361442164c4ed07360f7c2884285978a0b2414244f7818e018c27b42c580420b122eac5a30b65174e1cd837e8ba300843ae40b58742135c05a45c980421cd22e2c0210ecd16ce01087648b5f00843a2453580421d6a17fc1690321038e29a80e285c31314245801c81d30b8408540e3963224d41968b1081c303a407080e285fb085c4c54137826e16ba009c2fd05fe004a074c0e9127d038e4d380e31589128e26284a30c5103a64b980e9131515c600a8c6a81c303bc07089a88aa3225c46482211099128e2b281d48007000c4644469929226241e78992838f07ec0e3405180a2331a0e3c48500b7016c0e341cb820a) (ReplayFast.packedGroup 6 0x7b20bdc487056100b603f817b0afa07bc3138d1f08c62f04006824507a200b40e941ef80fe0d1a0e9c20f064905ee0f7817b091e13440e983d100fe09141618c110b4a310c693417b978200ec1e58b6f1782003417d84d107960f440fd8b5f02f507a646988d50859074e0f782f500fe09140e981e883df15f405341e9860628d20f1c849049e239a0e9c07f1822160403f81cb84c6310c68b41bd82c206820dbc49d0a2106c62a58400835f317c1b94073854201ca0d6cb91021505ee0bd81ad15762ac412889d8835b06b40d7825113b613ec4eb41af957213ec55e41ad956613ec557417b82f613fc28489f715de0944581417b960205ec12889f50a0627e20bdcaed0a062bc2049c327012505e614f89b1137d056e101815b03de295a06ac02101a9056e0fa820282ab0e7c1d086f6827f100c010813e82a721c442f825510f1052603f813598ba115463240fb807600de01b81b6819f16642d940c996e2122427340c798220dd2039c15b03a901961dc80168063122c5c4401786ee0dc4245834d09c1003e2e680fb0b46032407d80170086191c01f8bd5001e067c039803100fe15fc13783770722055411680650f461e5409a870b0ee20c5c145837b19fe1852032c26f019e188c30081ad00ca1c0c177876880cb09bc30e862307ba18041ca84ed02f500c613780fb002e010c3238155029212a407d8017008600fc5ea8647019204fc0cf800f00e608b40bc803100ca14dc0a9861d07ba2f2c06383eb07f5031e063842f0f25031e255874d0ea213b459f86a3195e031c618874880e710640394065835e2f54032842f0e1106be3b484ab0e8d019603286230c021512018c043007e2f5409f852b035610bc3b7870900620bba0d6c70705de1db20bdc28105de1c3a0bcc0fb002e010c323814901921e943ca84ab0e9e14ac0d5870b037a1dc414589e2829303ec00b8043007e2f5432380c9029204fc0bc817b045a1e320bdc22d085e03520bcc0fb0c8e2f54289813502f213b421787a082f310bc3d44149827e18b45e581790f1a1eb43d186a306fe1a443c180c717ce05220bcc62d07ba10bc3d487a10d361e4a0a9c1ab055e0194384842f0e15019609f80cf027e1e8c3ca874f026a019209fc13f0f460e5c3ca413f87460e643c840c981f6005c0218647007e2f5401d800f0016067c1db8b5502a61614160834309a2122c25484af0972054422d81b1062a06b4064817902aa0b3c116813e82f3008421980d5103a1cac417814907fe185a09fc15505d617f4318850f0a2a04d421783990f4104d63d684ed0f45005e07d8017076e105409a8537027e2d940448b9a827f0edc09a8537033e04fc0f18c8c826b304414481ae81f719a42d440cf850a111a018c2850c3d005e15e80cf0c8e067c00b81e9027e06dc0d78c7108a6115424284ef006215e407d834f01720dd207dc0310a5604fc26380fb06ea0ddc2108429026a03fc1078cd882df0a8c571821f12f504d61c8826f088a13cc15f81d302aa08b409a876f0f4a35443844135855a04d20aac0d5085e1e3207dc1a102c208ec07d81ca827f01fc29b80318b06190c63c8c3501f6041405c84c702f5005e15e80cf0c8e067c245843509b615ec2bb8c6f036613dc022801706ca0d3c1af803100460204069810a8063067c637848b0366136c27b8045002e0d94214857306aa00c41208c5f088100c66378b63049a0cc41e78031045a03561188433105900c6561847915d60c145c080311285005e2228017085a057c0ae8022808b0f941e38542802f093426d8573088a034c03a81ed01aa005c21683e702aa342200bc07501a6011400b8015039e03740b082110496145c0998cd7027e0d540b7836b02f104fe09f842f0a7105e60bc8499085e0ba20bccadb15ca276c4968ca115a905be19883cf0a4a126431b8609027e276c5c08ad4827f08b43f740d582de0c8c09f40cf833e06241dc844d019e0f941f483eb0c420b242458577036603541f38473199205e403a813f05b9035663783eb0c42067c067842902f6034c01180d5047a0b72164c189077211341f58051033e0ddc1b78c790b0610a4122826702f630640698474857b172c27483d70b5108ee11d82bd0a120b2222bc4a708ad1626608836e8b0f2b044c38217153115be21987f088e71114239819f004611d42b74585884e00fc2b7c04306e1077e0ef8a7c8a7b2f4429e45639806008a2a1c11d09ee1572234c0011192085444b41bd837a1dc21e7c3310cf211a410b89cd079e2a6a29ec4830a6319e4234822513da2c541e78b248a472c6c53782231589148651e8a030446288a288c4cb08ad05564cc815489e726642794073933201ca0c0c999030111d64cc847489ef26645e1408193320202275c9990a79131e4cc863e825f266409744bb9332341a25bc99917c105be4cc816e893726642634495933230ca243c999170d11ae4cc84b688cf26642b14465933218aa22dc9991671115e4cc846a887b116c679443994e2125456342c193320b0221ac05111fd104e1fc83eb1809100e6828823072e20aa200c4190ab90f7e13780510b621d8a1e9c8cf180221a21e8c07f00a20cce15d87d686070ccc51042ad87a20a8c18183cf05590f4610c821f08c90b0e1e882c304a20ab2161c2c312c50f461468219043e09444b7432584ee)) (q (ReplayFast.packedGroup 6 0x2d6000887f1102029c0f784a318cd029e51e8a23044a255203ec18f06b5016605380590292336c24185a7016a05da02cc5a5014e05bc5b2815b029201645f48b950b95016600080a702b605bc5b2804306120d9c0d28b8304c6319c260830d05aa016408a824b02ca121c021854917d2172c03e84b9023105be0ad80a702920064000848318ce0f3a0adc0a7029231bc63a8c110002093c15041498a3a099c2bd83471a3d029e0008071014e31cc4ae80c9898a065a053c0c9014d04d6283850d1591029e0008521014e00041848a4f013e030c02080c10c6a01c42ab815a814f01c400080a7149e329c101809f02920aac1548135041d056e00084390a46169c08081f5040e0d0c197815b0e9610cc3e84135899604d20a4c001014e32dc527413586c2155c11d40a7814e2e840cc40a7814e01c42bd82f3000234ec613412d800207ba064c7b10331029e0cc807f8856107c21282a917bd01ce2b584cc80e3075c14b800187be0002037c03b18dd01b61f683c708ad01661b180c880a304b4165402d8b260e12000c0a700e215fc2be816f0afa15fc2d2806f00e200042bc802d007e0834028803f034201fc1718445037a2cbc6818c69058213ca028c5a500de15e403f82e300a2064c0c88101025e2e72000c00100e605e403f83c707ca06841e8805116ee00fc1068135043201b41498d1300b2064c23d8190826b0f4443488d704be231a039c00107a2294c10d8261113a0864447407180e60f442be857f034e01c403f813500e716942bf85790afa0f440d0829b038a0944111845908a201ca037c5a5034201bc2bf857d029205e60f183d08293087414d85790afa0f44124807280df16940d08579046e05e4037814910e221cc0394149846e0524037424990f6218412c8888843b01bc11b41a7853609220bcc237043a16942bf81a104aa15f40d3817907a1095614d82e484a3094412b8af304aa27ea12bc26104ae2782128ca77138e096453142378afe15f451a8a4307660f420fbc0f30fe105be1e881f7046d01c61478071044a094422f402d805a0f4413b829502dd07de18f821a80e30a8c038415b83ee056a129c523149e2574285850517522c8a128c25304be094455a425393ba094c4e8416f82de097c14689ca85470a8c4c0825113090a8e12f825912f90a5601683d1052a0a8c1468219058e265a151c02d052a0f441518941058f097c13b429587a2085c1128aa9139e097c54b4245805a09141804073852a0a6c039429d956e094c556421f833e068c52741df86d613920dcc29d00420c820cec95d056e0b1c060419b87360e9441041478aca1332088c5670a8d00be58f802f162903ee49281df156d02665618925158e00bc53e401d93d227ac1ac8948801301e40114003803a000c03f8c10800700242ab80090222000c00e83c319c210845b2809901f6159c2bd8372800700741e1811100060c4c28c40038012007424883c70786000c2a04111822200741e18ce106d2000a088cc110039002600e8009078e12445b284b301f606e40db819c81f70f0c000823106260b4a04cc3ed07ca0edc6714035909a051c464403383f632aa00ec01d059203ea00ec0fb003a099c03f82dd05ae0004167821f033e01340cd8883119a07e443688ed11e6236c42e88a9006a0be408880990066036216bc0fb05ae000a16ec01d07ca0fb42ab8344803b03ec00e82c980fe232200ec2cf01f601fc256801d0592041443f401d87861bbc16b80fb00fe0074118822b06121fba16bc01d19290b3e07d800380fe000a07dc3ef07ca03ec16e41e383c60b5c167884304be215216ec3e507da0b741a2418d83220eec0c642dd89722cc216bc1e310de097c48142cf89a208940f1886904be235a036c86f1206096446e401d833e0f0c1e483ed07ca0b241db83b5003a0b3c01f8c7d048a2ddc62e8485068a0c740458023013e00040368483032a054a036c06d04320f4a167c01d08420fb41f2837518de321401d8d2a803b0b241da83a9076e10841f683ef07ca01fc16b8375091600741a2884b05a6022c0fc80010372319c25382cf0b3a13d200ec07f09160b4c00081b9098a12cc00e42d780fe0b241db836b0ace08c20cec8f7033a232216ac00105a7213410b88c8859f065401d842102a60dd443f807f18dd0b261f683e50682233419f42c389061ca4010870885830b5c007415382a60b0463e807f10fd054e438887f07a20684053815310be0a6c130806f110e160444242c18ace01bc44242bd873e0e9c37442bb931a140c4c842b18dbe10cc37842af953a0bf456242a1879e120a0b3c4870146074c0b3429f98de16220fbc1f70d55066614f83df054231cc2bd84e506d60f140cc8557054a3242156cb710566138c2bb8b8e8543075c15042a58a02143456542a1847a0f7c153429f85a6293a14bc2a704790a2e2cb8c591a610a26045831084f301bc13c40c798be093c063418187ce06042ae405f87e20fb41e4805e817b02f404e8b2f050b15dc159420b98be0a94062cc5f1a620314105428181ba02f2136c36b0181093e0a6800d18dd08f616a82bb052d011611e8044848303741be405384a2014a0dbc1a3036d08f613682e283030fcc0c042318002232410fc21911ed080e44b88f7044623220fac939124a088c48c41ef94460d244aa41d3822a) (ReplayFast.packedGroup 6 0x2632150c00111e90a6e00088f28533000447742978002262214ac00115350a4e0008ac2851f000451b428d80022c4213fc00111d909de000858284eb000458b4273800223ea138c001163909ae0008aca84d3000449d426580022c82131c001132109860008afc84bf00044f74259800228fa12bc00114d90956000891884a700045324251800226e2127c00113a9092600088c8847f0004465423d800223c211bc00113d50896000883a843b000441e421b80022ab2101c001158d08060008a7c83df000452c41dd80022b120ecc0011505071e000898a8387000448341c1800225520dac001126906a60008a0c834b00044b9419d800224920bec001153905a60008a7882c70004490415d80022ada0adc001125d054e00089a6829f0b9c3d5413d844a004a09ac0010026273410c89d4822f000454a8219156d036e009800104ca262a029c0530b6e0d5a066c4d5002500d60008034819700045454095847e0252057c3c902ba0ab204bc001163102560008a4f000208f42bd82a6811b000451c407d8002019c1b58a4e80cf0004639405b858a1eca02cc0011405012e0008a32804b000443f4009822e0022009c013004a00041178ac8806f000401f8c2d149d00be0008a4e804b153c01780250096080401b804b800200bc0e7802500ce2a12012c001005e2b240128b230a0a056c58d81fb011900be000802502b60004564805b150a0254000802f12722b240128b230a0a2c6c081806712b900be00080cd1356012c5648025164601840ed8cbb0bd214142dd85c1163600bc08280590255016e00088f711f2127c0e4805b038e005422a820f149d00de000803680cf000406689ab00962b240128b23092e17a42dd85c10a0a056c58d8067195602bc017406780022c6c0ff843b005f000449c80cd135603744c78109012e0c3c00981c30196050417f4025800223dc47c8025150a00bc0e38001005e00945428ac9019a2c7c03e801307c224e409a810b0602302c1d883ad16d62c54196822d0fd100be0008298804b000451e8001005e127406689ab0096037406d8105131e0c0404b84cb004a16d42df8404804b000406d8105131e041c49c80251592076c06689ab009603740338afb028a27b206dc001005e127410f80cd01b6042c4ae8301036a0f6c24284cb09760d4206dc00101b62ea452740db80022b24080893903b600bc06689ab009603746b6824d15f608b44f68145004e036609e8066805f000451e8001163e00bc49c8ac9020e036a017c001159203344d580d90bd217042dd81dd009603740308a3d026a263c085895d012e34f41f1830f01960c9c58a814102d22dac1dc802e826b000408280db8a1a2c6a066c001019a04d202ac1db00920702016c0a501b613d402a802c826b000403e80f906022c6c5648505185a2c8a066c0ff147902be0838a3c812b076457d408d8876257203ec001147900de297895c805f000404680138b42000402c801300fa00bc2788301149e18d458d813500662c7a017c00100fa004c5648229045e01641798b0b15f62a1413a802f018218d407c8101163626ac49c81350096162c58f85e70bd217742e0803714e6058c2ab8b24806f00fc06180950a5a13d2017c00115f601641798b0b04ea01f400985a7159208a4117898f0602257401b8c2d099600bc4d580af0096162c2f485c1019a0de41c984ef1636127408383bd163e24e419381a880fb00040098ac900b22c8c0ad8505163618d44ae83fd0002156c2ab853c802700040098037159201641798b0b06aa263c180895d005e2c8c2828b1b075a169c2d882e8805f00045648229045e2bec61684f1099626ac5428097009609d42c585e90b8203341bc84ef093a2c7c2868b1b020e24e41028b65005d00de0008ac9045e169c15840138002169c564822f00b2004c5918505006d004e00085a7159208bc02c8013163e143401bcb1b020a0ac2009c4f500260da40008b150ab6155c5928bd1079a120a009c0010b4e2b24000834b00b20bcc1b78041002603e461583891a9a0fa41fb8be9006e094a009c00106960dbc020821f029e067462d8d4d0ace35b40098cad00f902c62cf817d0162064c0a9856b088606920bec0b1032605f400081150002029c63381ee814f000405340b1816210cc2948538834b2cbc63482030f6206920bec59b004215ba06ac00110fe000408a84a3014d02c62cf854f032a02c421b80d481630004058856b0886102c0be8954841b00046444207800209a41f3818704e2211a095c22d0255080e0c981a683c700042b689a683af000451d41c5800224420dec00106b5069e0008386834b00040c98520834300042904199800225720cbc001060105e65b18c1109be0dd404f8c4682ef06440078194817f0da402080be82df13ec5654129839e07ec466812881a7026c62d80d3004504a65568ab714fa2754094892482d709ac58c85091589056e5648b1f0a062c8a0a4c16b009e081208cc98d081a2b1a05ec2bb042e140c55140b5807e122c05e406b8002288a02cc0b50002016404f82f7041e133c440887f08e1016605a800106b60c2402c836d06d6288c1c08a03147228bc51b8883146601ac48881ff04fd01ae0e7800114721324015832b023228340248273122601aa08cc00103f609fa05ac001016a04564aa8b7d1445))) (q (q (ReplayFast.packedGroup 6 0x64200ec01d09c903ae15780c701be0cac05bc1c3042e058a00ec0431746007c15780b7003a05bc06381f70656037e14b82170529007605b80431746007c1578067064e037c168824d0bde155c15482f30fee098c00e8573055e1184282829281bf12e402140b7803e019c6088b6b0bde3382021c01f00ce0654608804316d633842f784e50087007c033848b05aa0bdc021805788560a12021c01f00ce046415780430062143400040438036043c0858195003e019c0e481731822010c17280b700ae15ec0b340b780ce03bc0ca401f803606b400f801b01be0d9c1db816f016e319c07584a305420a64196821c81d7089413f832d053502de00d80b705c60bfc16584c50582049a06fc4e519320bfa05bc3b90153168c272407f845203ea022c47f076e138a00fc01b1722042c08480b7098a2f4c2bb847f09c60ee4003835f05ca01fc10880a9045203542588045092a11141fa801f032101fe23f82e5098a138c0038bd30452035408e84b1008a314c664807f032212dc1fa801e816f13145e98577047e09240ea401b82f603b400d81eb038e079c06f80eb17220bdc08a80b70aee07945a440b782f6071c0f580ed01d6037c5c880670916045417280310596117405b814308ed03ae1c8844b02da03ac0e041eb82f6006c06f80ed032e0294053844b000e0744165814302f6037c0cb8c2d014a01cc23b41d1828e09da00dc01b02f63374159401b82f6037c00d817b038e07440f3c24901d60a9a0e8c17b01da122c0e3839101be326417b84e316e207443cc816d03cb05cc0a441d182f603ac0e08173089605220e3c22f0339063e0c7826b0a1209920d3c19d0602080a0aec13f014d03be1028b6481db03bc0ae81dd01da06920aec0f101d6071a077c19d036a03bc0e1412784160742084c109024e05ea09dc13b036a051411b41338266069a073c0e70a1613f413540e783ca077202cc15d00b2040406a8cab01cd079627f827082bb016406a810102b7056c0ae819d03d607ba0aec1f103ca09520adc15b04a6079c0ae405981aa01ac181888300b20794025430380d6004c18181c50206142c046430380d603540f8804a84470bbc111832b04ad0b4e07982d286030cb4149427585760bd42bb8b2e84370774101832905250496100826b037e179c2e38d41024a086c5b082d6826f04dc2b1426384ea0d6413142ff80ce0b0417184a285f30c640b742df881e05ba0aac15505f20e9c16f42d98e0a008416c42b38ba20aca095c5cd0255016e2e6805a8163173405841778b9a05da103c5cd040d04462e68110837317340dc42fd8b9a0c2a0cdc5cd033506362e6818c82ab17340aa42cd8b9a0b3213ec5cd04f9048e2e68122828717340a142d38b9a0b4a0c3c5cd030d064e2e68192832317340c842fb8b9a209217cc5cd104d0b7e2e686f485b7173441542d98b9a1c9a165c5cd0b510b0e2e682de856717343f5428b8b9a1c6a13dc19d04aa08540b1401b9722019a006c4c5041e2e44006801b04f509a65d4802e83ef067428282688393173460881c9030e0d8a0f0c5cd0fd907261e180030b95021e043816e8357146c28f81ec832b038c1a1816e830701ec01081950ec905fe2e6818302fd033e067807a81e703cc2e6859f0a7103ce06785cd01e506562e684310a7105ee2e6854e819f167c01087630862033a0b7c5350b9a1fa209fc5cd032903562e682ca818f07740ce832b052501ee2e681f680d300e401d819880a7093c0ae819d028a0a4c626805305ae0b0a029c24f02ba06740a2806b01f204140a981dd008e01a4195801318fa220c1268267039e04a410d802100a501462e687f28017173409f40078b9a01ec24780070366212c00580c7032e15ec22e855703920142063c07b000e2d94063857b0193317c1ba40c78b9a01ec247800703660034633855702562d7c101816f002501ee03380c90331001e2e6848f018e061c13381ab00f6065c2bd8c27006216a42b485530aae156423b800701a903162e680c4829317340c9811481ab17342d4819708ba0b5417282b301aa0b6460c815f0292008a06ac1150b9a06440c982db003d001e2e682e5000e05ec62a80c58322045203dc5cd018e061c03d85a918ce154c01a820b018a07845af828a80f7173462f80c7030e14ec0d582e50af615d401a842d018a0584243807b01a9072e2e68758818f304406381970af6072a141c3bd01fe0e3a0c7c4ff09f6080a099c8830379044e0cf803109ea04cc141845a80f70dd4246823500f6063a000c0010225038e00080e282d700040b540bd800202f2094c001025105be000816e822b000408a41118002044216ac00105a90a76000829c8233000408c421f8002087a152c00105490abe00082ae8133000404c40fb800203ea00ec00100390bde000830c846300041184091800202420fac00103e905ee000817a85eb000423442f380020f3a178c0010b0d0bbe000852285d3000429842e7800210e2168c00105a10b9600082f08573000415c42b780020ada070c00101c10b8e000855081cf000407340df8002037a16ec00109490b5e000867883a300040e842d3800211ba167c0010789001e0008006859300045a142c7800232f20f0c00103c10b0600088e08577000442342b18002323a155c00119210aa60008330854f000442642a38002) (ReplayFast.packedGroup 6 0xfe0808010806f040c008403581b6041c022403385fa1d92016c18b02f500ae251805b05860bc2014c3a107361e5a004c0830011009e567832d15ad00963af802103c1007e01284a2803b027c016401b873a008413e40198846107402b40118036006400e804106da122418980110186304c04e80a109ca06ec2338206803b009c00c801b006e00740cf803f18fa122c0c38049020a065401482ad0856340c0158185003d00ae00c8027003601240828195003a067c0148c7d030e00fc01b848b055a10ac681809d085200cc07c805901ba06440a0812f006a0e2c5c5816f0016031c0da828d04e207640158054806b067c018849d0069012600c801b003a31f40c3848b007e067c013805900920714147802500d60ab4215809d1a060dac0ca808d065614140b78259096600d40184049815e034c086836b03be113c06185770a4e04da00ec01900361ec400e4029849208f4014850504e5007604a801c80870b6c01087a2803b009c00d80590032077c0ca863d096a05bc68d801c806f009c00c801b006e010c0ca847f0b46346c00e816f09720162021c0190086006a01bc019003600dc021c5a303bd00de00d8019110606542588411003606540198c4d0032122c63e803f033e10fc013844d01f2062c0c480a90172017c1568053045a00d45c4828b0396128409d811b0a0a097a01ac57b08b607b41218226803b031c13d82cf003a0cac10a8256804f006c0bd80270122065400c847f006a08bc11f824900d60ab40b98192806b006c013819509a6006423f817b0122026c21f8073018e0924035816f075e0ab40b980d6804f0064136801a8033006400d8043007e00d462d401980f6014400d8043004e012400c8033034e05bc01b803502f6004c16e805d07520ed46348111027e0274597817f082e164418d8b4d031d017601a80c10035014601b803500360da40604049808600d400d85670461009e01a817b045e08fa00cc01b008600fc01b803502f60304634856718b60d541b48b2f00ba32ac25c8013003600dc1b48051006a05ec0f180e500860d5402e8d6d049a32ac0b78063004e0084094826700320b5c25040278026014403d82010092032c25e8135004e010c01b821f0036055c6b6848501f601940d5824d093609ac0df81250bce0a442e385ed023e082203dc03500e708bc0bd405d845e0262021c03502f608bc017801b175209ac009804309f60b9a021c15b006e006c01a80c103ea00bc1278355002607bc05f82930572096c68085e10c1207342ab82d6806f00d40bd801b0122010c0608c5b006e315c09c40478836061c14f4043803600d40bd8091013605bc0218c6905dd010e01a804302f6006c048809b01e231a40fa404382f6024400d854d018d00d6009801b008a01cc073816b008e02ec01a8d4d17d235b41344035802601140b5807302de00d4021404780e605bc02280130036011c02e8b6b0a16031a039c0450026006c02c84b902d501960098051026a051408b405d802607741778219192a05f2028c19d0432058a023c16f003607d41778043065e04841734045808a004c0c7801b020a2ea40de404580360114082801309ae011c028801b02ae02e41db83b9006a00bc01682d280a30b64061809f04f1011e00d803f0341011600d810518920162021c1f50026088c0634035803600d4082806b090a006c6b6801309fe010c08b8261013e06dc10985570aaa0562021c01b006a010c0828045028a0942022c013045a086400d8d6d049a01640fd80350086073c06e8045052a05a4015804901b10116009822d09aa006c04f80510aae0742021c01b020a071201ac16f0026031c01a850b036900d600d816f0026031c10c801d1752039a016c073028e0b2a00ec295065605f200dc01b003a00b400984d5006a30d4003827707b2053c00e802d05d20e0a01ac01d0026135c159401b805a0074009801b011e168c0dc402d803a004c0cc819700362d94016803507620cdc0c78c0b040900d600e81970026006c0858c2d01cd00b600e81991822061c01a81970026006c5b585cb19de010c1dc840709d2042c01680e6808700740cc8b6b0b96001c30180a7003f03cc0bb401d803e019c00e804510a201140b7801f008604640d380df065a02da022c045003e007400d83b709ca15ec154857300ce122c61d83270086046406e80bd034a06740a9826b008e124c02e82d116ca09341498461049d017623681cf09b217ac2de4045803e0074032801a80870074021801f00ce006c17b804505aa2dc425c8555066a01940848171067a063406a805d00fd010e00e801f0036010c032c0ff0229010e2ad801b003e0424021806709160b5417b8189030a03cc0bb84e316e201ec0b08175058a0bc2021c01f00ce019402182d116ca0ad429b82f30b32201c3da84a102561902021c109003a007c03380650916006c258859901d6010c27184c30b460a0c62281908087007c00e801b07720d9c00383d5008503ae25f84ef075a30ea032c01d003e006c27283b906ce001c1ec804385e6120200ec01f00ce0074608804317d2172a021c01d003e010c03384b916c9007600f8043003a006c087810b00ce03ac076816f05da11f403282cb02a211dc622812281db006c00e801f01d605bc02185a3021e104c25c857b00ce0b442cc8247001e)) (q (ReplayFast.packedGroup 6 0x84008800100fe23340068066804302240104023835e065a009c0030595001600780130002003c0098023007e001401884bf00f6019c032820e8047003c1bb8199032e08ec5b28c2d0121004e001803309aa004c23f805b003d003e011800f00ba0042010c02103b9003e00780230119003e007802380d20042007c00f01ee0042007c3970746000c01984d5001e004c01b8d0d03fa010a007c003001e0db4015400f8042086c0074021845a021a007c00f00460042007c07302560354005804506da009c035806901ee008403a8137001e012a044c39701110156106805506520ac2048c0230011006e00d84f504d5022e037808704660e440b6400181160004286850504c9023e5cc82ca80a31224028408b8002025c281827080570334019401d803a00aa042c26f010902261d18042810f09bc0e540858466072a03fc0e700250176011805c80970644025402587220e9403f839b0049020e245805a80d70fac1fc802a80bb0354025c04b038a020c0d481db00d5012e02e88cd0095013e02780928107012c041804b093e073c5ba804b021201740e78caa8107127c0e78cc680bb020c0e7805c8107012c0d08081898a014a025c06b009607cc0eb400f85be003c226407b869601ea016c02d00de302203fc2f9071901ee17c838880f303740c9407781ba04fa011c02302f50086010817a80eb021c0bd4073817605ea037c3b902f501b60c4817a80d304040bd406581a205ea031c0fd02f5005e001801680bf110c093400d8346003202ec1330229016e0018d1a8063000c018405980062e0a02bc0031711014e0018bd280a3000c270404980061392022c003087900fe001845c806f000c1764035864e0c42015c33f02dd00a6183816e804702240b7402180ee05ba00ec41502dd003e1da816e801705ac0094009821605ea001c00f0006002400e8003001206640058b65092200440348239051100762d1815c8017000c004819701920044001800903322334034800f02f6002c0d9801d00be022c0ae8bbb005200fc06d401d800600240cc801100922334022800f02de168c19483c101b5002e00180090332123c0018057001300440018069001e0adc2d180030022003c0bd88cd001209dc1648561003a0b1c00581b1045e0974125829d03da0cca005c5a30006002413b801d001e04fc0de40098022000c034853718e1000e00480030c5100262bd8577006e002415780670916004401d81b300de0b5417b800f0042074c5b8842d192e0d2c2d180590116002a010c5a3006e002415780670916004401d81b305ca003c015802300b2008411c808b050d00ae01b80670916004401d81b3001e01e402c4009806e019c2458011007606cc03782d505ee0b9400780090aee15ec01581d3004601e4029805880572dc45a48c96801315dc01b82d505ee003c0048b4902be168c0a44009806e019c24582d505ee000c0078c3b192e130c5b880a302be0efc2cd802a800700d401b8011001e1594028806f0916061c004800305aa18441a984e2800705940378187091600ec0d981f905ca131405280ab085a0fbc0368003187615c402d80070301016e2458c3b07da05ec5a88d5b022601cc058824110b10026028848b002200ec0d9806f006e0b94004814d006e003c2d1805880a300dc17f4035806e00d400840378f62004401c800f02f600dc028809506d60db41b28047016a013646683ed000601341c4816f00b608ac0cd823c80b7109421188cf11a20ca40f44059827e0452029c44b022900fe22580a6806f003c0604035919a0bfa00fc04100cd003e0078041006a00dc17f400f803e00fc0074027868605bc0298059004e24a202cc329065e249a029c34300a605ba02ac29704ae0884149400f801e0bfc01a400f806a122c00780650021003e00f807b0b4600d424582e5003e003c17b82d500aa004401d884b00ea0164062805b16e2138a02dc17100b501662d1805d018901560b78035091608e403185cb01c5003e01a848b001e2e4402a80630215003e2d1800e80a72b5c029892a80ab2e44074400f803e00d4007820505c1014e1958ad0801f122c031819101e6003c64c4035806e00d403f819900a6016201ac0370332015400f816f16d6012401a8041008901fe01b805780ae065a01ac329006901ee083801080bf10241ea4055806e065c0cc801f00aa09dc16484270abe30d45bf8179046a003c1dc85cb17e2064202ac1970332087c02f84cf00aa023c0034055803e0d7402a8c1116ca001c29984eb011211242358b8c80bf06641ba823500a900de01f801f80be06f402f801f006e32540d0403780f6017c00f8037017214dc0e8407b80be06f201bc01f0176017c05c803700f6074201bc01f00be00bc1228c1104ee00dc63c407b98e2068202fc01f00be02e40a6805f003e137405c80110072040c0288095110631f40238081079215ec0e982ac80bf007c00880390186304c13a88cd18fa061c04e80a10aee15ec59783e70165007e053812d00be007c08a40658112212a031c0851095017e0c3806f00210176067800e80b705cc0ba846480b314dc6454057867209da02ac5cb0a7e3042029c089002101460cf81a3012900860bd81550742008415e82cc80530e6c1d0802900420bea024c297027a0a4a022c203027a0a8a020c8cd0021) (ReplayFast.packedGroup 4 0x600cc0008049019900060038009001600043d88001000e0014117800906da009c01c803f001e086c15d82f5059e0aac152801105f213e42c7800c80230024003801c801f00040038005045e00241b6802700720d940228059008e0134260800d965e0a02000c009000e002c0038005000200c40338c2d01c100060048007000100260048007001a02040078ba900fd003e0068081000a0e94003837700520cec008400d803e0034020802e801b001401b801101ee0092004c007000a02140ee40078022003401d819f000a021400688cd011601841c8800900f201dc0988007015a0a0407b801508ca0afc07a80870b8617f417540078006001c047400d800601f40a5819905c6131402f82cb001a0012004c00900fa052c096400d8756003a004c009000a0a0404f800c801f08bc00d400d86d606f2004c0a701060452002c00500de000c0c14005801e005c011848900ae00340fe80051a1a018c00840058002003400781fd0892008c00c802d087e005c00285570aaa004c004803d06760f0c02781ff00e1004e244861918fe00d2006c00d0025005e0078377000a008400b8066803301b40fe400d801a003c00280230042019c2458031003211da010c4c50106014c0288054801b003c00285950b3e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17181 : (runProg 6 (evenMask 217) (s17181,get4 s17181 0) p17181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h46 h56 h64 h74 h78 h87 h88 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5570 u23 23) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z7296 u16 16),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u43 Z2247 43),Z3619⟩,⟨⟨Z179,(R (R Z6260 u16 16) u30 30),Z179,Z179⟩,⟨(R Z1411 u92 92),(R Z7526 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2550 113),(R Z4184 u78 78)⟩,⟨⟨Z390,Z6638,Z390,Z390⟩,⟨Z1754,(R Z7759 u92 92),Z1754,Z1754⟩,(R u56 Z2846 56),(R Z4910 u78 78)⟩,⟨⟨Z775,Z6990,Z775,Z775⟩,Z2029,Z3202,(R Z5138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1107 22),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u109 Z2322 109),Z3763⟩,⟨⟨(R u65 Z227 65),Z6342,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1500,(R Z7601 u30 30),Z1500,Z1500⟩,(R u113 Z2613 113),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z483,(R Z6809 u30 30),Z483,Z483⟩,⟨(R u107 Z1828 107),(R Z7788 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2942,(R (R Z4977 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7064 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u56 Z2065 56),(R u128 (R u124 Z3297 124) 128),(R Z5172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6014,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1286,(R Z7380 u16 16),Z1286,Z1286⟩,(R u109 (R u107 Z2419 107) 109),Z3880⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z6434,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1573,(R (R Z7652 u30 30) u88 88),Z1573,Z1573⟩,(R u113 Z2712 113),Z4556⟩,⟨⟨Z565,(R Z6904 u74 74),Z565,Z565⟩,Z1885,Z2997,(R Z5071 u78 78)⟩,⟨⟨Z960,(R Z7189 u74 74),Z960,Z960⟩,(R Z2101 u120 120),Z3388,Z5258⟩⟩,⟨⟨⟨Z141,(R (R Z6172 u16 16) u74 74),Z141,Z141⟩,⟨Z1327,(R Z7435 u30 30),Z1327,Z1327⟩,(R u113 Z2513 113),Z4084⟩,⟨⟨Z356,(R (R Z6536 u30 30) u92 92),Z356,Z356⟩,⟨(R Z1624 u87 87),(R Z7682 u88 88),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R (R Z2782 u86 86) u120 120),(R Z4755 u78 78)⟩,⟨⟨(R u109 Z660 109),(R Z6959 u88 88),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1973,(R u109 Z3137 109),(R (R (R Z5109 u23 23) u78 78) u87 87)⟩,⟨⟨Z998,(R Z7244 u74 74),Z998,Z998⟩,(R u43 Z2224 43),Z3495,(R (R Z5530 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5579 u23 23) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1068 u23 23),(R Z7307 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u107 Z2270 107),Z3639⟩,⟨⟨Z186,(R Z6288 u16 16),Z186,Z186⟩,⟨Z1419,(R (R Z7568 u88 88) u92 92),Z1419,Z1419⟩,(R u113 Z2554 113),Z4232⟩,⟨⟨(R Z400 u88 88),(R Z6732 u16 16),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1774,(R Z7771 u30 30),Z1774,Z1774⟩,(R u56 Z2853 56),(R Z4915 u78 78)⟩,⟨⟨Z812,(R Z7002 u30 30),Z812,Z812⟩,Z2044,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5150 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5766,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 (R u22 Z1214 22) 56),(R (R Z7338 u16 16) u88 88),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,(R u109 Z2326 109),Z3800⟩,⟨⟨(R u65 Z237 65),(R Z6366 u30 30),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1509,Z7628,Z1509,Z1509⟩,Z2628,(R (R Z4420 u23 23) u87 87)⟩,⟨⟨(R u43 Z519 43),(R Z6823 u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1849,Z7834,Z1849,Z1849⟩,Z2971,Z5015⟩,⟨⟨Z907,(R Z7139 u30 30),Z907,Z907⟩,Z2076,(R u128 (R Z3314 u120 120) 128),(R Z5182 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6062 u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1305,Z7406,Z1305,Z1305⟩,(R u128 Z2480 128),Z3885⟩,⟨⟨Z309,(R (R Z6458 u30 30) u88 88),Z309,Z309⟩,⟨Z1579,(R (R Z7656 u30 30) u88 88),Z1579,Z1579⟩,(R u113 Z2719 113),Z4584⟩,⟨⟨(R Z586 u16 16),(R (R Z6908 u30 30) u74 74),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1889,(R u124 (R u107 Z3033 107) 124),(R Z5077 u78 78)⟩,⟨⟨(R Z985 u87 87),(R (R Z7206 u30 30) u74 74),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u109 (R u107 Z2141 107) 109),Z3417,(R (R Z5328 u23 23) u87 87)⟩⟩,⟨⟨⟨Z163,(R (R Z6186 u74 74) u88 88),Z163,Z163⟩,⟨Z1351,(R Z7449 u92 92),Z1351,Z1351⟩,(R u113 Z2518 113),Z4104⟩,⟨⟨Z363,(R Z6562 u92 92),Z363,Z363⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7697 u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R (R Z2786 u86 86) u120 120),(R Z4760 u78 78)⟩,⟨⟨Z724,Z6964,Z724,Z724⟩,Z1982,(R u109 Z3145 109),(R Z5118 u78 78)⟩,⟨⟨Z1002,(R (R Z7258 u30 30) u74 74),Z1002,Z1002⟩,(R u107 Z2228 107),Z3505,(R (R Z5542 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5646,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1093 u86 86),(R Z7321 u16 16),(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u124 (R u107 Z2274 107) 124),Z3680⟩,⟨⟨Z190,Z6306,Z190,Z190⟩,⟨Z1466,(R Z7576 u88 88),Z1466,Z1466⟩,(R u113 Z2558 113),Z4284⟩,⟨⟨(R u1 Z414 1),(R (R Z6770 u16 16) u30 30),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1781,(R Z7776 u30 30),Z1781,Z1781⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4923 u23 23) u87 87)⟩,⟨⟨(R Z826 u78 78),(R Z7006 u30 30),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2049,(R u128 Z3241 128),(R Z5158 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5788,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1219 56),(R Z7351 u16 16),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u46 (R u45 Z2332 45) 46),Z3829⟩,⟨⟨(R u22 Z261 22),Z6406,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1517,(R Z7639 u88 88),Z1517,Z1517⟩,(R u124 Z2663 124),Z4480⟩,⟨⟨(R u107 Z545 107),(R Z6843 u92 92),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1862,(R u124 Z2976 124),Z5040⟩,⟨⟨(R Z931 u86 86),(R (R Z7173 u16 16) u74 74),(R Z931 u86 86),(R Z931 u86 86)⟩,Z2082,Z3328,(R (R Z5224 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6072,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1310,Z7419,Z1310,Z1310⟩,(R u49 Z2496 49),Z4004⟩,⟨⟨Z330,(R Z6470 u88 88),Z330,Z330⟩,⟨Z1588,(R Z7668 u88 88),Z1588,Z1588⟩,Z2734,Z4676⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R Z6920 u16 16) u88 88),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,(R u109 Z1931 109),(R u107 Z3045 107),(R Z5087 u78 78)⟩,⟨⟨Z990,(R (R Z7227 u74 74) u88 88),Z990,Z990⟩,Z2195,Z3439,Z5385⟩⟩,⟨⟨⟨Z167,(R Z6234 u16 16),Z167,Z167⟩,⟨Z1360,(R Z7456 u30 30),Z1360,Z1360⟩,(R u49 Z2526 49),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z372,(R Z6578 u30 30),Z372,Z372⟩,⟨Z1654,Z7727,Z1654,Z1654⟩,(R (R Z2835 u87 87) u120 120),(R (R Z4821 u23 23) u87 87)⟩,⟨⟨Z751,(R (R Z6972 u88 88) u92 92),Z751,Z751⟩,(R Z1991 u110 110),Z3153,(R Z5122 u78 78)⟩,⟨⟨Z1006,(R (R Z7263 u30 30) u74 74),Z1006,Z1006⟩,(R u107 Z2234 107),Z3555,(R (R Z5546 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1099 22),(R Z7327 u16 16),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u124 (R u107 Z2278 107) 124),Z3721⟩,⟨⟨(R u1 Z206 1),(R Z6316 u30 30),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1496,(R Z7597 u30 30),Z1496,Z1496⟩,(R u49 Z2590 49),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z471,(R Z6784 u30 30),Z471,Z471⟩,⟨(R u107 Z1815 107),(R Z7782 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2902 49),(R (R Z4968 u23 23) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7055 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u56 Z2057 56),(R u128 (R u124 Z3291 124) 128),(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5990 u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1278,(R (R Z7364 u16 16) u30 30),Z1278,Z1278⟩,(R u46 (R u45 Z2337 45) 46),Z3849⟩,⟨⟨Z277,Z6418,Z277,Z277⟩,⟨(R (R Z1566 u78 78) u86 86),(R (R Z7647 u88 88) u92 92),(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,(R u124 Z2674 124),Z4508⟩,⟨⟨(R u107 Z554 107),(R Z6852 u30 30),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1876,(R u124 Z2986 124),(R Z5062 u78 78)⟩,⟨⟨Z936,(R (R (R Z7179 u16 16) u30 30) u74 74),Z936,Z936⟩,Z2090,Z3355,(R (R Z5234 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6122 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1317,(R (R Z7425 u30 30) u88 88),Z1317,Z1317⟩,(R u113 Z2509 113),Z4048⟩,⟨⟨(R Z349 u87 87),(R Z6494 u92 92),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1617,(R Z7674 u88 88),Z1617,Z1617⟩,(R u22 Z2754 22),Z4732⟩,⟨⟨(R Z616 u92 92),Z6933,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1956,(R u128 (R u124 Z3090 124) 128),(R (R (R Z5105 u23 23) u78 78) u87 87)⟩,⟨⟨Z994,(R (R Z7234 u74 74) u88 88),Z994,Z994⟩,(R Z2205 u74 74),Z3467,(R (R Z5519 u23 23) u87 87)⟩⟩,⟨⟨⟨Z175,(R Z6250 u16 16),Z175,Z175⟩,⟨(R Z1407 u92 92),(R Z7492 u30 30),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2530 49),(R Z4166 u78 78)⟩,⟨⟨Z381,(R Z6588 u30 30),Z381,Z381⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7736 u30 30) u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2839 u87 87),(R Z4904 u78 78)⟩,⟨⟨Z764,(R Z6979 u88 88),Z764,Z764⟩,Z1996,(R u128 Z3188 128),(R Z5128 u78 78)⟩,⟨⟨Z1018,(R Z7287 u74 74),Z1018,Z1018⟩,(R u107 Z2239 107),Z3614,(R (R Z5564 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5572 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z7298 u16 16) u30 30),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u43 Z2249 43),Z3620⟩,⟨⟨Z181,(R Z6264 u16 16),Z181,Z181⟩,⟨Z1412,(R Z7533 u30 30),Z1412,Z1412⟩,(R u113 Z2551 113),(R Z4186 u78 78)⟩,⟨⟨Z392,Z6694,Z392,Z392⟩,⟨Z1755,(R Z7760 u92 92),Z1755,Z1755⟩,(R u56 Z2847 56),(R Z4912 u78 78)⟩,⟨⟨Z776,(R Z6997 u92 92),Z776,Z776⟩,Z2035,(R Z3209 u110 110),(R Z5143 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1108 22),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u109 Z2323 109),Z3764⟩,⟨⟨(R u65 Z231 65),Z6344,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1503,(R Z7602 u30 30),Z1503,Z1503⟩,(R u113 Z2614 113),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨Z484,(R (R Z6819 u88 88) u92 92),Z484,Z484⟩,⟨(R u107 Z1830 107),(R Z7791 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2968 u60 60),Z4982⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7065 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u56 Z2066 56),(R u128 (R u124 Z3302 124) 128),(R Z5173 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6034 u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1287,(R Z7393 u16 16),Z1287,Z1287⟩,(R u109 (R u107 Z2420 107) 109),Z3881⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z6438,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1575,(R (R Z7653 u30 30) u88 88),Z1575,Z1575⟩,(R u113 Z2713 113),Z4560⟩,⟨⟨Z568,(R (R Z6905 u74 74) u88 88),Z568,Z568⟩,Z1886,(R u43 Z3018 43),(R Z5072 u78 78)⟩,⟨⟨Z970,(R (R Z7190 u74 74) u88 88),Z970,Z970⟩,(R u109 (R u107 Z2129 107) 109),Z3395,Z5271⟩⟩,⟨⟨⟨Z159,(R Z6174 u74 74),Z159,Z159⟩,⟨Z1338,Z7440,Z1338,Z1338⟩,(R u113 Z2515 113),Z4088⟩,⟨⟨Z357,(R Z6538 u92 92),Z357,Z357⟩,⟨Z1625,(R Z7683 u88 88),Z1625,Z1625⟩,(R (R Z2783 u86 86) u120 120),(R Z4756 u78 78)⟩,⟨⟨(R u109 Z663 109),Z6960,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1975,(R u109 Z3139 109),(R (R (R Z5110 u23 23) u78 78) u87 87)⟩,⟨⟨Z999,(R (R (R Z7248 u30 30) u74 74) u92 92),Z999,Z999⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3496,(R (R Z5532 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5580 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R Z7308 u16 16) u88 88),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,(R u124 (R u107 Z2271 107) 124),Z3641⟩,⟨⟨Z187,Z6294,Z187,Z187⟩,⟨Z1425,(R (R Z7569 u30 30) u88 88),Z1425,Z1425⟩,(R u113 Z2555 113),Z4236⟩,⟨⟨(R Z402 u88 88),(R Z6739 u30 30),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1775,(R Z7772 u30 30),Z1775,Z1775⟩,(R u56 Z2856 56),(R Z4916 u78 78)⟩,⟨⟨Z821,(R Z7003 u30 30),Z821,Z821⟩,Z2046,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5151 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1215 22),(R (R Z7339 u16 16) u88 88),(R u22 Z1215 22),(R u22 Z1215 22)⟩,(R u109 Z2327 109),Z3823⟩,⟨⟨(R u65 Z239 65),Z6386,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1510,(R (R Z7633 u88 88) u92 92),Z1510,Z1510⟩,(R u56 Z2647 56),Z4468⟩,⟨⟨(R u43 Z522 43),(R Z6824 u88 88),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1850,Z7837,Z1850,Z1850⟩,(R Z2972 u60 60),Z5016⟩,⟨⟨Z923,(R Z7141 u30 30),Z923,Z923⟩,Z2077,Z3324,(R Z5185 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6064 u92 92),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1306,(R Z7411 u88 88),Z1306,Z1306⟩,(R u128 Z2481 128),Z3886⟩,⟨⟨(R Z321 u23 23),(R (R Z6460 u30 30) u88 88),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1582,(R (R Z7657 u30 30) u88 88),Z1582,Z1582⟩,(R u113 Z2720 113),Z4588⟩,⟨⟨(R Z588 u16 16),(R Z6913 u74 74),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u109 Z1918 109),(R u124 (R u107 Z3035 107) 124),(R Z5079 u78 78)⟩,⟨⟨Z986,(R (R Z7215 u74 74) u88 88),Z986,Z986⟩,Z2155,Z3418,(R (R Z5330 u23 23) u87 87)⟩⟩,⟨⟨⟨Z164,(R (R Z6194 u74 74) u92 92),Z164,Z164⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z7453 u30 30),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,(R u113 Z2521 113),Z4116⟩,⟨⟨Z365,(R Z6572 u30 30),Z365,Z365⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7703 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2787,(R Z4766 u78 78)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6967,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,Z1985,(R u109 Z3147 109),(R Z5119 u78 78)⟩,⟨⟨Z1003,(R (R Z7259 u30 30) u74 74),Z1003,Z1003⟩,(R u107 Z2230 107),Z3506,(R (R Z5543 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1094 u87 87),(R (R Z7322 u16 16) u92 92),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u107 Z2275 107),Z3684⟩,⟨⟨Z191,Z6308,Z191,Z191⟩,⟨Z1493,Z7584,Z1493,Z1493⟩,(R u49 Z2576 49),Z4296⟩,⟨⟨(R u65 Z446 65),(R Z6775 u16 16),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1782,(R Z7777 u30 30),Z1782,Z1782⟩,(R (R u56 Z2865 56) u64 64),Z4924⟩,⟨⟨(R Z827 u78 78),(R Z7007 u30 30),(R Z827 u78 78),(R Z827 u78 78)⟩,(R u56 Z2052 56),(R u128 Z3242 128),(R Z5159 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u56 Z1221 56),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u46 (R u45 Z2333 45) 46),Z3830⟩,⟨⟨Z262,(R Z6410 u92 92),Z262,Z262⟩,⟨Z1518,(R Z7640 u88 88),Z1518,Z1518⟩,Z2664,Z4484⟩,⟨⟨(R u107 Z547 107),(R Z6849 u30 30),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1867,Z2979,Z5046⟩,⟨⟨(R Z932 u86 86),(R (R Z7175 u16 16) u74 74),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2084,Z3339,(R (R Z5225 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6086,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1311,Z7421,Z1311,Z1311⟩,(R u113 Z2506 113),Z4008⟩,⟨⟨Z331,(R Z6474 u88 88),Z331,Z331⟩,⟨Z1591,(R Z7669 u88 88),Z1591,Z1591⟩,(R u56 Z2748 56),Z4692⟩,⟨⟨(R Z613 u74 74),(R (R Z6922 u16 16) u92 92),(R Z613 u74 74),(R Z613 u74 74)⟩,(R u109 Z1936 109),(R u128 (R u124 Z3079 124) 128),(R (R (R Z5102 u23 23) u78 78) u87 87)⟩,⟨⟨Z991,(R (R (R Z7228 u74 74) u88 88) u92 92),Z991,Z991⟩,(R Z2202 u110 110),Z3460,Z5407⟩⟩,⟨⟨⟨Z172,(R Z6236 u16 16),Z172,Z172⟩,⟨Z1362,(R Z7457 u30 30),Z1362,Z1362⟩,(R u49 Z2527 49),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z378 u16 16),(R Z6582 u30 30),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u128 Z1661 128),Z7728,(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R (R Z2836 u87 87) u120 120),(R (R Z4824 u23 23) u87 87)⟩,⟨⟨Z752,(R (R Z6973 u30 30) u88 88),Z752,Z752⟩,(R Z1993 u110 110),Z3158,(R Z5125 u78 78)⟩,⟨⟨Z1007,(R Z7280 u74 74),Z1007,Z1007⟩,(R u107 Z2236 107),Z3581,(R (R Z5549 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5697,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1101 22),(R Z7328 u16 16),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u109 Z2319 109),Z3756⟩,⟨⟨(R u65 Z221 65),Z6330,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1497,(R Z7598 u30 30),Z1497,Z1497⟩,(R u49 Z2591 49),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨Z472,(R Z6794 u88 88),Z472,Z472⟩,⟨(R u107 Z1818 107),(R Z7783 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2924 113),(R (R Z4969 u23 23) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7056 u16 16) u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u56 Z2059 56),(R u128 Z3293 128),(R Z5167 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5994 u30 30),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1281,(R (R Z7365 u16 16) u30 30),Z1281,Z1281⟩,(R u46 (R u45 Z2338 45) 46),Z3861⟩,⟨⟨Z286,Z6422,Z286,Z286⟩,⟨(R Z1568 u78 78),(R (R Z7648 u88 88) u92 92),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R Z2677 u120 120),Z4512⟩,⟨⟨(R u107 Z556 107),(R Z6853 u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1879,(R u124 Z2988 124),(R Z5063 u78 78)⟩,⟨⟨(R Z957 u23 23),(R (R Z7184 u16 16) u74 74),(R Z957 u23 23),(R Z957 u23 23)⟩,Z2093,Z3357,Z5235⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6130 u92 92),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,(R Z7429 u88 88),Z1321,Z1321⟩,(R u113 Z2510 113),(R Z4052 u78 78)⟩,⟨⟨(R Z352 u87 87),(R Z6498 u30 30),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1619 u87 87),(R Z7675 u88 88),(R Z1619 u87 87),(R Z1619 u87 87)⟩,Z2768,(R Z4733 u78 78)⟩,⟨⟨(R (R Z617 u74 74) u92 92),(R Z6934 u88 88),(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,Z1962,(R u128 (R u124 Z3095 124) 128),(R (R (R Z5106 u23 23) u78 78) u87 87)⟩,⟨⟨Z995,(R (R Z7235 u74 74) u88 88),Z995,Z995⟩,(R u43 Z2213 43),Z3488,(R (R Z5522 u23 23) u87 87)⟩⟩,⟨⟨⟨Z176,(R Z6252 u16 16),Z176,Z176⟩,⟨(R Z1408 u92 92),(R (R Z7502 u88 88) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2531 49),(R Z4168 u78 78)⟩,⟨⟨Z383,(R Z6590 u30 30),Z383,Z383⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7737 u30 30) u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u56 Z2841 56),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩,⟨⟨Z772,(R Z6980 u88 88),Z772,Z772⟩,(R (R Z2017 u37 37) u47 47),(R u128 Z3195 128),(R Z5131 u78 78)⟩,⟨⟨Z1019,(R Z7288 u74 74),Z1019,Z1019⟩,(R u107 Z2240 107),Z3616,(R (R Z5565 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5575 u23 23) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z7303 u16 16),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u43 Z2251 43),Z3633⟩,⟨⟨Z184,(R Z6278 u16 16),Z184,Z184⟩,⟨Z1414,(R Z7535 u30 30),Z1414,Z1414⟩,(R u113 Z2552 113),(R Z4188 u78 78)⟩,⟨⟨Z394,(R Z6715 u16 16),Z394,Z394⟩,⟨Z1756,(R Z7763 u92 92),Z1756,Z1756⟩,(R u56 Z2850 56),(R Z4913 u78 78)⟩,⟨⟨Z808,(R Z6999 u92 92),Z808,Z808⟩,Z2041,Z3211,(R Z5147 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1111 22),(R (R Z7336 u16 16) u88 88),(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u109 Z2324 109),Z3794⟩,⟨⟨(R u65 Z232 65),Z6350,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1506,(R Z7603 u30 30),Z1506,Z1506⟩,(R u113 Z2617 113),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨Z485,(R (R Z6820 u30 30) u88 88),Z485,Z485⟩,⟨Z1833,(R Z7792 u30 30),Z1833,Z1833⟩,(R Z2969 u60 60),Z5000⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7098 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u56 Z2068 56),(R u128 (R u124 Z3303 124) 128),(R Z5178 u78 78)⟩⟩,⟨⟨⟨Z88,Z6050,Z88,Z88⟩,⟨Z1302,(R Z7399 u88 88),Z1302,Z1302⟩,(R u109 (R u107 Z2421 107) 109),Z3883⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z6442,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1576,(R (R Z7654 u30 30) u88 88),Z1576,Z1576⟩,(R u113 Z2714 113),Z4568⟩,⟨⟨Z579,(R Z6906 u74 74),Z579,Z579⟩,Z1887,(R u124 (R u107 Z3028 107) 124),(R (R (R Z5074 u23 23) u78 78) u87 87)⟩,⟨⟨Z971,(R (R Z7193 u30 30) u74 74),Z971,Z971⟩,(R u109 (R u107 Z2139 107) 109),Z3412,Z5275⟩⟩,⟨⟨⟨Z161,(R Z6176 u74 74),Z161,Z161⟩,⟨Z1340,(R (R Z7444 u30 30) u92 92),Z1340,Z1340⟩,(R u113 Z2516 113),Z4092⟩,⟨⟨Z359,(R Z6550 u92 92),Z359,Z359⟩,⟨Z1630,(R Z7685 u88 88),Z1630,Z1630⟩,(R (R Z2784 u86 86) u120 120),(R Z4757 u78 78)⟩,⟨⟨(R u109 Z664 109),(R Z6961 u92 92),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1979,(R u109 Z3141 109),(R (R (R Z5113 u23 23) u78 78) u87 87)⟩,⟨⟨Z1000,(R (R Z7253 u74 74) u92 92),Z1000,Z1000⟩,(R u107 Z2226 107),Z3498,(R (R Z5540 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5586 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z7311 u16 16) u30 30),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,(R u107 Z2272 107),Z3654⟩,⟨⟨Z188,Z6298,Z188,Z188⟩,⟨Z1434,(R Z7571 u88 88),Z1434,Z1434⟩,(R u113 Z2556 113),Z4246⟩,⟨⟨(R Z404 u88 88),(R Z6766 u16 16),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1779,(R Z7773 u30 30),Z1779,Z1779⟩,(R u56 Z2859 56),(R Z4919 u78 78)⟩,⟨⟨(R Z824 u78 78),(R Z7004 u30 30),(R Z824 u78 78),(R Z824 u78 78)⟩,Z2047,(R (R Z3236 u47 47) u64 64),(R Z5152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 (R u22 Z1216 22) 56),(R (R Z7341 u16 16) u88 88),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,(R (R u109 Z2328 109) u110 110),Z3826⟩,⟨⟨Z247,Z6390,Z247,Z247⟩,⟨Z1515,(R (R Z7634 u30 30) u88 88),Z1515,Z1515⟩,(R Z2652 u60 60),Z4472⟩,⟨⟨(R u43 Z531 43),(R Z6826 u88 88),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1853,Z7843,Z1853,Z1853⟩,(R u124 Z2973 124),Z5027⟩,⟨⟨Z924,Z7159,Z924,Z924⟩,Z2079,Z3325,(R Z5186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6066 u30 30),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R Z7413 u92 92),Z1307,Z1307⟩,(R Z2483 u110 110),Z3976⟩,⟨⟨(R Z323 u23 23),(R Z6464 u88 88),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1584,(R (R Z7658 u30 30) u88 88),Z1584,Z1584⟩,(R u113 Z2725 113),Z4620⟩,⟨⟨(R Z591 u16 16),(R Z6915 u74 74),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u109 Z1924 109),(R u107 Z3041 107),(R Z5081 u78 78)⟩,⟨⟨(R Z988 u87 87),(R (R Z7218 u30 30) u74 74),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u46 Z2172 46),Z3420,(R (R Z5338 u23 23) u87 87)⟩⟩,⟨⟨⟨Z165,(R (R Z6198 u30 30) u74 74),Z165,Z165⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z7454 u30 30),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,(R u49 Z2524 49),Z4120⟩,⟨⟨Z366,(R Z6574 u30 30),Z366,Z366⟩,⟨(R (R Z1650 u16 16) u64 64),Z7723,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u56 Z2795 56),(R (R Z4816 u23 23) u87 87)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6969,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,Z1988,(R u109 Z3150 109),(R Z5120 u78 78)⟩,⟨⟨Z1004,(R (R Z7261 u30 30) u74 74),Z1004,Z1004⟩,(R u107 Z2232 107),Z3519,(R (R Z5544 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5666,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1096 22),(R (R Z7323 u16 16) u30 30),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u124 (R u107 Z2276 107) 124),Z3688⟩,⟨⟨Z194,(R Z6310 u92 92),Z194,Z194⟩,⟨Z1494,(R (R Z7588 u30 30) u92 92),Z1494,Z1494⟩,(R u49 Z2579 49),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨(R u65 Z449 65),(R Z6776 u16 16),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1784,(R Z7778 u30 30),Z1784,Z1784⟩,(R (R u56 Z2866 56) u64 64),Z4943⟩,⟨⟨(R Z829 u78 78),Z7023,(R Z829 u78 78),(R Z829 u78 78)⟩,Z2054,(R u128 Z3246 128),(R Z5160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5856,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1255,(R (R Z7358 u16 16) u92 92),Z1255,Z1255⟩,(R u46 (R u45 Z2335 45) 46),Z3847⟩,⟨⟨(R u22 Z263 22),(R Z6414 u30 30),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1552,(R Z7641 u88 88),Z1552,Z1552⟩,(R u124 Z2669 124),Z4492⟩,⟨⟨(R u107 Z548 107),(R Z6850 u30 30),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1869,(R u124 Z2984 124),(R (R (R Z5059 u23 23) u78 78) u87 87)⟩,⟨⟨Z933,(R (R (R Z7176 u16 16) u74 74) u88 88),Z933,Z933⟩,Z2086,Z3351,(R (R Z5229 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6094,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1315,(R Z7423 u88 88),Z1315,Z1315⟩,(R u113 Z2507 113),Z4012⟩,⟨⟨Z335,(R Z6476 u88 88),Z335,Z335⟩,⟨Z1610,(R Z7670 u88 88),Z1610,Z1610⟩,(R u56 (R u22 Z2749 22) 56),Z4704⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R (R Z6923 u16 16) u30 30),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,Z1943,(R u128 (R u124 Z3083 124) 128),(R (R (R Z5103 u23 23) u78 78) u87 87)⟩,⟨⟨Z992,(R (R (R Z7229 u30 30) u74 74) u88 88),Z992,Z992⟩,(R (R Z2203 u74 74) u110 110),Z3464,(R (R Z5511 u23 23) u87 87)⟩⟩,⟨⟨⟨Z173,(R Z6242 u16 16),Z173,Z173⟩,⟨Z1365,(R Z7459 u30 30),Z1365,Z1365⟩,(R u49 Z2528 49),(R Z4144 u78 78)⟩,⟨⟨(R Z379 u16 16),(R Z6584 u30 30),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u128 Z1667 128),(R (R Z7733 u30 30) u92 92),(R u128 Z1667 128),(R u128 Z1667 128)⟩,(R (R Z2837 u87 87) u120 120),Z4860⟩,⟨⟨Z753,(R Z6975 u88 88),Z753,Z753⟩,(R Z1994 u110 110),(R u128 Z3185 128),(R Z5126 u78 78)⟩,⟨⟨Z1008,(R Z7283 u74 74),Z1008,Z1008⟩,(R u107 Z2237 107),Z3585,(R (R Z5550 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1102 22),(R Z7330 u16 16),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u109 Z2320 109),Z3758⟩,⟨⟨(R u65 Z225 65),Z6334,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1498,(R Z7599 u30 30),Z1498,Z1498⟩,(R u113 Z2602 113),(R (R Z4382 u23 23) u87 87)⟩,⟨⟨Z475,(R Z6796 u92 92),Z475,Z475⟩,⟨(R u107 Z1819 107),(R Z7784 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2928 113),(R (R Z4973 u23 23) u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7059 u16 16) u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u56 Z2061 56),(R u128 Z3294 128),(R Z5170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5996 u30 30),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1283,(R (R Z7366 u16 16) u30 30),Z1283,Z1283⟩,(R u46 (R u45 Z2339 45) 46),Z3866⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z6426,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z7649 u88 88) u92 92),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,(R u49 Z2688 49),Z4516⟩,⟨⟨(R u107 Z557 107),(R Z6885 u16 16),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1880,Z2990,(R Z5065 u78 78)⟩,⟨⟨(R Z958 u23 23),(R (R Z7185 u16 16) u74 74),(R Z958 u23 23),(R Z958 u23 23)⟩,(R Z2096 u120 120),Z3359,Z5248⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6134 u30 30),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,(R Z7430 u88 88),Z1322,Z1322⟩,(R u113 Z2511 113),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z353,Z6518,Z353,Z353⟩,⟨(R Z1620 u87 87),(R Z7678 u88 88),(R Z1620 u87 87),(R Z1620 u87 87)⟩,Z2777,(R Z4751 u78 78)⟩,⟨⟨(R u109 Z657 109),(R Z6937 u30 30),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1970,(R u124 (R Z3102 u92 92) 124),(R (R (R Z5107 u23 23) u78 78) u87 87)⟩,⟨⟨Z996,(R (R Z7236 u74 74) u88 88),Z996,Z996⟩,(R u43 Z2214 43),Z3489,(R (R Z5526 u23 23) u87 87)⟩⟩,⟨⟨⟨Z177,(R (R Z6256 u16 16) u92 92),Z177,Z177⟩,⟨(R Z1409 u92 92),(R (R Z7503 u30 30) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2532 49),(R Z4172 u78 78)⟩,⟨⟨Z384,(R Z6594 u30 30),Z384,Z384⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7738 u30 30) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u56 Z2843 56),(R Z4908 u78 78)⟩,⟨⟨Z773,(R Z6982 u92 92),Z773,Z773⟩,(R (R Z2020 u37 37) u47 47),(R u128 Z3197 128),(R Z5133 u78 78)⟩,⟨⟨Z1025,(R Z7294 u16 16),Z1025,Z1025⟩,(R u107 Z2241 107),Z3617,(R (R Z5566 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5576 u23 23) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z7305 u16 16),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u107 Z2269 107),Z3637⟩,⟨⟨Z185,(R Z6286 u16 16),Z185,Z185⟩,⟨Z1418,(R Z7567 u88 88),Z1418,Z1418⟩,(R u113 Z2553 113),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨Z397,(R Z6722 u30 30),Z397,Z397⟩,⟨Z1768,(R Z7764 u92 92),Z1768,Z1768⟩,(R u56 Z2852 56),(R Z4914 u78 78)⟩,⟨⟨Z810,(R Z7001 u30 30),Z810,Z810⟩,Z2043,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5149 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1114 22),(R (R Z7337 u16 16) u88 88),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u109 Z2325 109),Z3799⟩,⟨⟨(R u65 Z233 65),(R Z6362 u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1507,Z7614,Z1507,Z1507⟩,Z2626,(R (R Z4416 u23 23) u87 87)⟩,⟨⟨Z512,(R Z6822 u88 88),Z512,Z512⟩,⟨Z1837,Z7833,Z1837,Z1837⟩,(R Z2970 u60 60),Z5013⟩,⟨⟨Z883,(R (R Z7109 u30 30) u88 88),Z883,Z883⟩,(R u56 Z2069 56),(R u128 (R u124 Z3309 124) 128),(R Z5181 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6056 u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1304,(R Z7401 u92 92),Z1304,Z1304⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3884⟩,⟨⟨Z300,(R (R Z6454 u88 88) u92 92),Z300,Z300⟩,⟨Z1578,(R (R Z7655 u30 30) u88 88),Z1578,Z1578⟩,(R u113 Z2718 113),Z4572⟩,⟨⟨Z581,(R (R Z6907 u74 74) u92 92),Z581,Z581⟩,Z1888,(R u124 (R u107 Z3031 107) 124),(R Z5075 u78 78)⟩,⟨⟨(R Z984 u87 87),(R Z7198 u74 74),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3413,Z5312⟩⟩,⟨⟨⟨Z162,(R Z6182 u74 74),Z162,Z162⟩,⟨Z1342,(R Z7448 u92 92),Z1342,Z1342⟩,(R u113 Z2517 113),Z4100⟩,⟨⟨Z360,(R Z6554 u92 92),Z360,Z360⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z7693 u92 92),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R Z2785 u86 86),(R Z4758 u78 78)⟩,⟨⟨(R Z665 u78 78),(R Z6962 u30 30),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1981,(R u109 Z3143 109),(R (R (R Z5114 u23 23) u78 78) u87 87)⟩,⟨⟨Z1001,(R (R Z7257 u30 30) u74 74),Z1001,Z1001⟩,(R u107 Z2227 107),Z3500,(R (R Z5541 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z7320 u16 16) u88 88),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u107 Z2273 107),Z3656⟩,⟨⟨Z189,(R Z6302 u88 88),Z189,Z189⟩,⟨(R Z1439 u60 60),(R Z7574 u88 88),(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u113 Z2557 113),Z4248⟩,⟨⟨(R Z405 u88 88),(R (R Z6767 u16 16) u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1780,(R Z7774 u30 30),Z1780,Z1780⟩,(R (R u56 Z2862 56) u64 64),(R Z4920 u78 78)⟩,⟨⟨(R Z825 u78 78),(R Z7005 u30 30),(R Z825 u78 78),(R Z825 u78 78)⟩,Z2048,(R u128 Z3239 128),(R Z5156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 (R u22 Z1217 22) 56),(R (R Z7344 u16 16) u30 30),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,(R u46 (R u45 Z2330 45) 46),Z3828⟩,⟨⟨(R u22 Z257 22),(R Z6402 u88 88),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨Z1516,(R Z7638 u88 88),Z1516,Z1516⟩,(R u124 Z2662 124),Z4476⟩,⟨⟨(R u107 Z542 107),(R (R Z6839 u30 30) u92 92),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1856,(R u124 Z2975 124),Z5034⟩,⟨⟨(R Z930 u86 86),Z7160,(R Z930 u86 86),(R Z930 u86 86)⟩,Z2080,Z3326,(R (R Z5223 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6068 u30 30),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1309,(R Z7414 u30 30),Z1309,Z1309⟩,(R u49 Z2490 49),(R Z3980 u78 78)⟩,⟨⟨Z328,(R Z6466 u88 88),Z328,Z328⟩,⟨Z1585,(R Z7667 u88 88),Z1585,Z1585⟩,(R u113 Z2726 113),Z4648⟩,⟨⟨Z596,(R Z6919 u16 16),Z596,Z596⟩,(R u109 Z1925 109),(R u107 Z3044 107),(R Z5083 u78 78)⟩,⟨⟨Z989,(R Z7223 u74 74),Z989,Z989⟩,Z2175,Z3434,Z5357⟩⟩,⟨⟨⟨Z166,(R Z6218 u74 74),Z166,Z166⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z7455 u30 30),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,(R u49 Z2525 49),(R Z4124 u78 78)⟩,⟨⟨Z369,(R Z6576 u30 30),Z369,Z369⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7724,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R Z2834 u120 120),(R (R Z4820 u23 23) u87 87)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z6971 u88 88),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R Z1990 u110 110),(R u109 Z3151 109),(R Z5121 u78 78)⟩,⟨⟨Z1005,(R (R Z7262 u30 30) u74 74),Z1005,Z1005⟩,(R u107 Z2233 107),Z3553,(R (R Z5545 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5667,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1098 22),(R Z7325 u16 16),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u107 Z2277 107),Z3719⟩,⟨⟨(R u1 Z195 1),(R Z6314 u30 30),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1495,(R Z7593 u92 92),Z1495,Z1495⟩,(R u49 Z2588 49),(R (R Z4375 u23 23) u87 87)⟩,⟨⟨(R Z455 u74 74),(R Z6781 u88 88),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u43 Z1789 43),(R Z7779 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2893,Z4946⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7032,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u56 Z2055 56),Z3263,(R Z5165 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5978,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1275,(R (R Z7363 u16 16) u30 30),Z1275,Z1275⟩,(R u46 (R u45 Z2336 45) 46),Z3848⟩,⟨⟨(R u22 Z267 22),(R Z6416 u30 30),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1558,(R (R (R Z7643 u30 30) u88 88) u92 92),Z1558,Z1558⟩,Z2670,Z4496⟩,⟨⟨(R u107 Z551 107),(R Z6851 u30 30),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1875,(R u124 Z2985 124),(R Z5061 u78 78)⟩,⟨⟨(R Z934 u86 86),(R (R Z7177 u16 16) u74 74),(R Z934 u86 86),(R Z934 u86 86)⟩,Z2088,Z3352,(R (R Z5233 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6118,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1316,(R (R Z7424 u88 88) u92 92),Z1316,Z1316⟩,(R u113 Z2508 113),Z4032⟩,⟨⟨Z348,(R Z6486 u88 88),Z348,Z348⟩,⟨Z1614,(R Z7673 u88 88),Z1614,Z1614⟩,(R u56 (R u22 Z2750 22) 56),Z4708⟩,⟨⟨(R (R Z615 u74 74) u92 92),(R Z6928 u16 16),(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,Z1955,(R u128 (R u124 Z3089 124) 128),(R (R (R Z5104 u23 23) u78 78) u87 87)⟩,⟨⟨Z993,(R (R Z7233 u74 74) u88 88),Z993,Z993⟩,(R (R Z2204 u74 74) u110 110),Z3465,(R (R Z5516 u23 23) u87 87)⟩⟩,⟨⟨⟨Z174,(R (R Z6248 u16 16) u88 88),Z174,Z174⟩,⟨Z1371,Z7484,Z1371,Z1371⟩,(R u49 Z2529 49),(R Z4152 u78 78)⟩,⟨⟨Z380,(R Z6586 u30 30),Z380,Z380⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z7735 u30 30) u92 92),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R (R Z2838 u87 87) u120 120),Z4863⟩,⟨⟨Z758,(R Z6978 u88 88),Z758,Z758⟩,(R Z1995 u110 110),(R u128 Z3186 128),(R Z5127 u78 78)⟩,⟨⟨Z1009,(R Z7284 u74 74),Z1009,Z1009⟩,(R u107 Z2238 107),Z3613,(R (R Z5560 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1105 22),(R (R Z7332 u16 16) u88 88),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u109 Z2321 109),Z3762⟩,⟨⟨(R u65 Z226 65),Z6338,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1499,(R Z7600 u30 30),Z1499,Z1499⟩,(R u113 Z2605 113),(R (R Z4384 u23 23) u87 87)⟩,⟨⟨Z480,Z6801,Z480,Z480⟩,⟨(R u107 Z1827 107),(R Z7787 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2937 113),(R (R Z4974 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7062 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u56 Z2063 56),(R u128 (R u124 Z3296 124) 128),(R Z5171 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1284,(R (R Z7367 u16 16) u30 30),Z1284,Z1284⟩,(R u109 (R u107 Z2409 107) 109),Z3868⟩,⟨⟨(R Z296 u86 86),Z6430,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1572,(R (R Z7650 u88 88) u92 92),Z1572,Z1572⟩,(R u113 Z2708 113),Z4552⟩,⟨⟨(R u107 Z558 107),(R Z6892 u30 30),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1884,Z2991,(R Z5067 u78 78)⟩,⟨⟨(R Z959 u23 23),(R (R Z7186 u16 16) u74 74),(R Z959 u23 23),(R Z959 u23 23)⟩,(R Z2099 u120 120),Z3382,Z5256⟩⟩,⟨⟨⟨Z139,(R (R Z6170 u16 16) u74 74),Z139,Z139⟩,⟨Z1323,(R Z7432 u88 88),Z1323,Z1323⟩,(R u113 Z2512 113),Z4076⟩,⟨⟨Z354,(R (R Z6534 u30 30) u92 92),Z354,Z354⟩,⟨(R Z1622 u87 87),(R Z7679 u88 88),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R Z2781 u120 120),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨(R u109 Z659 109),Z6942,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1972,(R u109 Z3134 109),(R (R (R Z5108 u23 23) u78 78) u87 87)⟩,⟨⟨Z997,(R (R Z7239 u30 30) u74 74),Z997,Z997⟩,(R u43 Z2222 43),Z3493,(R (R Z5527 u23 23) u87 87)⟩⟩,⟨⟨⟨Z178,(R (R Z6258 u16 16) u30 30),Z178,Z178⟩,⟨(R Z1410 u92 92),(R Z7507 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2549 113),(R Z4182 u78 78)⟩,⟨⟨Z388,Z6616,Z388,Z388⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7739 u30 30) u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u56 Z2844 56),(R Z4909 u78 78)⟩,⟨⟨Z774,Z6988,Z774,Z774⟩,(R Z2021 u47 47),(R u128 Z3199 128),(R Z5137 u78 78)⟩,⟨⟨Z1031,(R (R Z7295 u16 16) u88 88),Z1031,Z1031⟩,(R u43 Z2246 43),Z3618,(R (R Z5567 u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17181 ok17181)
