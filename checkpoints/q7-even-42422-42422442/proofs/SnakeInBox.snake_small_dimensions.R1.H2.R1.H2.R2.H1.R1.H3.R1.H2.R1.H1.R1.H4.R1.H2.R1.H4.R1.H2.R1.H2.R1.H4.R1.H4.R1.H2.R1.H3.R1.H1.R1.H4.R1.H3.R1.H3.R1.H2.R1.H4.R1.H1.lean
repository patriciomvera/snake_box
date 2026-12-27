import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s44322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 1117002669690388552) (lf 15637717129) (lf 15637717129)) (node (lf 12249124504285601103884) (lf 7600977402648716738632) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943787) (lf 140746615652360) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370119) (lf 3424597) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176731336846) (lf 9150296712871999160344) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1098995421161226388) (lf 9298240000213807661152) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419363565) (lf 1153011674492731412) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 1080958479173025822) (lf 12819259563) (lf 12819259563)) (node (lf 8389402717) (lf 1004410478975811604) (lf 8389402717) (lf 8389402717)) (node (lf 974951) (lf 140748494700580) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 927853684967718988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 116012436815920) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250849) (lf 114361960480828) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1597579) (lf 3227955) (lf 1597579) (lf 1597579)) (node (lf 1342130965958639626) (lf 1117004865827602499) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12322920488879339946054) (lf 954873080621727816) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057873101) (lf 114359947853836) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 1378164161560985618) (lf 7822284261949826400280) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1728663) (lf 1004399483054063624) (lf 1728663) (lf 1728663)) (node (lf 141303419117745) (lf 1062939682751217700) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220741) (lf 878288798956634136) (lf 1220741) (lf 1220741)) (node (lf 69823350956063) (lf 8265042151815214858270) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818520) (lf 134154579869812) (lf 193520556818520) (lf 193520556818520)) (node (lf 141303956283609) (lf 936845490925207594) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 106113677910169) (lf 123156845821987) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 1135023665873649748) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 129756532932668) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 8707746012778725933118) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1117009268907638868) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 9298113888429124780108) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368015970476) (lf 1153051256375050252) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080497675) (lf 3244397) (lf 2080497675) (lf 2080497675)) (node (lf 134152768077972) (lf 8265060162915189489688) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120901705) (lf 1004392886252634124) (lf 8120901705) (lf 8120901705)) (node (lf 9224480056519836713138) (lf 1062950677867495480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 927848735823216664) (lf 1253401) (lf 1253401)) (node (lf 141300197744801) (lf 8265096195010743402526) (lf 141300197744801) (lf 141300197744801)) (node (lf 106994141370981130044981282) (lf 140751649669156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599019) (lf 114361020940336) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351717) (lf 900825483422728227) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 8855337980866691924032) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040712) (lf 1071984269629177960) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440913) (lf 1071986467645800556) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 4765048839) (lf 4765048839)) (node (lf 16040583345) (lf 1135039060579942512) (lf 16040583345) (lf 16040583345)) (node (lf 942163) (lf 1008919574685155406) (lf 942163) (lf 942163)) (node (lf 132507192058063) (lf 1153022669206519822) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288457225) (lf 3178869) (lf 3288457225) (lf 3288457225)) (node (lf 11437512784544570589206) (lf 8855446045267516456984) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 761883) (lf 1004392886386851854) (lf 761883) (lf 761883)) (node (lf 139104933028069) (lf 129756332032108) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119307817394313) (lf 94568940027934) (lf 119307817394313) (lf 119307817394313)) (node (lf 1663171) (lf 918839888643194944) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 950367284923760682) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140754468946164) (lf 1153055656837546032) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 15503515783) (lf 1116999922857476160) (lf 15503515783) (lf 15503515783)) (node (lf 13893214411) (lf 927847084810944576) (lf 13893214411) (lf 13893214411)) (node (lf 16712016073) (lf 1062937482117349384) (lf 16712016073) (lf 16712016073)) (lf 3244315)))) (node (node (node (node (lf 155655) (lf 3244331) (lf 155655) (lf 155655)) (node (lf 15637880969) (lf 1135017070347386952) (lf 15637880969) (lf 15637880969)) (node (lf 112713566560397) (lf 9298077857433082495048) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930667) (lf 9002893888271801679880) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490004101) (lf 3359063) (lf 13490004101) (lf 13490004101)) (node (lf 167133284139057) (lf 900814493675225112) (lf 167133284139057) (lf 167133284139057)) (node (lf 778263) (lf 1135030259856408672) (lf 778263) (lf 778263)) (node (lf 132507192074449) (lf 1153018271562596372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981044251920580612) (lf 3359103) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12752142506) (lf 7379562407478526738462) (lf 12752142506) (lf 12752142506)) (node (lf 794719) (lf 122606553661476) (lf 794719) (lf 794719)) (node (lf 2039929) (lf 1062963872275464228) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777367054) (lf 107212987940894) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 1117004869317623884) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1099000916437008432) (lf 16443547813) (lf 16443547813)) (node (lf 1157563659344281824) (lf 1062957271447273532) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 112163273293900) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 1008916276150272072) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 6494019602851450667020) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 909820592747806859) (lf 3195235) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12416606373) (lf 9298023787849274884120) (lf 12416606373) (lf 12416606373)) (node (lf 2023623) (lf 114358336774152) (lf 2023623) (lf 2023623)) (node (lf 9445818464107209818288) (lf 140748629737510) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237015) (lf 107213927677976) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 900806795349000222) (lf 12953575583) (lf 12953575583)) (node (lf 141302345375905) (lf 17181696160) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445854497302812360888) (lf 936856486041649194) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15100813465) (lf 131952939393136) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745221) (lf 1135030262943416416) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 17181597756) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 1153049060707205182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 116561319805012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353743) (lf 9298167931624653324364) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574827) (lf 792721504877281294) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5301854223) (lf 3211631) (lf 5301854223) (lf 5301854223)) (node (lf 3825623079) (lf 918817895323631640) (lf 3825623079) (lf 3825623079)) (node (lf 14564368585) (lf 1004403881369075724) (lf 14564368585) (lf 14564368585)) (node (lf 68727329415253) (lf 129753110380604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10330428896601853558792) (lf 1008895936929988632) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197630113) (lf 954849990877544478) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876163) (lf 1004399485067329574) (lf 1876163) (lf 1876163)) (node (lf 2072701) (lf 8707718983484380266544) (lf 2072701) (lf 2072701))) (node (node (lf 1315106069256880132) (lf 918839888039215168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311039013001) (lf 7600977398250670227520) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803303) (lf 140753461993582) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178773) (lf 1153051262549065832) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 16040419495) (lf 136350381621368) (lf 16040419495) (lf 16040419495)) (node (lf 1728659) (lf 1117005965742243918) (lf 1728659) (lf 1728659)) (node (lf 16040911055) (lf 1153029266276384782) (lf 16040911055) (lf 16040911055))) (node (node (lf 149536802717708) (lf 3342709) (lf 149536802717708) (lf 149536802717708)) (node (lf 8120705081) (lf 9150666008041444212760) (lf 8120705081) (lf 8120705081)) (node (lf 679963) (lf 1004399483456716814) (lf 679963) (lf 679963)) (node (lf 16712114405) (lf 1062977066146562152) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822186296669536392) (lf 864780749256523806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734143692805) (lf 1080969475228827712) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 1044951123436044330) (lf 7047258181) (lf 7047258181)) (node (lf 69827243663423) (lf 140749836877880) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 15637733541) (lf 105564056043584) (lf 15637733541) (lf 15637733541)) (node (lf 13893197963) (lf 9298113881832055013440) (lf 13893197963) (lf 13893197963)) (node (lf 8255283307) (lf 936838891573641224) (lf 8255283307) (lf 8255283307)) (lf 3473695)))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1138821) (lf 1138821)) (node (lf 1044936279761125512) (lf 109964250038344) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130306155323533) (lf 8855365006862502707272) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722662989) (lf 1071971069651173384) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1006739467) (lf 3539287) (lf 1006739467) (lf 1006739467)) (node (lf 1581233) (lf 1008900884732313624) (lf 1581233) (lf 1581233)) (node (lf 103367511432038938879508502) (lf 1135043453995942008) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856721) (lf 140747420958740) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876947) (lf 3473791) (lf 10268876947) (lf 10268876947)) (node (lf 137451705614506) (lf 8265006123018195828766) (lf 137451705614506) (lf 137451705614506)) (node (lf 1843423) (lf 122607358967856) (lf 1843423) (lf 1843423)) (node (lf 13872496543863466164312) (lf 936845490656772134) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 999887088878010510) (lf 107215270019136) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 6912860231) (lf 1008919577772163150) (lf 6912860231) (lf 6912860231)) (node (lf 7986815079) (lf 1071979318806954034) (lf 7986815079) (lf 7986815079)) (node (lf 1157561459784024256) (lf 1062977062656868412) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1409392645) (lf 3178813) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1117005968225271886) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 9298276015816687157320) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 936849886958518284) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1207006482449645572) (lf 3342691) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443138213) (lf 7822320290746845429784) (lf 16443138213) (lf 16443138213)) (node (lf 1777753) (lf 1044957718224109576) (lf 1777753) (lf 1777753)) (node (lf 8255348851) (lf 140748898172970) (lf 8255348851) (lf 8255348851))) (node (node (lf 2080563207) (lf 900803493189935128) (lf 2080563207) (lf 2080563207)) (node (lf 35738356260913) (lf 9150503881753393463326) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564843680) (lf 1004399484933111844) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445854496202495295672) (lf 1153049059365027882) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 303139) (lf 136350985551939) (lf 303139) (lf 303139)) (node (lf 12101532526851584983048) (lf 131952939090032) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66528037642343) (lf 122609506697278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293449) (lf 140751448604740) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879669927) (lf 1080987068958376032) (lf 11879669927) (lf 11879669927)) (node (lf 132506252353737) (lf 1080976069211586636) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574799) (lf 882793497424855054) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892706443) (lf 3408241) (lf 13892706443) (lf 13892706443)) (node (lf 3825524759) (lf 9150512885654113337368) (lf 3825524759) (lf 3825524759)) (node (lf 16711950553) (lf 1004410478438940684) (lf 16711950553) (lf 16711950553)) (node (lf 68727329300565) (lf 1062953976402378814) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330573028832560988168) (lf 1080971123154092056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1153027620231053472) (lf 1008893186406088734) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892547) (lf 1071979318001647654) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675216444) (lf 1044949474571255856) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351813) (lf 954868685058244672) (lf 1351813) (lf 1351813)) (node (lf 8560226109437932765320) (lf 9150503900445091135552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 720654014831771656) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293461) (lf 1153055660864077932) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3539277) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819161231) (lf 774706007527112728) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726248130400632900) (lf 1008922873220038740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 140751448162318) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 1581241) (lf 1116976278928293912) (lf 1581241) (lf 1581241)) (node (lf 104576584825608356753915930) (lf 122609506304014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549845) (lf 140753327358060) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080595979) (lf 918841536971112478) (lf 2080595979) (lf 2080595979)) (node (lf 97926681115941660810297348) (lf 918844286689706056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1071979318270083114) (lf 7315693605) (lf 7315693605)) (node (lf 14093884494345342271550) (lf 1153029269094957112) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12416508041) (lf 927851485340483656) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 9298167925027583557696) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 936842190108573704) (lf 7449960491) (lf 7449960491)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 163830118498314) (lf 1008918479804039244) (lf 163830118498314) (lf 163830118498314)) (node (lf 1062963875027697804) (lf 8265096218100487585864) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13429734148749317144652) (lf 1153051256106614792) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 16174686381) (lf 94568201568280) (lf 16174686381) (lf 16174686381)) (node (lf 2023641) (lf 1004384089891045384) (lf 2023641) (lf 2023641)) (node (lf 132507057660081) (lf 1153051256911921172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253525) (lf 138551552344099) (lf 1253525) (lf 1253525)) (node (lf 173731159212093) (lf 864777998329970718) (lf 173731159212093) (lf 173731159212093)) (node (lf 1585320401457348696) (lf 122608298491966) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496542763149099064) (lf 8707745999584586399782) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 999903581552427150) (lf 113261241720910) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15503794375) (lf 113261241417806) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 140751649833016) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 140753326932028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1008922875703066708) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297806) (lf 927853681880711244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127393965) (lf 936856484028383244) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472325) (lf 3309929) (lf 13758472325) (lf 13758472325)) (node (lf 16443187349) (lf 9298059816646293913624) (lf 16443187349) (lf 16443187349)) (node (lf 5973385241) (lf 140751649439752) (lf 5973385241) (lf 5973385241)) (node (lf 16846332147) (lf 1044931881311469616) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893319) (lf 918823944382414872) (lf 10268893319) (lf 10268893319)) (node (lf 1441187619047702576) (lf 8855364983772758523934) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942181) (lf 116012436717604) (lf 942181) (lf 942181)) (node (lf 8389615723) (lf 1153019372953288752) (lf 8389615723) (lf 8389615723))) (node (node (lf 1351843) (lf 11543756835) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 7527172407557188288576) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 1099000917779185732) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326221) (lf 1153055658179723332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 12819243175) (lf 1135030264486920288) (lf 12819243175) (lf 12819243175)) (node (lf 1080987069898670280) (lf 9150539936938691559502) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13503584177088541540430) (lf 140748226936846) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 13892837519) (lf 3506545) (lf 13892837519) (lf 13892837519)) (node (lf 11437260579666500304918) (lf 8855392002071987912728) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 16711884953) (lf 1099000914021089292) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028083) (lf 1062957274937262148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715631349911) (lf 1135014318682636312) (lf 101715631349911) (lf 101715631349911)) (node (lf 581699) (lf 9298275992726942973982) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 950357389318963242) (lf 1925283) (lf 1925283)) (node (lf 141304224768237) (lf 140751448440880) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1368103) (lf 1080969471201902627) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8265069192104676802624) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 792721504474628104) (lf 15638241481) (lf 15638241481)) (lf 3424537))) (node (node (node (lf 1677795333) (lf 3457359) (lf 1677795333) (lf 1677795333)) (node (lf 855780697633505422) (lf 7600770210677578252312) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 134704470204565) (lf 9298276022413756923988) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171696) (lf 1153055654555844622) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 2039993) (lf 918828892587393054) (lf 2039993) (lf 2039993)) (node (lf 2056395) (lf 140752454795278) (lf 2056395) (lf 2056395)) (node (lf 8523817079) (lf 1153018272636338212) (lf 8523817079) (lf 8523817079))) (node (node (lf 1310868) (lf 1008913529518686238) (lf 1310868) (lf 1310868)) (node (lf 125908377215173) (lf 1080973873275338824) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 140752455024682) (lf 15906709733) (lf 15906709733)) (node (lf 141304224751809) (lf 1153049060304551992) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11879620745) (lf 1008916278633300040) (lf 11879620745) (lf 11879620745)) (node (lf 12249052438445024641036) (lf 1080969472141819968) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726091) (lf 936849886690082824) (lf 15906726091) (lf 15906726091)) (lf 3326245))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 12416589961) (lf 1117002666804314179) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082885) (lf 7822338331533634011208) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 7231979435594699227144) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004103) (lf 3473749) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176328683662) (lf 9297870665461944008728) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 729159) (lf 1080987064327864416) (lf 729159) (lf 729159)) (node (lf 132507192107217) (lf 936839991890591764) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 16845889715) (lf 1116987276192055326) (lf 16845889715) (lf 16845889715)) (node (lf 6241820749) (lf 122609506353172) (lf 6241820749) (lf 6241820749)) (node (lf 16712130803) (lf 1153025969217847332) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960965571011592206) (lf 1134996726899245086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 954875282731991116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 122609506582576) (lf 15906676933) (lf 15906676933)) (node (lf 141303956250817) (lf 1062953972912341052) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597587) (lf 3277107) (lf 1597587) (lf 1597587)) (node (lf 1417387) (lf 1117004870861127756) (lf 1417387) (lf 1417387)) (node (lf 12322848423038629232654) (lf 8855446071655795523656) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057873069) (lf 140748226920460) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 1466515) (lf 8265006119719660945432) (lf 1466515) (lf 1466515)) (node (lf 1827015) (lf 122604673794056) (lf 1827015) (lf 1827015)) (node (lf 9445818464107210014928) (lf 140748495519780) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295408773) (lf 94568200822808) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 8855337962174994251806) (lf 8523341855) (lf 8523341855)) (node (lf 141302345441489) (lf 17181179987) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956283577) (lf 1153018273038991402) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 123705863954585) (lf 123156846370912) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259987013) (lf 116559776301140) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 129757338239036) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 1062963874020294718) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 1135023665269669972) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 954875279644983372) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298226494919463764140) (lf 1153052355886694412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5301723147) (lf 3309933) (lf 5301723147) (lf 5301723147)) (node (lf 134152365310100) (lf 8855355973274968883224) (lf 134152365310100) (lf 134152365310100)) (node (lf 5973286937) (lf 1004393985764278284) (lf 5973286937) (lf 5973286937)) (node (lf 2007157) (lf 1098979474886524984) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 954852741401444376) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288670369) (lf 8855392005370522796062) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892581) (lf 140752454975524) (lf 1892581) (lf 1892581)) (node (lf 2072827) (lf 1062946276330930224) (lf 2072827) (lf 2072827))) (node (node (lf 160531180961796) (lf 900825489529700416) (lf 160531180961796) (lf 160531180961796)) (node (lf 119310502109321) (lf 9150485886046581620800) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196222757368004680) (lf 1099005867393450088) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457297) (lf 140753327751276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 9597689991) (lf 9597689991)) (node (lf 16040468623) (lf 131954482593904) (lf 16040468623) (lf 16040468623)) (node (lf 1745107) (lf 9150666037728258162766) (lf 1745107) (lf 1745107)) (node (lf 16175194343) (lf 1062927584633257998) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288440841) (lf 3195253) (lf 3288440841) (lf 3288440841)) (node (lf 11437512784544167936022) (lf 9150593950447406153752) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 778315) (lf 1004393985898496014) (lf 778315) (lf 778315)) (node (lf 139104933028053) (lf 130855843659886) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6789122479188201341064) (lf 94568603738142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 927847087897952320) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1004410480452206634) (lf 1876069) (lf 1876069)) (node (lf 140754468946156) (lf 140749434224690) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 11879637157) (lf 1135012670153392192) (lf 11879637157) (lf 11879637157)) (node (lf 15772262603) (lf 8265096213702441074752) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 1071944681372106760) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359007)))) (node (node (node (node (lf 155659) (lf 3260715) (lf 155659) (lf 155659)) (node (lf 828759099600830600) (lf 109959619084323) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886871693) (lf 918844283602698312) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722712141) (lf 1153029265873731592) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 1450157) (lf 918828892184739864) (lf 1450157) (lf 1450157)) (node (lf 974919) (lf 9298276037806919712880) (lf 974919) (lf 974919)) (node (lf 141303419363537) (lf 936849887495389204) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1243039678052057092) (lf 3383707) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16778772658) (lf 7527136360068471586846) (lf 16778772658) (lf 16778772658)) (node (lf 778319) (lf 122606687879206) (lf 778319) (lf 778319)) (node (lf 66528440393785) (lf 140751448342564) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88521357582479) (lf 105564659515427) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302198343) (lf 1135019267827138636) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 140751649767472) (lf 15369543845) (lf 15369543845)) (node (lf 1157563659344281792) (lf 140750642249788) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 954876383787122766) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967755) (lf 9150666034429723279432) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823949) (lf 1153014972490792972) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 864774699795087384) (lf 12416606357) (lf 12416606357)) (node (lf 1630359) (lf 116012436488200) (lf 1630359) (lf 1630359)) (node (lf 9445818464106941382832) (lf 792727003643379754) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2080579607) (lf 864774695634100248) (lf 2080579607) (lf 2080579607)) (node (lf 1564831) (lf 7822338308443889827870) (lf 1564831) (lf 1564831)) (node (lf 1153045214564909264) (lf 1004393987374891044) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9445854497302812229816) (lf 1153029268155433002) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15101075617) (lf 131954482970736) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 123156846067808) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 17180647484) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 1153051259730493502) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 1080987063388209187) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556937) (lf 1008918475173527628) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856929871) (lf 801728704132038670) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9961593097067773902854) (lf 3285391) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825623063) (lf 7822347312344609701912) (lf 3825623063) (lf 3825623063)) (node (lf 16711885013) (lf 122604942229516) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867109) (lf 130852622024764) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330573011789929414664) (lf 1008889885857701912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 869299194036617376) (lf 8855446048566051340318) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876131) (lf 122609506500646) (lf 1876131) (lf 1876131)) (node (lf 68727329366077) (lf 1153025970023153712) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1315106069256880132) (lf 918841539252813888) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107132035209) (lf 7822338327135587500096) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 140753462091886) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195157) (lf 1153052362060709992) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 10134610055) (lf 10134610055)) (node (lf 12819193999) (lf 136352529105016) (lf 12819193999) (lf 12819193999)) (node (lf 1744981) (lf 1135020364251758670) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796814) (lf 1062963870799069198) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149536802717704) (lf 3252619) (lf 149536802717704) (lf 149536802717704)) (node (lf 8120639513) (lf 9298239960631389061144) (lf 8120639513) (lf 8120639513)) (node (lf 1007691) (lf 1004403881503293454) (lf 1007691) (lf 1007691)) (node (lf 16712114389) (lf 140753058922600) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822190145161576584) (lf 864777994370547742) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 55531042086981) (lf 1116998272247857216) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 1044957720505810986) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902529118) (lf 1153025970560024632) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416589991) (lf 105561572532288) (lf 12416589991) (lf 12416589991)) (node (lf 8634004080183119200394) (lf 954868682575216704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 1153011673687425032) (lf 7315742795) (lf 7315742795)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 1044936280432230536) (lf 954875282128011340) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 130305886822541) (lf 9150512912042392404040) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 1098992667415445512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1812045835) (lf 3359067) (lf 1812045835) (lf 1812045835)) (node (lf 1974449) (lf 1080958478770372632) (lf 1974449) (lf 1974449)) (node (lf 1777875) (lf 116009886015530) (lf 1777875) (lf 1777875)) (node (lf 132507057856689) (lf 936853186030321684) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220755) (lf 3506559) (lf 1220755) (lf 1220755)) (node (lf 21206925373) (lf 8855301933377975222302) (lf 21206925373) (lf 21206925373)) (node (lf 1827023) (lf 122607895838776) (lf 1827023) (lf 1827023)) (node (lf 13872496543863466164280) (lf 1153018272770555942) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 999903581619609750) (lf 109962706837576) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5302181895) (lf 1080977171810222158) (lf 5302181895) (lf 5302181895)) (node (lf 7047274567) (lf 116012436881464) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 140753058463804) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2483134469) (lf 3195197) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1117005970372755534) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532717199) (lf 1117002667207360584) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 114358605021196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988683) (lf 3178857) (lf 11610988683) (lf 11610988683)) (node (lf 16443138197) (lf 8265042148516679974936) (lf 16443138197) (lf 16443138197)) (node (lf 6510288981) (lf 1071979315988381704) (lf 6510288981) (lf 6510288981)) (node (lf 7852679219) (lf 801737501433020464) (lf 7852679219) (lf 7852679219))) (node (node (lf 253975) (lf 900809545872900120) (lf 253975) (lf 253975)) (node (lf 35738356228145) (lf 9298077834343338311710) (lf 35738356228145) (lf 35738356228145)) (node (lf 9445746397715736690848) (lf 1004403882979688484) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2056315) (lf 1153051258388316202) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 136352529481848) (lf 319523) (lf 319523)) (node (lf 12101532535098123534344) (lf 1135043457082949752) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129454243913) (lf 1071979319612260414) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178765) (lf 1153049061109858372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 12819243179) (lf 1117015863829921888) (lf 12819243179) (lf 12819243179)) (node (lf 1008921229322191048) (lf 9298276018015710412876) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13503584177088541573222) (lf 114359947870222) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671480967) (lf 3441009) (lf 10671480967) (lf 10671480967)) (node (lf 7986421799) (lf 9298086838244058185752) (lf 7986421799) (lf 7986421799)) (node (lf 15101272217) (lf 122609506287628) (lf 15101272217) (lf 15101272217)) (node (lf 13724936103172250681444) (lf 140750240350270) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330573028832560971784) (lf 1116982327987077144) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1153027619828400288) (lf 9150666011339979096094) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892515) (lf 140752454991910) (lf 1892515) (lf 1892515)) (node (lf 14020088513050138345532) (lf 1062963873080770608) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1876133) (lf 954870336271843392) (lf 1876133) (lf 1876133)) (node (lf 8560262138234951729288) (lf 9298077853035035983936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 936826796945555464) (lf 16175145189) (lf 16175145189)) (node (lf 3326229) (lf 1153055660998295662) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 16040583335) (lf 7084261376612771282968) (lf 16040583335) (lf 16040583335)) (node (lf 102762089264516544363790356) (lf 9150666041026793046100) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 9003056021156922195982) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 12953526425) (lf 1134990677437808664) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 1044957718626762766) (lf 2056415) (lf 2056415)) (node (lf 16443547861) (lf 140753461575790) (lf 16443547861) (lf 16443547861))) (node (node (lf 1270031589404983306) (lf 927848736225869854) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 97926681115943859833552900) (lf 927851485944463432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1098994318964588586) (lf 7852564549) (lf 7852564549)) (node (lf 115457101795695841518534718) (lf 1062963873617641528) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637880999) (lf 927851479636181059) (lf 15637880999) (lf 15637880999)) (node (lf 59929625468997) (lf 1008911878103760960) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 936845488643506184) (lf 7181262891) (lf 7181262891)) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (node (lf 163834346430498) (lf 1080976073842098252) (lf 163834346430498) (lf 163834346430498)) (node (lf 1062962225558880396) (lf 8855392028460266979400) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788191944845590604) (lf 1153055654153191432) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2885902347) (lf 3408225) (lf 2885902347) (lf 2885902347)) (node (lf 132504104607917) (lf 7379562404179991855128) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777815) (lf 116009215262728) (lf 1777815) (lf 1777815)) (node (lf 141303419314385) (lf 1153052356423565332) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295441557) (lf 711652306357305368) (lf 14295441557) (lf 14295441557)) (node (lf 1564735) (lf 7527172388865490616350) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 14966980768) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956300021) (lf 1153029267886997542) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10805829785) (lf 113262785298510) (lf 10805829785) (lf 10805829785)) (node (lf 13490512007) (lf 1008922876307046484) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 140752455139384) (lf 7986798631) (lf 7986798631)) (node (lf 3227907) (lf 140753461166140) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3326269) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 1008922877850550356) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125265038) (lf 8265096220299510841420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167116) (lf 1062963870664851468) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758734477) (lf 3342697) (lf 13758734477) (lf 13758734477)) (node (lf 16443023509) (lf 900803496814116888) (lf 16443023509) (lf 16443023509)) (node (lf 6510288969) (lf 1004380791624548364) (lf 6510288969) (lf 6510288969)) (node (lf 16443662515) (lf 1062946279820984368) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 918841536568459288) (lf 10671546515) (lf 10671546515)) (node (lf 1441187619047669808) (lf 9150512888952648220702) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876647) (lf 122609506484260) (lf 876647) (lf 876647)) (node (lf 8523833459) (lf 936849889374437424) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368227) (lf 11544060030) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 7600959383852160712768) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500738633) (lf 140751649931332) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293455) (lf 1062977069367787624) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 2617368583) (lf 2617368583)) (node (lf 11879637135) (lf 123156242088032) (lf 11879637135) (lf 11879637135)) (node (lf 1080987069898653896) (lf 9298113889528636407886) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503584176538450182222) (lf 1153011674090078222) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 927828394254614662) (lf 3539313) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11437512784544570687526) (lf 9150539907251877609496) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 9150593986187708924056) (lf 140752454778892) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114419) (lf 1071964474192019524) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520954912905) (lf 89620399243288) (lf 88520954912905) (lf 88520954912905)) (node (lf 614467) (lf 1116979577463177246) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 950360687853895722) (lf 1990851) (lf 1990851)) (node (lf 139105067245805) (lf 1153049059767681072) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1324114368157466630) (lf 1080969471201927232) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302231115) (lf 8855365002464456196160) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 87970057519112) (lf 136905372803273) (lf 136905372803273)) (lf 3473689))) (node (node (node (lf 4899151881) (lf 3539279) (lf 4899151881) (lf 4899151881)) (node (lf 1071961176731369638) (lf 7822131139562495524888) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1098997070630109380) (lf 1117009264277127252) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1657386792662138928) (lf 792721505279934484) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 927836091842150430) (lf 16711622809) (lf 16711622809)) (node (lf 137453853360330) (lf 950352989795991572) (lf 137453853360330) (lf 137453853360330)) (node (lf 991351) (lf 9002839860469435924516) (lf 991351) (lf 991351))) (node (node (lf 1310860) (lf 1080953531370700830) (lf 1310860) (lf 1310860)) (node (lf 117111478853765) (lf 1117002670294368328) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1004407182319927344) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686305) (lf 1153051259327840312) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15637815461) (lf 1008916280780783688) (lf 15637815461) (lf 15637815461)) (node (lf 12249124496039062568972) (lf 9298276011418640646208) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726059) (lf 1153022668803866632) (lf 15906726059) (lf 15906726059)) (lf 3162407))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 15637881009) (lf 1117002671837872200) (lf 15637881009) (lf 15637881009)) (node (lf 114912724082829) (lf 8265060189303468556360) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 936853185225015304) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268778629) (lf 3490133) (lf 10268778629) (lf 10268778629)) (node (lf 1450033) (lf 711652312464211992) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 9298276029010826690656) (lf 974937) (lf 974937)) (node (lf 132507192107185) (lf 936842190913880084) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46730922074117) (lf 3441021) (lf 46730922074117) (lf 46730922074117)) (node (lf 16845889707) (lf 1135001674701570078) (lf 16845889707) (lf 16845889707)) (node (lf 8389369941) (lf 1044957719029415956) (lf 8389369941) (lf 8389369941)) (node (lf 16712130791) (lf 936856485638996004) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777399830) (lf 1135014319085289502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 1008918478260535372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1062972119417978928) (lf 15906676901) (lf 15906676901)) (node (lf 141303956119745) (lf 140750239547452) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1135019269370642508) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879339945998) (lf 9150593976835685220424) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127639757) (lf 936838891842076684) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 1990835) (lf 8855301930079440338968) (lf 1990835) (lf 1990835)) (node (lf 2023647) (lf 1004407179635572744) (lf 2023647) (lf 2023647)) (node (lf 9445818464107210014896) (lf 114360350670886) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1745045) (lf 94568939978776) (lf 1745045) (lf 1745045)) (node (lf 1581247) (lf 9150485867354883948574) (lf 1581247) (lf 1581247)) (node (lf 123709622460577) (lf 17181597856) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303956185273) (lf 1062942977796046890) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123708011454623) (lf 123156845822019) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 1080987067414872160) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 130856849883196) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 1098992671039324222) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 1135023667417153620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573321) (lf 8855446073854818779212) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007367613317292) (lf 1153055654421626892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080497671) (lf 3342701) (lf 2080497671) (lf 2080497671)) (node (lf 134152767963284) (lf 9150503878454858579992) (lf 134152767963284) (lf 134152767963284)) (node (lf 8120901657) (lf 950352989259120652) (lf 8120901657) (lf 8120901657)) (node (lf 68727597867123) (lf 140749837697080) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 31337759301641) (lf 954870333587488792) (lf 31337759301641) (lf 31337759301641)) (node (lf 141300197695665) (lf 9150539910550412492830) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 950352991003951142) (lf 1925349) (lf 1925349)) (node (lf 2056435) (lf 140749300006960) (lf 2056435) (lf 2056435))) (node (node (lf 160535408844834) (lf 900825483422752832) (lf 160535408844834) (lf 160535408844834)) (node (lf 128106595131529) (lf 9298059838636526469184) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860044872) (lf 140753327775852) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490065) (lf 140753461969006) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3539273) (lf 10134560903) (lf 10134560903)) (node (lf 12819194023) (lf 1135043456478969976) (lf 12819194023) (lf 12819194023)) (node (lf 1728707) (lf 1080977168723214414) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 140747018305550) (lf 16175194319) (lf 16175194319))) (node (node (lf 149534520999944) (lf 3277173) (lf 149534520999944) (lf 149534520999944)) (node (lf 1515577) (lf 9298167903037351002136) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 950352989393338382) (lf 680011) (lf 680011)) (node (lf 16980582645) (lf 134154378543220) (lf 16980582645) (lf 16980582645))) (node (node (lf 7969714099905612644488) (lf 107213927727134) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 954868685662224448) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 116012436766762) (lf 7315726437) (lf 7315726437)) (node (lf 139105000128748) (lf 1062950674377441336) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12416508069) (lf 1135014321366990912) (lf 12416508069) (lf 12416508069)) (node (lf 13758980235) (lf 8855392024062220468288) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1098966279136378888) (lf 1925227) (lf 1925227)) (lf 3408159)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936280432230564) (lf 109962102554696) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 130306155323589) (lf 7822347338732888768584) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 1044949471886901256) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 900803497552822404) (lf 3473751) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12953460909) (lf 927836091439497240) (lf 12953460909) (lf 12953460909)) (node (lf 581655) (lf 1117024657439916144) (lf 581655) (lf 581655)) (node (lf 132507191877809) (lf 114359141892116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243039678253408260) (lf 3408255) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16778772650) (lf 7600923336363444011038) (lf 16778772650) (lf 16778772650)) (node (lf 1040479) (lf 116009886548010) (lf 1040479) (lf 1040479)) (node (lf 66528440295481) (lf 1153051257985663012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 105014166282391) (lf 105564660326464) (lf 105014166282391) (lf 105014166282391)) (node (lf 6912811079) (lf 112161729790028) (lf 6912811079) (lf 6912811079)) (node (lf 1892455) (lf 140752455073840) (lf 1892455) (lf 1892455)) (node (lf 1157563659344150720) (lf 129756331606076) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 1400971) (lf 1008919579315667022) (lf 1400971) (lf 1400971)) (node (lf 114912858267791) (lf 9298239987019668127816) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 936845488911941644) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5167489035) (lf 3260771) (lf 5167489035) (lf 5167489035)) (node (lf 16443187379) (lf 7527172385566955733016) (lf 16443187379) (lf 16443187379)) (node (lf 2023575) (lf 114358336872456) (lf 2023575) (lf 2023575)) (node (lf 9445818463007429755056) (lf 114360619106346) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 204823) (lf 864774695835664408) (lf 204823) (lf 204823)) (node (lf 1581121) (lf 8265060166213724373022) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 950352990869733412) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9187586568371679461560) (lf 1062963872678117418) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 123708011454617) (lf 136350985551907) (lf 123708011454617) (lf 123708011454617)) (node (lf 12101532535098123534404) (lf 1117024660526923888) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9076870068535266164902) (lf 17181696060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 1153052359242137662) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 1080987066810892384) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579145) (lf 9150666036628746534988) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574823) (lf 828750301896310798) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671480971) (lf 3342703) (lf 10671480971) (lf 10671480971)) (node (lf 4228325415) (lf 8265069170114444247064) (lf 4228325415) (lf 4228325415)) (node (lf 14564368537) (lf 950363984375562252) (lf 14564368537) (lf 14564368537)) (node (lf 68727597867093) (lf 17181179964) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028832560988180) (lf 1008913529116033048) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1153027620231119024) (lf 9150593953745941037086) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925351) (lf 1044957720237375526) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 936856486444302384) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1417381) (lf 927847087293972544) (lf 1417381) (lf 1417381)) (node (lf 8560262142083443769540) (lf 8265060184905422045248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016103) (lf 936825697433911304) (lf 16712016103) (lf 16712016103)) (node (lf 3227925) (lf 1153055660595642472) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 16040583339) (lf 138549404876924) (lf 16040583339) (lf 16040583339)) (node (lf 64327403610181) (lf 8855446078252865290324) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 1071971070053826574) (lf 1974385) (lf 1974385))) (node (node (lf 149536802701320) (lf 3375481) (lf 149536802701320) (lf 149536802701320)) (node (lf 66524816023577) (lf 1080947481909264408) (lf 66524816023577) (lf 66524816023577)) (node (lf 614427) (lf 122605076447246) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 1071986464424575084) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7969822190145161560200) (lf 878307491057238046) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412128261) (lf 1135012670757371968) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 1062965521945559082) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902398014) (lf 936856486981173304) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879637129) (lf 107215269642304) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 8855446067257749012544) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 7231871349203642138632) (lf 7315742763) (lf 7315742763)) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 1044936280432214152) (lf 954875284275494988) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1062963875027697860) (lf 9298086864632337252424) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68726792429645) (lf 140751448113160) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2885787659) (lf 3391835) (lf 2885787659) (lf 2885787659)) (node (lf 16174817457) (lf 1116987275789402136) (lf 16174817457) (lf 16174817457)) (node (lf 1827033) (lf 1004379691844468744) (lf 1827033) (lf 1827033)) (node (lf 141303419347153) (lf 936856484565254164) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295408787) (lf 3539327) (lf 14295408787) (lf 14295408787)) (node (lf 173731159212093) (lf 9150449838557864919070) (lf 173731159212093) (lf 173731159212093)) (node (lf 1826975) (lf 14161281084) (lf 1826975) (lf 1826975)) (node (lf 13872496543863466033208) (lf 1062940778772791334) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 999903581619609742) (lf 109964250415176) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 98531217785703672605851654) (lf 1117005968829251662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 122609506648120) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 1071986461069115452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3244349) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 1135020368882270286) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 1135017065716875336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 1062926485121630220) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 3211625) (lf 13758472331) (lf 13758472331)) (node (lf 12416491669) (lf 8855337958876459368472) (lf 12416491669) (lf 12416491669)) (node (lf 5973385289) (lf 1099000913752653832) (lf 5973385289) (lf 5973385289)) (node (lf 111830139851395719213236274) (lf 882802294725836848) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10268893331) (lf 900803493190197272) (lf 10268893331) (lf 10268893331)) (node (lf 35738222010417) (lf 918821193858514974) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 122606552842276) (lf 843877) (lf 843877)) (node (lf 8523849851) (lf 1153055656434892842) (lf 8523849851) (lf 8523849851))) (node (node (lf 352291) (lf 138550009159804) (lf 352291) (lf 352291)) (node (lf 12101532535098123517960) (lf 136350985601144) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500755017) (lf 140752455188542) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244301) (lf 1153051260133146692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 11879669903) (lf 1117015865977405536) (lf 11879669903) (lf 11879669903)) (node (lf 1080978823360118984) (lf 1117004866230616140) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13503521126143666995278) (lf 1071944681774759950) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 113810124955783) (lf 3457393) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228276263) (lf 927825094578389016) (lf 4228276263) (lf 4228276263)) (node (lf 16711885001) (lf 1044957718492545036) (lf 16711885001) (lf 16711885001)) (node (lf 13724936101522781798484) (lf 114362363936836) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88520954929301) (lf 1116999920173121560) (lf 88520954929301) (lf 88520954929301)) (node (lf 1597507) (lf 9298239963929923944478) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 950356289807319082) (lf 1990891) (lf 1990891)) (node (lf 14020088509751603462204) (lf 1071971072335527984) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11611185285) (lf 1008911880586788928) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443769480) (lf 918839885556187200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 1152999579059339272) (lf 136904835899593) (lf 136904835899593)) (lf 3375385))) (node (node (node (lf 1677795335) (lf 3408207) (lf 1677795335) (lf 1677795335)) (node (lf 16040386703) (lf 7379409281792660979736) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632852) (lf 9298239993616737894484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 1153051256509267982) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (node (lf 16711688377) (lf 864785697058848798) (lf 16711688377) (lf 16711688377)) (node (lf 1728715) (lf 1062972117136277518) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 140753864228980) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10805747853) (lf 954870333990141982) (lf 10805747853) (lf 10805747853)) (node (lf 117111747322053) (lf 954873083708735560) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1099000916034355242) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751857) (lf 1098992670636671032) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15637733513) (lf 954873083104755784) (lf 15637733513) (lf 15637733513)) (node (lf 59928551661581) (lf 9150666030031676768320) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1153018270757289992) (lf 16040960235) (lf 16040960235)) (lf 3260709)))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 1597575) (lf 1597575)) (node (lf 1342130965958639626) (lf 1117004865827602467) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1062963875027648652) (lf 9150539933640156676168) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13429788193594314358860) (lf 936826797213990924) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 16174817457) (lf 7527136356769936703512) (lf 16174817457) (lf 16174817457)) (node (lf 1728711) (lf 950352988990685192) (lf 1728711) (lf 1728711)) (node (lf 141303419314353) (lf 792723705108496420) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268876933) (lf 734173610880778264) (lf 10268876933) (lf 10268876933)) (node (lf 4362592287) (lf 7600959365160463040542) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 129756533358700) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956300009) (lf 140751448358950) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12953329823) (lf 116559776604244) (lf 12953329823) (lf 12953329823)) (node (lf 15503843527) (lf 1080980470345105492) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 14161674300) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 140753863868476) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1080980471888609364) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092016033906830) (lf 8855392030659290234956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 140751448145932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891447050372) (lf 3178861) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101167016476820) (lf 7600977376260437671960) (lf 101167016476820) (lf 101167016476820)) (node (lf 8120967257) (lf 1004384090159480844) (lf 8120967257) (lf 8120967257)) (node (lf 16577880243) (lf 1098975076840013872) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 927825091356811288) (lf 10671546503) (lf 10671546503)) (node (lf 106115691389089) (lf 9298086841542593069086) (lf 106115691389089) (lf 106115691389089)) (node (lf 942183) (lf 1062972118612672548) (lf 942183) (lf 942183)) (node (lf 8523833451) (lf 1153022671488221232) (lf 8523833451) (lf 8523833451))) (node (node (lf 1400995) (lf 11543756867) (lf 1400995) (lf 1400995)) (node (lf 119311039013061) (lf 7822320312737077985344) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642313) (lf 140752455237700) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375377) (lf 1071984268622545000) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 4764852231) (lf 4764852231)) (node (lf 16040468647) (lf 123158389571680) (lf 16040468647) (lf 16040468647)) (node (lf 1728595) (lf 954876379156611150) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 936845489046159374) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1006739465) (lf 3391859) (lf 1006739465) (lf 1006739465)) (node (lf 11437512784544570687510) (lf 9298113859841822457880) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761931) (lf 87970460360718) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 140750643003460) (lf 16980549875) (lf 16980549875))) (node (node (lf 119307817394325) (lf 107212585287704) (lf 119307817394325) (lf 119307817394325)) (node (lf 1614019) (lf 1134993975972691998) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 116009885728810) (lf 1990819) (lf 1990819)) (node (lf 141304224719085) (lf 1153051258790969392) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368199) (lf 1080971125838446656) (lf 1368199) (lf 1368199)) (node (lf 7181279307) (lf 9150512907644345892928) (lf 7181279307) (lf 7181279307)) (node (lf 16712081641) (lf 882793497022201864) (lf 16712081641) (lf 16712081641)) (lf 3490073))) (node (node (node (lf 9740205143286557491204) (lf 3375445) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071953479747289230) (lf 8264852997332330070040) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 972894631594852500) (lf 1135023662786642004) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1657386792527921200) (lf 114359947919380) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 954857689606422558) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1004396185324437524) (lf 6510321749) (lf 6510321749)) (node (lf 974963) (lf 1153022670682914852) (lf 974963) (lf 974963))) (node (node (lf 1212556) (lf 1080971123556745246) (lf 1212556) (lf 1212556)) (node (lf 125908377247941) (lf 1135017068803883080) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 950367285326413872) (lf 15638241477) (lf 15638241477)) (node (lf 141304224686273) (lf 1153052358839484472) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 12416491657) (lf 1080973874818842696) (lf 12416491657) (lf 12416491657)) (node (lf 12249124504285601153036) (lf 1116998269160849472) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846282987) (lf 114358336585736) (lf 16846282987) (lf 16846282987)) (lf 3211559))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 90119) (lf 90119)) (node (lf 15637815433) (lf 1135017068199903304) (lf 15637815433) (lf 15637815433)) (node (lf 130305886871749) (lf 9150503904843137646664) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 936856483759947784) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370117) (lf 3539285) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583834161) (lf 864785696656195608) (lf 7583834161) (lf 7583834161)) (node (lf 729111) (lf 1117015861346893920) (lf 729111) (lf 729111)) (node (lf 141303419363561) (lf 936845489448812564) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1243006692703223812) (lf 3506557) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16845791403) (lf 94568604221470) (lf 16845791403) (lf 16845791403)) (node (lf 8389369933) (lf 116009483894820) (lf 8389369933) (lf 8389369933)) (node (lf 136356019716326) (lf 1153029267752779812) (lf 136356019716326) (lf 136356019716326))) (node (node (lf 10551960982613777399822) (lf 89620801896478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 1080976072298594380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 1071979318672736304) (lf 16443547845) (lf 16443547845)) (node (lf 141303419248833) (lf 114362363183164) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 112161125810252) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339913230) (lf 9298167929425630068808) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127639725) (lf 1153011673955860492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 9150449835259330035736) (lf 16308920467) (lf 16308920467)) (node (lf 1826967) (lf 950367282642059272) (lf 1826967) (lf 1826967)) (node (lf 8892402629997261095088) (lf 1062940782262845478) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408773) (lf 94568201084952) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 9298059819944828796958) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441441) (lf 17181179999) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445854497302812360920) (lf 140748897353770) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12953329817) (lf 123158389948512) (lf 12953329817) (lf 12953329817)) (node (lf 57729259986953) (lf 1117015864433901664) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 17180549180) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 140751448555582) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 116559172321364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595529) (lf 9150593979034708475980) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 936830095883141134) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3162479) (lf 5301723143) (lf 5301723143)) (node (lf 4228325427) (lf 9298077831044803428376) (lf 4228325427) (lf 4228325427)) (node (lf 15101272277) (lf 1004399483322499084) (lf 15101272277) (lf 15101272277)) (node (lf 66528306159701) (lf 13959954492) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 31337759285257) (lf 1008889885857439768) (lf 31337759285257) (lf 31337759285257)) (node (lf 141300197695649) (lf 9298113863140357341214) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990885) (lf 1004396186532397094) (lf 1990885) (lf 1990885)) (node (lf 2056427) (lf 936853187909369904) (lf 2056427) (lf 2056427))) (node (node (lf 1315106069256880132) (lf 900827140743299136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107668971721) (lf 900825487046672448) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196226605860028488) (lf 140753327874156) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522833) (lf 140753864622196) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 11208302727) (lf 11208302727)) (node (lf 11476983951) (lf 1135043458626453624) (lf 11476983951) (lf 11476983951)) (node (lf 1990867) (lf 9298276019115222040654) (lf 1990867) (lf 1990867)) (node (lf 16040943823) (lf 8781505941087655018510) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225005487863463944) (lf 3309941) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 4362543129) (lf 1008889887871205400) (lf 4362543129) (lf 4362543129)) (node (lf 1007699) (lf 1004396184921784334) (lf 1007699) (lf 1007699)) (node (lf 136905641205973) (lf 17181573280) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7969822190145161576596) (lf 864777994168983582) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55531042054213) (lf 1008911881190768704) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852597349) (lf 122609506533418) (lf 7852597349) (lf 7852597349)) (node (lf 140754468897004) (lf 1098979471933276216) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 11208532105) (lf 105561572507683) (lf 11208532105) (lf 11208532105)) (node (lf 15772278987) (lf 9150539929242110165056) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 140748226887688) (lf 7449976939) (lf 7449976939)) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 1044931881714614408) (lf 109959619084355) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724033677) (lf 8265069196502723313736) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930661) (lf 1062963870396416008) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1138699) (lf 3490135) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 954857689203769368) (lf 16174686381) (lf 16174686381)) (node (lf 974871) (lf 1135039055949430896) (lf 974871) (lf 974871)) (node (lf 141303419347177) (lf 1062930883168141332) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876947) (lf 3441023) (lf 10268876947) (lf 10268876947)) (node (lf 16778674346) (lf 7822284265248361283614) (lf 16778674346) (lf 16778674346)) (node (lf 778271) (lf 122606956314666) (lf 778271) (lf 778271)) (node (lf 66528306077753) (lf 1153055656032239652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014166282383) (lf 105564659540032) (lf 105014166282383) (lf 105014166282383)) (node (lf 4899528711) (lf 954876382243618894) (lf 4899528711) (lf 4899528711)) (node (lf 7449944167) (lf 1004410480989077554) (lf 7449944167) (lf 7449944167)) (node (lf 1157563658807279808) (lf 17181573180) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630585349) (lf 3309881) (lf 4630585349) (lf 4630585349)) (node (lf 1925291) (lf 1080977173353726030) (lf 1925291) (lf 1925291)) (node (lf 131405666967695) (lf 1080973870188331080) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091597) (lf 1153018271025725452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5167489029) (lf 3309923) (lf 5167489029) (lf 5167489029)) (node (lf 12013838485) (lf 7600959361861928157208) (lf 12013838485) (lf 12013838485)) (node (lf 9076798002143725928598) (lf 122609506254856) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1990771) (lf 1062942981286101034) (lf 1990771) (lf 1990771))) (node (node (lf 2080563219) (lf 878307490654584856) (lf 2080563219) (lf 2080563219)) (node (lf 35738356260921) (lf 8855355976573503766558) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214564909216) (lf 1004396186398179364) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445854497302006923448) (lf 140751448391722) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1008911880453079192) (lf 136350985904248) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12101460469257547055112) (lf 1135039059036438640) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1908841) (lf 116012436930622) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 1062963874422947908) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 1080987063388209219) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 9298239989218691383372) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856897103) (lf 855771899660582926) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 113810124955787) (lf 3375473) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228325399) (lf 8855364980474223640600) (lf 4228325399) (lf 4228325399)) (node (lf 15101272265) (lf 1004407179904008204) (lf 15101272265) (lf 15101272265)) (node (lf 66528306045013) (lf 114361961283646) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 84628054252196339615170568) (lf 1080953530968047640) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1153027620231119008) (lf 9298167906335885885470) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990887) (lf 1062972118746890278) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347516) (lf 1153029268558086192) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15369347237) (lf 927848738507571264) (lf 15369347237) (lf 15369347237)) (node (lf 7969930299079227113608) (lf 8855355995265201438784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 1152998479547695112) (lf 15638257865) (lf 15638257865)) (node (lf 3277077) (lf 1153052362329145452) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 13355835527) (lf 13355835527)) (node (lf 16040419471) (lf 138551552360572) (lf 16040419471) (lf 16040419471)) (node (lf 64327135043605) (lf 9150593983432754987092) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 1098992667818098702) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695576) (lf 9298275989428408090648) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1007643) (lf 1004407180038225934) (lf 1007643) (lf 1007643)) (node (lf 16980549861) (lf 1099008062188847212) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080595987) (lf 900827138461597726) (lf 2080595987) (lf 2080595987)) (node (lf 97926681079912863791333380) (lf 105564660023360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1071972721200316458) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544365527102) (lf 9002893914660080746552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637815463) (lf 918844288233209928) (lf 15637815463) (lf 15637815463)) (node (lf 59928551710789) (lf 9150593972437638709312) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255299691) (lf 936839991085285384) (lf 8255299691) (lf 8255299691)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3260721) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1008918477656555596) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 927851482857455688) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13429788193594314408036) (lf 1153049057083326472) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3318163) (lf 5033271307) (lf 5033271307)) (node (lf 12953460909) (lf 1135001674298916888) (lf 12953460909) (lf 12953460909)) (node (lf 1777863) (lf 1004380791356112904) (lf 1777863) (lf 1777863)) (node (lf 141303419347121) (lf 140751448211476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876933) (lf 113262784528419) (lf 10268876933) (lf 10268876933)) (node (lf 21207416893) (lf 9298023791147809767454) (lf 21207416893) (lf 21207416893)) (node (lf 1843297) (lf 14966587452) (lf 1843297) (lf 1843297)) (node (lf 13872496543862660726840) (lf 140748628918310) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191210140627843072142) (lf 112163273670732) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 1135020367338766414) (lf 13893181639) (lf 13893181639)) (node (lf 7449927751) (lf 1071979319209607224) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 1099008059235991612) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 113262784921678) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 7822347340931912024140) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 140746884087820) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988677) (lf 3228009) (lf 11610988677) (lf 11610988677)) (node (lf 16443187365) (lf 9150485864056349065240) (lf 16443187365) (lf 16443187365)) (node (lf 8120901717) (lf 140746615840776) (lf 8120901717) (lf 8120901717)) (node (lf 16577896691) (lf 114361021759536) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562903) (lf 900827138058944536) (lf 10671562903) (lf 10671562903)) (node (lf 1441187619047702584) (lf 8265069173412979130398) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 1004407181514620964) (lf 876645) (lf 876645)) (node (lf 8389615731) (lf 936846590839504944) (lf 8389615731) (lf 8389615731))) (node (node (lf 417827) (lf 138551552737404) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 138550008856700) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642341) (lf 116012436979780) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293453) (lf 1153052359644790852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 16040468651) (lf 1135030262339436640) (lf 16040468651) (lf 16040468651)) (node (lf 1080987069898670284) (lf 1135019264740130892) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13503584177088541573198) (lf 1098966279539032078) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 13892706439) (lf 3482023) (lf 13892706439) (lf 13892706439)) (node (lf 4228177943) (lf 8265096191712208519192) (lf 4228177943) (lf 4228177943)) (node (lf 14564270233) (lf 1071979316256817164) (lf 14564270233) (lf 14564270233)) (node (lf 13724936103172250566740) (lf 1044942876427747396) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88520954929289) (lf 1134996726496591896) (lf 88520954929289) (lf 88520954929289)) (node (lf 565315) (lf 1080950780444147742) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1004399485335765034) (lf 1925315) (lf 1925315)) (node (lf 141304224768245) (lf 1098992670099800112) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 15369347237) (lf 1008913531800387648) (lf 15369347237) (lf 15369347237)) (node (lf 8560262142083443753096) (lf 7822347334334842257472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016101) (lf 936830095480487944) (lf 16712016101) (lf 16712016101)) (lf 3408153))) (node (node (node (lf 4899020807) (lf 3440975) (lf 4899020807) (lf 4899020807)) (node (lf 16040583311) (lf 7526983234382605828120) (lf 16040583311) (lf 16040583311)) (node (lf 134704738771141) (lf 1080980467258097748) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657386792662171752) (lf 1153052356020912142) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (node (lf 1515673) (lf 900814494077878302) (lf 1515673) (lf 1515673)) (node (lf 2056403) (lf 1071979316391034894) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 936845490522554404) (lf 2023543) (lf 2023543))) (node (node (lf 10738630796) (lf 1008895937332641822) (lf 10738630796) (lf 10738630796)) (node (lf 125907840344261) (lf 1008916279237279816) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 140751649718314) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751841) (lf 140751448506424) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 12416589989) (lf 954873085252239432) (lf 12416589989) (lf 12416589989)) (node (lf 12249124504285601153092) (lf 9298239982621621616704) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846266603) (lf 936846588155150344) (lf 16846266603) (lf 16846266603)) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 1204363) (lf 1204363)) (node (lf 1342130965958639626) (lf 1117004868713644108) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1695823) (lf 9298113886230101524552) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1152999579327774732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 7600923333064909127704) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 1004396184519131144) (lf 2023635) (lf 2023635)) (node (lf 132506789224625) (lf 114360216453156) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295441557) (lf 711652308504789016) (lf 14295441557) (lf 14295441557)) (node (lf 8523358271) (lf 7822320294045380313118) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818524) (lf 130856850292846) (lf 193520556818524) (lf 193520556818524)) (node (lf 141303956283625) (lf 1153051258119880742) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15100813471) (lf 116561320181844) (lf 15100813471) (lf 15100813471)) (node (lf 13893165191) (lf 1117009267364134996) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 14966980668) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 936856487383826494) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 1117009266760155220) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858317001) (lf 9150539935839179931724) (lf 114912858317001) (lf 114912858317001)) (node (lf 8855504637150434525356) (lf 1153049057351761932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 134152768077988) (lf 7822338305145354944536) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510288921) (lf 122606285062156) (lf 6510288921) (lf 6510288921)) (node (lf 16846315699) (lf 140749300826160) (lf 16846315699) (lf 16846315699))) (node (node (lf 711652314142883974) (lf 927825091357073432) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 141300197744817) (lf 927828393113272350) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 1071979317867429924) (lf 942187) (lf 942187)) (node (lf 16980599027) (lf 855780690384879664) (lf 16980599027) (lf 16980599027))) (node (node (lf 1466531) (lf 13087637630) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 8265042170506912530496) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196226605860044900) (lf 17181696208) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408145) (lf 140753059315816) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3424585) (lf 2617434119) (lf 2617434119)) (node (lf 12819243151) (lf 1117024662070427760) (lf 12819243151) (lf 12819243151)) (node (lf 696403) (lf 8855446074954330406990) (lf 696403) (lf 696403)) (node (lf 16175194347) (lf 1153018271159943182) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288457229) (lf 3506547) (lf 3288457229) (lf 3288457229)) (node (lf 11437512781245633052694) (lf 954846692342661144) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1007709) (lf 122606285078542) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 127557308776552) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715631349897) (lf 94568603475998) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630403) (lf 900825490133680192) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 950363986388828202) (lf 1597603) (lf 1597603)) (node (lf 1153060609606975724) (lf 1153052358302613552) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1892519) (lf 1116998271643877440) (lf 1892519) (lf 1892519)) (node (lf 5167996939) (lf 9298086860234290741312) (lf 5167996939) (lf 5167996939)) (node (lf 16175145161) (lf 114359947821064) (lf 16175145161) (lf 16175145161)) (lf 3522841))) (node (node (node (lf 10268778631) (lf 3391829) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176731369614) (lf 8855148807692109463576) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1098997070630109332) (lf 9150666047623862812768) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192107241) (lf 936838892378947604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 945853788350218387) (lf 3375485) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16711622809) (lf 1008900885134966814) (lf 16711622809) (lf 16711622809)) (node (lf 6510321741) (lf 1004399483859370004) (lf 6510321741) (lf 6510321741)) (node (lf 1040503) (lf 1062939679261163556) (lf 1040503) (lf 1040503))) (node (node (lf 10738630796) (lf 1116982328389730334) (lf 10738630796) (lf 10738630796)) (node (lf 8412670172896167502018) (lf 109962706534472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1004410480854859824) (lf 15638241445) (lf 15638241445)) (node (lf 141304224555201) (lf 1153055657374416952) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15637880997) (lf 1117002666804314147) (lf 15637880997) (lf 15637880997)) (node (lf 100344827939107644646129676) (lf 1135012667670364224) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943819) (lf 1062924286098374664) (lf 16040943819) (lf 16040943819)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p44322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x414c16482d51ba637e470282771c2217c410e88090f3a208484f50a79bde165470681ff059237e2852c90b11d9426640487ff20a5425e2f88e10a0ab42946ef47958f2a003240fc0091be6207c6fc9055210b0cd46fe5055a0aa381484b81b320aa381440f8df9001237cc136826b1ba642143fd8797102220c4144866d214e3f8a82ac81f1bf242a440f8df904ce42646e6800920aa37ca854c2cd1bdd429e0e981cd0bf618f43a483151bf942961a08e14a10b0b3402d8e05210a076a40fc81f210d1f363e690a391d620d2850c18f1bbd207e40f909f83ca37bc0d982b7056a384c6eb86b301ea0a8240fc1e51bde07fc7068595103e1e643fe909d8366076c16a805b1c0a09ac6e950858b32421284cccab013e06e40238caf213237dc18382a3060238141668def03ba00941b084faa137163c33985bea1330b1c1648e05212f09946f7509588d611bc703909386ba0e1e2098386a1230d5c2b9846f06e5423e20384faa11b23ec40e508b86620c4a844c1510f5b1eb43ef5087855237da842c26d1c21239e36a810b0f4a239a841c5e70b1e185c2a088bd11f6229a2b6cdcd0ada37f2427c84f0f3a420641a831280df01bc257507f86ba0e1a428c85111cb232c472507d8c2e0a2483d88bea0af17b40da9056a0f723f44095079866a0c4a83bc5410ffa23f4454507584ee374a462c7a9118941be47d87faa0af02541fa9057043d32b61f680b099531a0470a47ff8f3a1ffa471c80f116315043d488b0904717b410d47d18c761f2e2fb87af8bf213ea3d5c75d1c291e8604a82188d631ff432dc8fd100d00260f180088c371e84411456d812a0c4c10c9073106100260048e131bde07dc6fc82b120d90fce34b8e14801337bc00481fb1c190b4683987b2801315b40fb8df9059a38146fe81b30b2a00243a4874b1c1e38542c286970c7a17942fd8df104be374c04c90530ffa1e64403821c801307dc6fc85950e1e159c8378dd70012170c1d0861b0dae23843cb87fb03ee37e4387856720de375c2ca80090b860e8430d86d711ca1e8442885bf05a60b4416686c30f9614641f98e068a330d74027858b07050fce8378dd70742186c2b681f71bf21c3c2b386c3195a32a4655835706c600e41d483a306e61244444888b0f5e1eac44c8877121e12043e8865b1c1e0fcc28c8ba11c2a1ddc5cd465b918e229c33685950ace06cc65685850c7e17942fa85fb0a8238446f886b120a61db432d83db08451f462b68b9e8f9741bc6eb83ed0f96381c1ab803906e51f2e0fb8df9059a38148378cab06ba013c2c5838508fe132c263866d1c2a0cfc3c8461b88d611bc703803186ba013c2c58384801307dc6fc870f0ace41bc6eb88b3116a1e5c3cc87fb0f9620cc45f88e30dae1b4c235846f0a7e381c1ae804f0b160e1c1f680090c36383a004cdfd0826373418c80311bf216540d982e7020e00240ed47a58f4a1f42839c8fb100941c62fd863ea0df07dc6fc81e3055e37bc836c2c91bed41a63fe906791fa207a82ccdcd02ea377a2b6d0591c0e162c11f8e0f1bfa08f46e682311be2075404a85ed20ce375c8348df70562384c2b68e130e96375c01880950bda32ac836861b0162230c3dbc8970f6d41b61ae83ed07060e1c835c4c908fd41a6018835d012a06d407a821f100a1e5c3d987c90162042c1f6846b070d419e2f681b5056a0abc15d8df91bee384c2b6874b0d66087c40287971062238418a82e90da5416611e8dcd046237c404a823f1c1e17b40da83f5006a087c402879720b141963da906391d6213a830c0950161417e460905d91d61fca82dc571006e072a82cc7b3016122ae3ce88ab0a81415e30c880511f622f282ac0df1ba51916263852c8c8319042a28644a0a706d402d81daa0a31ef4827c90b0fc541365a980c918c5412e7bb8f8f065e3e9a824c0570b2a076a823c35700760dcc709846f1bad4116109820b0afe178a821c5e303f615e4126504183aa0484162503f814e13ea81ec6bb0af61bd281dc1ab20730bc41a940a5892a124c05284faa06f1be438b9035867623c44798842a06723d4818c8d710c140be2888463098e12ba807c51109a21e042974d7f8a2211041f084369afb144c8074ccf9afe35f42574ccd999a333c257502d8bfa19aa815c30f07af1d1c3a2856087a30f5c24b83d0a0530d7423c8587070d17f62ff85fd09f5409e1f384fb0bfa10f2812c4d702d1406e3c8901b0f1d408e44d85c7920621fa2e2c5c70a6a1712810c9031135407e1ed83f8a03b0fa421e501b895e13ec38287030e821582108c1b90376084208fc2f7023e05a2244c48f09121db280cc513072e0f8421f8436a02f088c145827ea02b1d0c809c223061940462888445201f0e5c21d500d872e14442228436a0171444225852aa0131d0c3b2500787c21052802c50f098a04ac176818902a2400e3f1890b0fa940063b6816d8fd6228c489416382da126c0b14fff8b1e17c432a4ffd8276066231ac6250c6a15827fdc6270c6e15827fcc4a909323fde04583d29feb131417587149fe7066c0c94ff1863a3f9a7f7c4ad0932022c7f6c11905ee05a27f5c509096613f428e4fe989fe147a7f3c13303093f9627f83f89fc7384470786711be53f8628484bf0a413f7e27f8fdd8a123f6e25f85189fb3028427d4fd7836a086a7eac1b1038d) (q (ReplayFast.packedGroup 6 0x41ec4114387870e072e0e48df7001237a42b68e050362072c3f788fb100a42e47f1c2d51bdd1fee0e58005054115b60048de9036215b46f7826504e609c46f88e111ba642bc6e6456d8ada37c40048de90386201c3f78dd311f609dc843456d839237dc1368e110b32427482a87fa8433011401241c9839237e48538e05215208646f88269208e37cc10c8df11bfa070c3f888fd102607246fc90a71c0a0ccc144866d0fe623ac41a83150e9238447f186730bf638342bc9074843300246f481b12176070c3f788fb100a41b410c8def013215b285dc0091bd206c470885f1043642be40488eb0fe6070a853c0091bd206c41808df103861fbc47d8805217e00246f48df103861fbc47d81b104e641b46f750a3a1461fca823c0091bd206c48238df1214e37bc82a906ca14f411c6f880091bd206c40f78e0d0ad609748538e10a0ab23ec3f781c2a08f07242bf8df89b9b17c410e41c3801237a40d881c2900f016c0d8880703b614d429d81c5043e0872403c1b10ff61ff447d88fd0fde201c0e285370439070e0e29095038615c470983871c1d20de4658836843b026410e4cab8f9e232c3fa485389aa1784396457f84a2094c2bf8dee839300246f490af0392383c0048de9055a384c2ba81b103961fcc4758835217637f21f9c1b11045087e83987ee8393072482a80091bd206c42fb83070e8637c415582ad1bae384c01b857503961fbc3fb88fb112e201442990ab1c221a141f982411b9a087c10c43f3801237a470985750c7a19042c183ed208e381a0e4d055001237a46558caf03920fb4847840b1c0e37342bb803b043e0fca856c89710a50fce0048de9036202c485687b4843f02540488df104aa374a0e4d055039208d4120830d1be2373486080091bd200cc0d8880911d61fcc15690bc8393087c2fd9055001237a40d8825104ae09546f78e111ba6166402d83f30c7e158c2c18e07007607240ed87afa0de1fba10fc21f004e37c482a830d0f5e1fbc47d8805218300246f481b104c242fe84b821a8f5f41543d782051c1942f67098575039542be01b82ab1bad1ebe004881f1bd1087e0048de9043e37c482a87af1b9a00cc04780091bd206c41028e0d043215ac85747af995632bc7ec421f9be2087c05e8dcc843f00246f49055036200cc04a87af0c821a4c3428e0d1c2215ac10f47af801237a40198dfd20aa32ac6578749217a42fc3d7863ea17f00246f481b10ac6072c85ac7f311d642d285ec095001237a401981b10d0a18a430f8e11217a087e2f890af043d102e20584faa17b00246f48cab195e15dc2b58e071c1a423c349863e8813102427d50bb8e960c5a85cc25d04a238448558df0a10b19bc84250838cde420a85bc39b004942d641a8316a1670d5c2378370a16306c404c8219215f2024856c8eb0fe6072a853c5f120f6086a850c099208941ee40488eb0fe6071282ad05503e641ec6f890a10fde23ec40290a70132374c13a8e11215717c47eb507b9c1a37cc82a826904ca384470286731bfa428419887f120f60a22853c009208a37a282ad05511f61fbc850c0091bd242541568e12870f16040048de9004e00ec01b80331c0e375c6e6835d08f20e1a84ac1b10aea071282ac2ab20aa37f2843ce110b3217c485650858bce185a82ac0091bd206c46f98dd7006e070c3f988eb106a37bc83690551be141d6111863ca0db20143fd821b043214ec00381daa0ab0c04855504583620862814c66d0c7523a626484ae919300cc45bc1b1038520ee019881f836215ac0e54797809a40a22b6c2751ba500260e68dfd103e37c43cb85ed1c1e16142f88e110bca14fc29b856d03d238340f28df9001237cc19a8ca90c7a38543a4875d062a384c41d870f0da61ea63d488e88f2f1e5c6fe47318cea0a22394c72909321cc23cec8eb116d1e5e0e980091be615b40f28df9066a07a4706881f1be206d410d88050f2e20444188289062a19b433986750e92384470785f50c791e6619283088adb15b41548def0ada07fc7068595103e37c46fb9045100e1e643fe905305aa374c70290551bee37bc40f8df1036a00242b681ff1c1a165482288070f321ff416a8e0520a6374c0ed805311921e746f982771c2219cc32a841f2142036a822cdef0ada07fc7068595103e41146f8505584ee425a822c1b50436086429f80070016076c83482a08adb37bc6fc906d1bf237bc2b6857f859a38122b6c0091bf237cc8429075103e37bc6f88dfd0562384c2b68e0f0bda1d2c84390ac8adb32bc0dc8009042615fc2b6859f0bea19fc0e6863d212a18fc82a90450ec1425627c873f0ac219ac1af8277086d4116109859f0ef219ac13b9019208941560e68009042615b42bf85f50b3e06e44c882a50ac115b60e690750012084c2bf8df90f3a207c6f78df1036a37cc6558e110be2429c856879710220a2482a8fe303a20abc1588dd71c2615b484a80bd16ca104c24050ad836a1fec40281db000e0872853c009210a37ca843c79710620c6283ac81f1bf214ec6f785991c220b347028df1036a421c3cb8805043a026483a50879bf242b46fe479da14e1e7484350a79bf237f485388050f2e42b6418800920f237ca855d08b1c09429e047881f1be2427e0da82188f3b023c40f8df1036a1e743fe8799100e08623cec08f214e207c6f78df1036a) (ReplayFast.packedGroup 6 0x1f7438b487f8df21cd4286845f096e1b3438888ed11de242c481890910fe24043b584710e9a19441b186070c262d8c5b083e12367110420a51b18a1e04ac0c2481d903a0cea852c10121e121ce85288728e7f1d0439f856090bf23cc42f452f8a221dec29751af8e2e23b48d6c90b0a1a24243b6482191d62082706ce0d090e121480051ab85f61ca28d4c6fb0e2d469e3038762a32313348c851a581560ff28d1d18910b511ce22f8472a343145426981a30a5d374e2878dd2a33f233c33d519da3121ef28cdc67d11e223cc4695199899645da8cbc65116c546567f38b6ea32740645b147a3801a225c3d151118a1e44428c8c6f121cd463e095814c9fcf143c1918fe6a31b117c0808474a31740c43ed488591462212425c0ed0f8f212c3e347c1829244243e05189921621ca8c3c74302a71b943b0414982a6121c0a447df8fbe142c212884b10f546163bd913c8fe714440d187f2a307432c4675181a2a220fa8bfc44d083945f68848842a2ef118c8bb50ef88c643ba2d5c4630b5545ee18f833691ab235c46a475f8c5e1d7a8bcc7050b921c9a8bbc6e308fd209e413890b22eb20fc19d461f8c52187c88251738eea431a8b8c07307a945be2238d7c9baf143c6eb515fa2be2402800c50d200145962629164a2db455438a50bb8a1a42ea880c6c30ec1049e0939100a2d70f8427d51698c0e1d928b3c3d909f544ce28485010e6a44ca8abc50522ad45960a691638fba1c528b0c40b0179457e48188eea2af1cd437c845f096e1b348ab511da23a1c42800d0010309457622f86cd08e9456e378847e9ba706146e9833aa2b3207419c515788ea21fc4428903114623bc48689070e221dac337874ca2ab171c4774dfd8a1212f42808dfca0d7118c835515388be0d9423851519216209a8a7c8ef0e29453628488f111e62274290514b857205e28a4d0cb11d9451e1c58889921622242485145853e0b728a1d0d50675450627790bca27f118c08d84cd08fd44f62888451099e14aa87cc73521f121264258848a277244443cc8d710f144e603d8150a26f1bc43b051038a1e0c8c881513587c210d2899c76d219a1472898c29f225f0bac16e512d8efe14ba895c4c10b7a1c5a894c0ab01d1449e23384faa1cf118c873512580f6070a891cfd9004944860668024a23f11bc0a551138b92444c39f8760a23b122c1d9511b8e6a42f288cc44f0a55444e2e891130ac1445e246814aa22b01ec0a551138c3e1d043af48a18a2a2282881c73522063f9a28dc4bb0a35438625284ad11430c9c0c947e3907e211c48588a30fc622848708184a2233f6c09588a5030a1fb642587eca21f0b74414c8f3105144360a6910b913a442647987d8a20f184c7e851058e0a1c0c2b0510382da42f2880c1150049375e6eb8184a1ff1d0c3b050fd85ba0cac14f830aa1f720fc423890b11461f8c450818509c2147285cc31f2172431240ec81d121143d628a90f4a1f34314484890b21ef1f54861814c9fe7145409b832b1fe543d61958192a1e714543f9c32b0fe5436686c87e2a1e3118c23f50ef86ea11ea876c07302a143ae231847aa1d3228c45050e7823611fa872c4b90299400e801814ca1c702ac0be50e1890e147286fc07b075d437636d86e90ac1436e26c81669c1b143470650d992162262706c51d1132242c3f189091c19435e0d48178a04312e422f9020905b212c41650d59142228c4234def8a2206a46f75045a08a21fa869c1350272009283dc51109a241ea868c325069d433e39a8feb217a433644c90cb92162422864c743218f18bc3b150c58a1a1bfc18f876ca18704040bc50c1823205e285fc11b02f142f628686ff06461db283dc1ab20f542ee3b690b99212242c41f8336a15f1bfc18f9046a153045c0878024a14f14446f7509d8a2214ba84bc39707a937e66fc8750a10f240c480507b8f0a14ba83ac3b520db21fc82cc90310b922064798880a0ab117c259847520463faa823c50d0e6a20143b68901208b240c486502188ea3f8e0a68e1390fe240c3eb4e0d830a123c3b64def89a237ba702c13702cd37f63a8851d1bf340844804df18db21b842b047eb91461faa6f7c7770a5d37a645088a311ed375e19b8dd38fc62076485883e900b1cd43a847f3826e064a322c5110c89071e01d81c68f57132423e45ab86ea11f22b6c2ed098a054210dc3e92019072e2d585a9095d070e0e58df3039237dc0048de903621eac6f781c30fde23ec402881d04360a8400580f5208a374c6eb421b839637cc0048de90fe638340e187f111fa204c3f788fb100a1eac6f7856d1c0a06c429f821b1be209a4708867305120cc46fe4dd39be2099c6e980df20b11fce3d58def0fe607cc6fc47fb844e15823f9c56d1c0a07241638df68fbb23dc2bfc8a30fb90e1e2bc863e839707246fb81cb1c261acc0048de90aea06c41c38df10f5637bc12d857f1ba60264110880911d61fcc41087fa8f5707246fb856d05aa38120e5c0091bd2072c2b185710ad6383c70686931fc608d42fd87ab0c793f8e2b68e05039237dc8238dd304b63f8a823c56d208e00246f481cb0ad6383405f81ef0505411e2b68e05039237dc12e8fe28aff094412e90971be10e1e0e48df70ada38141288fe283970e1c70780091bd215fc6fc81cb006e0ae46eb457f801237a40d8857f1be2))) (q (ReplayFast.packedGroup 6 0x227442f8899219606bc5b787351fd20ecc2d7872f095a1bdc8fe819891d749c45b2837511d605d43d5527196ce2db42808a87097e147444e889324e249ce9068b6aa4e32d9c5b68501150e12fc28e889b0b8e178426a82f90f1e1cbc39484a90d860f34937c36308e149b648987eb031149ae26887810a5549a626887770a55499e080817ca4cb41fc2c185870ec9498e3328438a4c313f425f925d16da18bc35386471fd62dbc44c889b0df2432c2e3876b08e21ccc92fc6c30ec9497627e86cd24b73fac8118470a4b3413c0c1525786ca11cc1fb925590da220a929c65116dd494623985c7113614728dac50306ca46d4239524f824a1bd2926c13b0049492e37c92498e6a1db2923c6130cf1491624d8190a48713542f091ffa3fe0f4a920cb6116da2da432086131bc148fe094812b03222bd28f4cb6116d247a45b6523d8dee48ee2d7872ca473161c1c15237a2aa11c291ac3e10869453e25c86cd0a0a11d481085c7091e453a919c4d10a5948c637d84b908be1b342828ff511da23bc44485c7074a11c2917c3db084548b62768422a45713f436692298a3a408c23a5227827603fa912d06d075d488e18d8198a443120428c82c4a43f0fdc3038766a43b417445b521b8392002415f5219874e222290bc57d070548562d785bd07a22d7a909ce130295482e9058710a41316f41da52039126480c904836324231b0c240520f8f2a1f22906c6cd1fe9481e0a89109240d482e24583aca41316f438c5207913a1482902d04f11321482901c85f112616f41d6848b0e2d48061ed8420a3ff12a439651fd863644ca8fdca8705ca47b28fcc3e1086d477e1ba9112a38f052c7098472a2f7194421051138bc20f4287dc57d06fd42160e981d120fd416e20b811507ca0092813c36316be409c1d7841907160f845b15055872e0f32813cb5f06c6010c2c183af07060e241c58407086e2d8a7f4c38909160e2c3b58b630c8e10ea485c03f008611f2481c069095d23f61be90ea91f71bfc3b548f38d8623c6303874c91d70dd4877841d082e16041f1863c91bf0fdc210918910cd237626c91c691af142c8ef48cd8a123fa2465c7752225231e28490fa8fc714243f148bf89fa415245dc2e922f522be2899026838f15dc0e348ad8aca421210ec1b304391e860da87a0904706d441148a38362416a08fc4cd023d061e28781868a43142429042a1836e0a820edc1b303b508860da822086df0d5c1b7437186ae0dc21b9c35706e507160d881c48847142c211447588be11d2238c45f08e1147e284851e8edb14343b641838a1e060a0c4c50f03111dbe286876e8ed714343b547738a1a1dca214c50b0851109e28584268843142c21044258a1610923f0c8a30fc11f1645187c490c7228c431479b91d61e6a446c8fd1119213647e884c906723f441947f191fa1fc2454c8fd117d21b646b886c8f87235c3e1485791e6215a449c8f311e1222e481889290d3240c445483d920621a2278c90b09e11e9e41e87a6914f20f44664897907a22ea42ac83d10a90e5644b83948f77225c3dd47b1912e1ec23e7c8cb0f9d224647d88908f2b23ec3ca489591f6231a35ac8df0d69224e46e86b48a8322b42a04891914e1502447c8af0a812236454854089e3224c278488b912a13c2248c88d09212166448849090af222c24847e1911e12421cac85707291e9e42c839482e71f840b9400d8f4e00323cfc79f00191e6e3cd800c8a37142428d51f7826606162878184a1df132487751f5833604dc0c947718a1a1dc27fac6fb1fe93fc62878ff08f57118c3d5512d8a2244b2848c039212137360da8dcca03b144c80e437f86ba0dfa1c2c35d07091b0623386c081ff11a407f45318a2214c2296c5110a5914ae288852a8903118c240447d88c611f21f5c36107d50e061ae838087070d741c144378a2610da299c5110a6510e62898438886b144c21a443b8a2610ea21ec513087937de0e48df6832f14540cb41918a2a06420c9c5150325065628a8194a383133c8e0500b899e402a7fec5151ff9059601290a9026a05928f8c19f23e205428f9c10102ed11ee265847a833314540cc517f8c0e0d8c05583f522fe2d82889c6e522261ca28f8c12b15e947be5b2847f899611fa8f6c12d029947ae26a86e50e561ca43b087050baa1cfa23fc463024a11fa8f4c6410c263b028f3c365075d47963098fc2a3bf060c27684228dd70f6c1fb447f8dd611fa8bcc12d22ef12fc3ecc5090fb205423afc4bf23be3faa23dc4630dc645dc23d872722f2048c2be873f0ebe0e0a8f1c3e10831478627e8fdb8a1205243ecc7d911e622747ed51dfa11222928eec7750dca45e43b086290e7d476e8a48714a3b31b345b291d788c6474a484c44d088e24245b051d58eba10728e9c6c3024a11fa8e8d15b16c9473e09682e0a39b1b0c87f515b88c604948ad46298c521bbc3b351cb8a260e5c25751c98d861cb28e3c16702c612b4039872d0b5e0ed28e2c07323870d8c1e751c18a22112c29651bf8a2219445b184450a5946f628884d50f02114429951bb920e21be451886ea373221448351b78d861ca288cc511223141661c5901f075e41644345135896a0ecc1da838909160e2c1b2876b16c62d843238443226946d683683ac90c3235c245886107651476284851c9213407c5b1490182a2) (q (ReplayFast.packedGroup 6 0x13fc28d889b113a171c449885f22123fa482d8b65214a2dac2de9026a14b132c8cc86e3020243ac0a58363091a0eba82dc36524fd3fa601e80bd002e023220ecb6916ce02945af8a8700f612fc20e8b651fd22dac2de8521113a224c42f9109204f0ed41d98363091a122c0a58711020248427f4c41d16ca2a1c0528b5f00f62d9c0e1858b097e148426591990dc62274452817521d6217c3e3905b204d10765438b67014a2d7c03d8b6909fa146c44e889310be44248478b6b083a126c45287c70386416c7f4508f897e16f41da83b3091a122c0a5846f0e2110760528b5f16ce13f428d88a50f8e227442f8a8700f6070c25f905b083a16bc1d98389071647e45b1441d8b1602945438b5f00f62d9c0e184fd0a3622943e3917920b610747f4505b817e4a3a7f4d29b035d107625686e50e5902962c5929d16ce10745b084ff150e12fc28e889d2212226c2e3883d014a177c7f48b6b25424a9a7fec6f90ed910760528fe916d6162c0d78b67131a264482d8b651ffa126c95184fd150e12fc28e88a50f8e226c2e3862f0bbe107403983d106c64a5493084f9050a44a420c4ffd89fa177c28a8a87097e147444d889d0b8e44248478ffc883b13f454384bf0a3a22943e380eb01ca0a14055926106c61072052cfe90b1606bc92980a5253910ce36190a4814b2d9c5b48a87097e148444d85c7107a22648c48515131a264495092a90bb2173c39f929923be0f3c249849b09f60cac0cc80a508662dbc3c88fc501b2465a219c5fd08660faa8d4c2eb23514aa65b38a87097e2dac290889d22124a9e84783d0a54b49dc951c0bf25354a865b084ff150e12fc1b18473020205f405580491fca407c05e83d916c6027494fc397086d494e2c59253253b2d94943c4c922b5494e5b38b69150e12fc7f485211136171c44c91890b1606bc28a898d132213f48ef92870bb2173c39f929525320f3c249849b09f60f641f08b63253602fc9298424a5370cac0cc52998a2a0e2424e839709f62d8c1ec925308414a561b1847308e20404361817d08261d92943cb6709fa12fc1e8836308e611c408086c302fa104c940c7910ecd477e5b38a87097e2dac290889d2212423e039928a9ffb26344c883d107aa0d8c1bb849d073211c439f86c3211e1d927f4c58b131a264426a91dd09aa17842c58a8716ce12fc0d78b691ffa2d8427f851d1132226c8c4883d1fd245e48e88b611132462426a85e1113620f47f481c3011222943e3846b250e0cac0cc80bf24ee03941e680ab06c64a027fecb6709aa17840d78a87097e26344c891df16ca13f417c851d1132226c45291890b8e1f1c93c8b6f00e602240418ffd017e0394055928101b20d8c5b183cd24a60e242134ffd9132432c8c484d50bc226344c8901916c6494c47d84eb08420e2424583cd0ee20d8c18d92811ffa02d4012458b950e2d9c25f8b6d0a02147444e91090b162dac94a928ca52f0d9492e5295950e2db45b38501097e147444e889316d64a145b284c925114a162808a87097e444e28e889d11d7224c906458b96ce2db494288eb035e162c8f74fe980e6444c1ea836307120e5c5b183db203e0374211458b8e12140454384bf16c2147445287c7113a217c44d85c70cda263c4c5858b16be01ec1b2847308e20ed41d78103020a1b441c7838d0b7e3fa445980bf0f2a02b4072458b96c20be423585dd0a022a1c25f851d114a1f1c44d85c71132462426a927900e60224943832b033202fc07582850b160f3493bc389072e49da2c5c5dd20fe160c2c586a704ea0832949c72d25231bdc8998b6ea50f135425584ad079a1cb42c3907ea4df1b0c937528591d606bc8bf8b65250a4a1a947c0e500c602ac046803f02f9416e2ef83750992416c1e8528796d62d9c5b68501150e12fc28e889d2212224c943928d96be01ec945c12d05d60542944d1d91fe94a1e5b58a8721de1b0c7fa5285835e23ac8bf91eea2f32a1c1729178a3bf132c1ba91df20b716ac044808302ea416a8bfcb6716da140454384bf0a3a2274449917f24e549ee37c9132a393438c072517f8a022a1c25f851d114a1f1c44c91890bba0be493d80bf22fe2d7c03d80eb01ca0a1405591c900c60234021841707b20f845b192838716108a8e4c009042945fe17c85dd0a022a1c25f851d114a1f1c44d90870b8e135493c8b6f00e61cd407280ab25020d8c8bf83cd0e9a12a48e452819136171c93fd26708e549ee17c8501150e12fc28e927b16be3fa622f85010a3a227444c90cb0a122dbc39a8fe906560664094927d8dfe215a446c88d116949ee2ee889b210e2264865850109aa2dbc39a88fb0c8e0a4c19586a70332181c25691c90e9949e626a911307aa0d8c25491c908e123ae5b68b6911d62d8432086130f1e3f0a93bd22f16c549d62358b61150e2d7c03d836503863ebc8fec043070123ae5b38b6d0a022a1c25f8b690a3a227442f81af11d62d7c03d91fd16ca11fc5b585bd07660e241c58b6307c2036421b51fd950e23ac5af807b16ce2db428084bf16d2147444e885f112647f45b592718d9a44762de911ca3fb2a1c4758b5f00f62d9c5b68501097e2da428e88a50f8e227442f8899231206bc8fe80bf01b203ac5b1838b084e19cc1d951fd835e0cac8fe849b033147f63c78b6705f22a1c4758b5f00f62db428084bf0a3a) (ReplayFast.packedGroup 6 0x1d0c3b1876109f616042fc863ea38f10fc8e3929116c547461db83c9150e2d9c25f8b69014a488c5b586fb0a42226c44e889325aa115c1cb92df00e6474480dcb6109fe2a1c25f898d1322406c96d83d2a5bf2d9c54384bf25bb477c29052db8b5e17642e787110e7e440280dcb610b8e0d8c238901b0d864b663a087670b0618fa96ac4bf0a42226c2e38899219610fc5b1929123a2471e25f84fd0ec61d8420891c6a5231ccc9668b6ea447178437282f90e510ede1e481af0a2a2a1c5b384bf014a148444e910924460edc03980890796409c0528a87097e148444e91090dca04b417c814b0e5a499c3a1849f1fb21d9420880bca44713543c851c782fa4636361918c876f0edc3c8501b8b8e20f423884730d8604043b2817d0807181c0558400876f02941db8457072e0f240d785e10dca0f4c3a187650b0618fc2fc85fb0bea0c340c7843c876f1e4405283c9035e14544c689910dca0be42f092430e5a0edc1bb8403095a127c80d43c9835e2a1c5b384bf16d202945b685010a3a227488491c708ae2d84320845b0c261e3c96a80d91c320f2c1e4902716ce14040d78a87097e45e439784ad24464a4296acb67150e12fc280851d113a224c96a84d509922dac9068b64a5ab2d9c54384bf0a02147444e889325aa4a269448b6aa5ab01cc5b385010c5247ba8e3cb67150e12fc0528b6d0a02147444c90cb16d206bc28a91c708b20f8406c878f25aa124c24b849b09f610f40cc87330c8e0c6c3b78b6ea5ab2d9c54384bf0a0214745af807b113a217c96a8b65024a11fc23e8b6b06c6482296acb670a022a1c5af807b097e147444e885f112644248478b6b22f206bc06c889921964b542d783b30712122c21e864716de4b5e39a876aa5ab086c24f898d1322086c39484a90e0a22bc86e51c7a38e2d9426481250b554b4e2478714a5a347541e951c796da2da43c791c6a59f178439451c7814a10fc5b18b67150e12fc280851d113a224c44c90cb238e4a145b582f90bc21cbc37b8b6f0e6a4b36328876aa50b4a145b352cb897e1404889462985f2178431491d589521cba8e3ca8709aa49ca314ca87097e147444d85c705f21784394926f07a5086e17c872e814b029410d91d50ef64adc5b292cb16c2140c8c28b5f06ca2a1c03d926916d613140cf8af50256471c5af8b6516c20d94543807b0e92263c4c58103020a18a41bf8e071f0e3fa418c8e39106a02b482e879b116e014c78281d101194b2e052821b23aa1dec95b9185218f18bc863862909f2106420a804907094b262c38766a54313b41fc51d989d61daa8eacb6923aa029410d926916d6476494a47dd898a1f728ecc0a504364764293819f15ea4a848e852c789de1db2962c22d06194aee7ec80bca54349a45b58b6f08d61be454384c516c204ac95092bb00e64a2c961c7d52583413c95fd0cb257b45047f352bb879e0f542ec907f009a01240be51d9950e14ac2678b5f00f647628eac0a516d2086c9348b6b23aa4a5694a8b5ea573131c8ad5295950e498603d84c5242b16f43ee51d5814a067c57a821b099e402c90a8b650b5643bc1ba817523a9485690a8b6ea32702fc0649192a42b117c543812b24d22dac262926109de137c3998fe70fca1f9c2e3889322124a548d4928b00e6485295bc4c70a554ad61f3865d08694abe04f83089153179c2b285c10c3222a445a52a990f210928eccb6116be14ac70a84c716ca0d948fe8fb084374aa45af80a5043649ac5b691d9098e4aba959c73525631be43b552af950e2dac262807b16da2d94956c6cd1c754766543807b24d62dac26291d91c754aae0b6876ca5532a1c052821b24d62dac0cf8af516da133c8ec8b6f254f1cd494c52a18a1e0e241cb8b6307b60324211887710f6215c3f684e903054a6685e91491fe949862c580bf24c11f7694587dd23514a3e01f808ca4fb0e24444421b84362d9405284c724fa49fe3c5852aa4fb086c8f752758f5a245220ecb6f0e6a162a10dc0a5033e086c20e487f813a05f220ecb6d16d6141457a8b69083a2d7c2de887f16dd49b62a786f4a0db0ed48368470883b133c5b68b6b0d9a141454384b9083a01cc71d51c390ae42963f3887711ad38ee94587dd1fe9107654384b908be04ac28786fb1fea23b447788890b8e0e248e1847084372db42828a87014a067c57a812b16d213445b7873524da2d84320861324ea178420e8089214a2d8473580c916c60e5c8068d7d04360f341ec8647017a0d8c71d83f701be20f44688678a4db02940cf8af5150e2db45b7873502564294543812b09722db45b7873508be498628790bd0dfe162c48780c910ae2d8c1c48d7ea4a721f4908d0cb2235429605f858aa0b7183c3a6458b864649b485e441d8bc22a1c25c845f0256143c1ea8389072e2d8c32880c9084e49f443b40a5950e2d9c25f858b014a2d7c03d841d20b62d8427f851b113a217c884921116ca4294813521189fe146c44e910910be226c2e38a8700f612fc1b288cb076a0ebc2388b6b23f312343878150a0b710745b380a516be162c54384bf0c5e416c5b2912916d614845af8a8700f612fc8efc89d232f442494551298eea1b8c3b3505b950e01ec25f84fd0a36227488488cb204f4a2c5b548cb89fa26344c89179119510765b380a516be2a1c03d858b097e2da40e1841d16c2)))) (q (q (ReplayFast.packedGroup 6 0x10765b68505150e147444e889324e62a1c282851d1136171c41e8b6900f62d7c03980a50bc20be420e8af50c3f43d423dc4d5095612b41e9926f0e591076543807b16be178426a812b083a01cc064919301ba2d8c5b083970c260f4c1b18400876f20dc3cf40a5a04e02941db8b6508f6471c5b3447b950e18a45af84c30a4211ec5b58a870c522d7c261807b23bd0ede543862916be130c03d83b7014a187c5b3844f0892067c5b08b6315ea0d941c580c902560ebc42f90a48c3f11ec5b58a870c522d7c261807b09fa477c28e447ba04e18a46e483b7131a264489a8b652252187c23d5135a04e2a1c3148b5f00f60edc46591c316cd409e5b68a870c522d7c261807b076e029489a8b65204e2d9c2928449033e2d8c57a838b019204ac852885f22120ebc0a58363020211f2813d13516ca2a1c3148b5f098601ec280851d113a442423f9026a3f3130c361848106c60ed48fc83aea3df12340a851358a0a44d45b586cd250a2a1c3148b5f09860edc052844f0892067c5b08b6315ea0d941c580c9025611c444090a4a26b470c89a8b66a3870edc2ee845f150e18a45af84c31b9202942928449033e086c5b18af50dee142c1c580c90256470a89ac3b70bba1414543862916be130c03d8dc90cda02944c7898b0a3a0be444d889d114a1ca42e391b70f8e1b0c0808103020a11c41b28b6108864b545b1511389f2106a314d113253a0edc052845122262d9c54384bf089a2d8427f851d1136171c6e48629239a11d2314c3b7014a11443148b6b0df62d9c8fd8a86a2272db41db80a508a22d9c54384bf089a2d8427f851d113a224c3148b6b22262d9423184c923a63fd2889c3b7014a11445b38a87097e11345b084ff222518a68f784d5076e02942288b67150e12fc2268b6109fe147445287c7113a111c5b185df1b9219b44c7898b0c5246dc03981010206041496a4dc9876e0294543852916ce12fc290889d221244d43ba8b6b251a44d46e4929ca26b02942948a8716ce12fc290889d22124a245af807b226a409a975c0ab25d304940be52db80860232944cb6d1b922d940528a870a522d9c25f8521113a224c2649289226b47bc6e4c0a5150e14a45b384bf0a42227488483b71b922d7c03d913516da1dd48135135814a14a489a928516d544d65438dc916be01ec052852916ce12fc290889d221244d496cc12d029544d60528529035e14545438b67097e148444e885f0a1237245af83b71132432c03d8b6f0e6a44d438484fd1136171c41e866d131e262c081810525b22d8c2218b6106ca0ebc238838f071a1b442df88b30f2a02b41ef8fe4a5b32a1c0828103020237245af807b014a14a45b384bf0a4222943e383b70cda263c4c592d5a1c620626e4c0a50a522d9c27e8a87097e148444d85c7076e1a546e492d508ea1b0c80452d59b9202942948a8716ce0edc3ba8b6b16de1be48fdc44716c613f425f8521114a1f1c44e8893113620f4336898f13160404081810502fa02ac484881908de051c38a4dc996da0294543852916ce12fc290889d1126372493984a9095a126405283b7089a14a45b384fd150e12fc290889d2212226c2e381af0d360be438d832b033204b406691fb08e6052c1b192a580e60f4a8fdc10102fa0b140e880bc9b932db40528a870a522d9c25f8521113a224c93980a5076e11345b0844716c60f6c2948b6709fa117c54384bf0a4222943e3889b210e171c44c9189035e142434d866d131e262c26a82f916de1cb439a86c309e211d4238874d01e600e41b183f5103201cc1e984ab2549206607280ed018e030c14487a310310ede6e48b6525aa02941db91c78a4a456a6e4d2db16c2140c54391c716d6131496a80a5076e14a42888b691b922d8c2228b5f00f60d942de91cd20d937265b4874321fe488c3b1858116de18fc32885f51b91471e1db819f238d47c62f085d7070546de54384b9221222048fd91b708e9471e96d92d5014a0edc2928529238e2d9437190eb25b21d828e3caf525b62d8496a80a5076e14a42888503238e2d7c1b291f1093e488a8f8ca8700f612e405285250a52086c2d783b520da219436187ad0e560b948f851c7a5b62d84543812b014a0edc5b4844516c60f6c0648b6f064619448e352db814a0edc5b48a87089611045af8b6300f6130c1c592db16d616f497452db876e067c05283b708962d7c2208b6307162a1c261807b25aa14a457a812b0192429442f9109076647c42d782e50dca1ca296ac0a5076e14942948b69150e2db496d8b5f00f64b545b585bd25d62d8c2208b610c82184c7e48e19040e3fa496f8f5d1c822d9406f890b1cea4bb6031808ca5d72a1c96d8b5f00f6130c96a8b6b16d216f41db838b25d30ecc42d904f23124b940cf8af4a5cf1cd4966c6f925994b9609592e38192235a96ac3b7033e4b52970c90f025a215a96ad2db16da02941db852916d22bd496a8b6308822d84320861316c22a1c5af807b1c3247bc96fc46b06ca47f47da52d5950e04ac96a8b6ca5b70edc0cf80a5076e11145b18b6d150e2bd409592d5819210728e3c189084a0f2643c87e8876f02941db845908b60f841e481af01b214548e391d18e8613ea8e3c4a125350ede1e481af0a2a2a1c5b384bf16d202941db91d1092613542648b6b16ca1bec29088991136432c2e391c72447) (q (ReplayFast.packedGroup 6 0x160c20c528d83324a2606680d300494a1605f844307c2498a93cc38b25c52bd688d8af4a4ef18bc80450078886401a8a0c89d11264502939c497095605a2938c6ff249149be2eb8560a483184c1b28faea47f217c4499270a43f136417f8168a07b0af481e82c4a32b465423951fb90f2227a8cac36307a52d965b2898b02f1059609c8164a2831bec3884b6596ca2d9c25984fd0a3a2264865904f014a066c57a8b6f228246528f0c651236f109c212848d232713b40c1516986c611ca847d0cb23121cd4328876b0916109a23dc47b2049406e2fa863e950f0b9437d87149317046405248cb80ce0832385c3630d8643aa1b4c8b3112a194a169c07b211d02960528a8705a645a480d8369230a1dec5af909d0a6201ec263844f08922d945b08b630a060d941c583db13160ebc361885d107a487a1b4c36916ce2d9438588cb09b613f416991690a3a226c2e3870b092a124c27e82d322d2406c052919308ea11cc361836324821d0c8fd48cb8e162a1c1699169203613545af807b11951c2e8c984fd08be2a1c1699169014a147444c889b113a171c884847508e61b0c1b191b716d605e4090817b23c22d7c91f848f0e1605328f0ca8709fa0b4c8b4851d113a46dc5b5889b0b8e11d4884885f00f647843879116a47f2a1c28482d322d2406c05285df248202f404e923f1112052c1c492a4a48318bc2268415247b13e43b251b785a645a480d87750bba46da8b4c0a5150e12fc2628b67214e2daa80dd01b22d2131c8ad82d2a44b21e448887708fbf04ac06487df029945a65b28b6922d2406a83ac3650a0641d42395169814a0b4c8538b6b252a029416990a716d64704267852d16de11148b48b62a42745b423a5169a3262d841ed86f90a060b4c0528a8702f205ec02280ab017a027491f82eb2042053436187d50fae432c41e929122d20ff280dc36920354586886851ca0372d9c5b284fd0a3a2264865901b0926125424b916116d6484c9128457014a05e48fd817b008a1ccc05e8b6f013a407437c86470ed54586543901b09aa2d7c03d849b16ce13f428e889d221202948c9814b025643d457a501b96ce2a1c27e851d113a4424052901b16be01ec86192d8a0372d9c54384fd0a3a226c2e391612426489422b839705a62dac44e9109112602940bc817b0202011423a80bd013a48fc0a5814d00e61c2c3c8901aa44b484c1698b6709fa147444d85c7014a05e40bd8101082211d43619280a42702943c88ee6a3f705e40bd80452575458616980a50dca178417c872d093e12943a1817902f61d947ec804522c147ce0248382a3d311c48e3d1b90e99470e05591f2a37f143409686ff0fc2244c3b5517fa5522442169cb6d014a2a1c1698483090a12e426184bf16ca2d7c5b391c10c8a46f45b0844516d22d8c5b783db0ca21cd4894c42122761daa4c7c12502f1206609580c9029618a688490a48c3f03540c8441d87b20fda169c2d316ca0da6092862885a72db4169861f014a107457a912906d2403c40c8b6a9317113c2248b6116c60d941c5922508e1206671d8a8686d32db416991bf16be187c20e8af5225219b428280a5150e263c4c58b670a3a226c45285c70f8e11c423a836906ca04040818b6122fe05dc22180ab10322d8a8dfc41d15ea44a428280a5237a2d9c28e889b0b8e464c23a5129814a1b0c3668b6b0bba0be48ef87290f022d9c949872d063612b40c9441d950e141430f812b083a44a289ac447253d107636186cd16d6177417c87290f02107230fc505014a2a1c039807b16be46f45b3851d113a224c89a8af524e6177c282851d1136171c05282f90c3d46f622884cf0a5944d62828a8700f62d7c89a91bd16d6177c039851d24ba48ac44c889d06c6051c827918911260f4438a844709164b945b151bd950e01ec5af85df00e602948de84d505f22d9c28e8899113646242e3847124f20d8c223844d07a62d8c5b080c924ed44d605286cd16d646f420ecb67219e2dba169cb6d150e107416992ad16d544a68c983ba9a3b0e2c064913521490eee909847485a7470c57a8b6d014a2dbc39a841d0a0a2a1c17c82d30c52040423a887d110e432c3d6814b0252123c0c9831b0ed90b4e20e912923862bd41698b5f16da02942688b6f0a1a14b42828a870d860eec0968d1ca26b217c1d94d1d89a2117c0a587d50fae1f6c2e3903108e60d945b0844116c60e2c444923d07650eee052810108de05dc89a840f01723774046813d00c60642169cb6d014a13445b787350a1a14b4288870916d2141422f83a10bc2470422291bf16c2190492091e90c260f041dd8d1d1dd23bb476c85690bfa19ac2c687050b4e170c39684af1d4e22cc361812920de1d340ed890505a6018442b51c396da02945b78735083a430c543812b02961f548bcd0cb217944a620e8b6d0a0a02945438b670a3a45e444d889d0b8e217c88491c30d86471c5af91170b5e44a28efc49b21e9445e1da83b308de445a8e3c5e12251470e28290c308e9464e0808628a26b3fa492051298f1e1ca2813c3fd1b9313ac3a64629814a05e220ec41d16ce2da45b680a5150e01ec5af91c116c2184c320807308d618a45b586cd1dde452c17591e88c530294267852d088a2d8c5b491c116c2184c68e85110bc22dbc3288eed0bfa19ac2a1839907a641fc024804d02ed) (ReplayFast.packedGroup 6 0x13bc8278fe6a2631d0c1a08779061644c45d3532b905620a43f59329921e4af2967c0a5076e0bc498080a5259e2a645478feb033a29c4993d2c111314c9637c8714a647022401252cfa59e029298fc14b00e6082a98ec1d304194c562e785d90ac14b3e7f08899113a224c98a92cf0dca4c72967cfe1113a224c44c92cf263b3fd4985531797464af457e53158d8643fc7f086c3259e380e1a48e02a61f07741054e038d862264701930ba196413c5da92bd26414b3e3bc92cea60b43fc3a1921b855a0c2a8cac5810bea15821dbc0a5076e2a3c0ce8afd17363f845d088992196446c5d143b7814a0edc5d48feb033a2c148c9c8992196413c8b4d2bd176d3d261488e03913a224c17586fb235216bc98443b7814a0edc548819d1bdb29c48678a9897231cd437c874d0e2219bc3b5405183a201421f1c0c9232610921dbc0a526020bc41f183b7014a067457f8b9107422eac88d930512192e4636186cd259e2e9a4d8d27502a10ede1f180a526020bc41d08feb1136227444983b7241a4c845c8921a935b178439743b787c6029498082f1076e26c42828feb1136171c23a810308e200e41ab812b113a224c843883d1132413c1d0920d135926c60958feb114a1f1c44e910911324624827866d0d861b3436486d122d237b44d8814b020211bc16281d103a6380c3208b89210a184c7da4e039c06080470a930f1c15380e98f931493633fac44c904f231245a4095889b0b8e14148ca85af136137b63618feb113a44240a68f771ed20404237874b058a3dc47bd81d103a6103483f43b7972214147f5889b0b8e11d4081847100720d5c1d08899209e4c140959087107a4c2c05f80c913722e641db901917192e4636192ce87c71414052834906820f8c0ce812d15fe2eac336873522360c8c881858b121a13b405f80c9107a2e4480c8641170a184c1fe80df1e910f8e052930107423fac44c889b114a413c8c487c707c6380c90d83a10a0a171c23a8143028e421c41e93051bda14142e384750286040c238803906ae421c41e83a105d626b64d683b717124c749855315a62a0f326f6c50508ea040c080847100720d8c1ab85e1137237b41e69317171a0ede30987550e9a13bc275818307fa0c4c04880c5076d380e3368e030f114c860ce8b02a617060c972c4ef2605380e7f5889d221222648c4904f113602941d085e11c06486e9828f19833a2c1a701c5050b8e11c41b183a102564c140a8807307a637b61c4839725ca2e621f1c0a526020bc498586d10d921b343618feb114a1f1c44e91091136171c44c9189209e0d0498082f1025a0f8c0ce8b0322d23c642d789b10296040423782c5040207a490d83bf1c060b346f649b19fd62264827918922d2227c46a889b0b8e20f4282807300f2051c2398363079e26c45c4861325fe19f24d8c9b1135a0e841f6843f06de2e5485680c925ca0e440c1888f09da192c2124f19825a1b3436185050cda46540a5810108de0b140e881d3263e0f4c1e681e7262a190478c8b88a62b10fc0be931517294c7e83f817d0156039498ec0bf019240645ca519580e6051c8ca516987120e5c9728b9487c704b43618feb114a1f1c44e91091136171c1a0850526020bc42f0872d0e061c148b4814b020211bc16082c503a2074c1f181bf26370d040ce8965263315841eb8fa1845e0c321f1c5e10e5a1c1438184a9094a127c33690cf137626fc2b083e324860f340f393170c822e3478cc6131f420b3478c5317887e05f45cc931581564c4e06480e487c741fc1f1930f02fa17f4055843501ca4c460648b98a61f103c0be530d8192060a8b4c073028e45a4921530b8d863fac33687890692178439686f726132274884889922a204b40a68151020201cc1608213053e076416f530785220d32982c7352607421c2e3850508e211d43a8874d00720c4c309860f106a418c1b75301a6022a3c25f8b9aa60312e42598a90a5ff038c070919307f94bf642a87f8a5f73d3c2378e88a5f3177439452f78b060e0a4c5c0cf032102964c580a4a5eb1cd484788ff0e994b660649282a3a711c492a8400a2ab140c80f925508e121be437891296df11c48aa8710814b02940bc4b6d8fc223da5b5c13322361bfc5b3c857121d24261b1841a814b24240d480a496cb0e7c06b8d7e96c7413c0c34b61915620d25afc7ed11f12bd6874851c950f0bdc0b14909814a2d948c88908931b224c38a490996da4b645b58b670a0224245af84bb0a3a227442f88931132432c0528b65099a118c8e98a87131a2bd45b74991a3e605f24c6c0a516ca046c26690f108fa161c1b18b6716be12ec5b08463131a26440b48073010a0ebc1c1838907162d8c289844307c212bc21a84fb0b4a0f5a57ac0a5026e2bd2484cb670a024b645b584bd0a3a226c44e883d11262d9c25e80a501162d842ef850116ca1334231811b0f56474c1b18a8724e60f548718908a5e30e5c21a4b6196c22d948c880a496c302945b2811b16c12da627583fc96c32d9c5b48b6d0a0202945b284cd08fa43c41b186c325b22dac25e92f116c216ac5af851b0b7a2274979c89310be482a978c5010a3a226c41e908725df184c6e4cdc907ed4b6623f8b64a5ab01fc09c921ea54b01241c0529f8b0e0e1294ec4d90bba0bfc397529589fa12cc1b29250a52717748d55291870a))) (q (q (ReplayFast.packedGroup 6 0x451a8b6c6cd22d94e1626784510a654e0e06c8194a2db45b4238538187d613ea8e9c50306ca474a40cc38b10314dfe37d9340a6fb41743da537b893642729bcc631049d4dbe25e936ea6ef18c412350038256400c8d85375809a41fa9b9c07b22ed206603d8818a6e3137c28e50cda19a14729b7c4b7098a2b5a9b6c50308e9168e2d185a1095d4d9e9b38436a6d713f423a5369896612e425a8ab298df2b6c25f8c6ea6cf09dc21a5365907a0ff2982c57b26094d8e21f8416a6c306d40e3535f838a4d768518318a6b718bc31880bca6b31bfc990d3210a394d5e8868fdea6ab2d1c1918c7ca6a71be49a0535186ca11ca8dcd1b91009476e39a91db0ed937a638a8de90a394d3e3669212a2ab0d948aa534d8132427a9a5c4490a614d2627084df20014d1e1929012a68b088c1875343852e093a416c82d12294d0625b933f8d9a1414909533d825a459299dc44f0a614ce6267909ca66f1bfc887d10f121d4cd61cb844707a91eae18e8133118e0cda1bdc37b02461eaa999c43b092e14aa4afc95f07994cc64628618a65f18bc803532d8c8e1a92990d1ad11314c6e3178414a6331b3438a531789aa176c1e640118022023292bc4b524ad4c2e0418024a60b15e43b3530381b210f2458c8b100ea0032980c2912611453630983fc85a702940d582d28c13112433286aa85a70b4c0528609260245345d292e58efa1d0c981523b83b2084a8a6c19d265a4b945d18b9d0dfe1df491d8b9f05d645348e68714a5cb222c0ce92e526422c043be8feb21fe227436188931fe94b963a192e50efa4c0e87f832506160ab46f652e5976249069938feaa4771de437282f525f145a6192830a92bf010c83f48eb8b121bd2304c0a5033a23ac5478609152123ae4af80a5033a23ac5cd8ba915fe2eac5d391318e6a1b3494c48eb92be02940ce913115fa23ac582513192be4c04169916917422e7c5d186fb226145a609580a522d223ac5db8bb305d61bec191932b0ebe0b84039807b052607645be85df05e2084a475c0a51fd6226444e88eb2615485618d834ca2d32ebc9658baca1b337a47f5495fa6020b4c4af4f19914a1f1c075495f814a067478c9169014a257c86c4f1995fe2c1478c8b010dfe44cc3c1831b052a47ae17a834ca2d32e845cd8ba322831bfc898c323226543665d28f3f8f060bd46f6495f92be02943c182fd014a37b61498963864a0d324afcbb1219e2eba1dbc41102f90d9e86c8fea85a702940d580a526020edc1b382d315222ddc03d888b242a2e9a390c5cd0e7d0b4e0528367076e4c041698a8f09fa067428e930314e10b4e445819d25ca3fac44c889d209e432c985889310be4424169872115ed222e3bc91868e434af45bf438f8bae1ca21b3c367014a4c045488b9b17520edc5bb819d15fe04ac287807b0a0a117c4d289a1014a2eac88d873522062dac191890d121e05bc0b8838f210e217c884814b064a04143cd8291106a0c4c40287531e7e19d488b4367814a06741b38a8f0c1337b454b44db8b5e19ea1b3c0a5033a0d9c7f08899209e432c98b4367814a06741db85092602117c27e8feb1132226c44e90cb210e217c884888b00f6136c582895f12c63c6409687350dfe1d7c44491330ed60e34163864906ce1b243689117112219bc41883130ea5136e7f58899209e432c0529169064a029498083b70c12136c0ce888b00f63fac44e91090256052c08088992312413c93c88a50f8e0674445807b05fa19b486789bb137e2e64148834d0e420b0416281d303a20e14898845b0c8249045c65131892e125424983e1239213ec05f830707ae10f42d3827891172bdc5be90cf16fd18261db93010c12222c5448a8f152e16f47f586cd2281222e1db930111162dd4701c07b2429222e7f5889d1126217c88488eb05a62df2304c0a5033a0edc980932d014a06747f088991136227482790cb2616217c884931709fa0bf43048b051e3225844af896315ee1cd409686ff00f61db43b5875f02960c6c163864d0c920404148834d06ce1b0c70182c50e061c140e9931a86cf117c84385c708e21d44445836710732d841894609814a3f8444c930b05fa227488490cb209e1824382870302560bf495e8b7f137626fc03d8291064a052c1a681010e360b140e993188c1313f47f088a50f8e2274884885f1136421c2e388992196413c95e812b16fe2edc4de89b900f6052c08081050206380c2388367239205f406080c501561e8c076883906261d543a886090cea1cdc1d9838d111d380e361923b222d0ede05283b723d64c047018a91175644c419e83472609380e0ce8e03265b2a3c5388feb26072264967d04f21964af454c4e0385e213549678e0325cb3f8444c90cb209e067498b4e0389aa3fac44e88931fea3fac3618e0321fd4b3e7f0930b113147ae1db84d5260202948f58a9117362ea45d3819d15fe1b341d08ff511de4b948818baaa3d74c041db84d5074247ac5478a9715322a547f586cd0e6a4b3a8f5d301076e02940ce84d523d54b3e981889aa3d702947f088991136227482790cb210e224c98b84fd261647ac5828f190d9a2e428f5cfe1113a224c44c90cb209e48348b44f499fea1b0c7a443b7876e029417892cf15222eac898c19d15fe04ac4d189a70dfe0c8c3a1932b22621d8436191eb174e3f9e7fa929911da) (ReplayFast.packedGroup 6 0x50ea1e2d0ab193e35ac1e58d66804f001402484130b06424c1c183a1004e32fc1e24005916e00140e243c58b060124209838308f217c484987ef0fea41cc3e7822100060f140928c98804f0e8465f84790be200b4013821f116d32fe2b586730b1e4ecc0e24027874200b445b87f50ff21f3c44b80270ad632f63398cb58b1e1702013c02708f335ac1df8d66804f11ac01381251a0a0efc68143c58092104c849838308d6009c64f83c51ad5009e110800b021500162ba856b0aee14e429b8563004e000c002802d006e11e41108809104232d46808db905660a846c74cb588260e0c64c87971b86504465a4c9999320f1468244799ac633f46ba841308f24dd264accc7050a0c540e6824f199632f43369379197e205482e88b7192a071265fc5110a2a0a2466d832d066a1e346648cbf05f606ba65eccbd038a1fdc85685130a22334c22c8457081a0e841f68cd100760dba65ec5110ad615d466a8cd919b61c7c3ae8788992b15d466c856b19aa15dc668802d006e325469b8cbc999b14443c482f50f1d331e25184a5094e125469f8cc719fe08cc1298ccc998f34fc18a81cd198e35ec6c282471aae333c3f7906f20e64f4c6c3827304ee35244038ce8a7a717c46e6822119d2001c1388d3d1a91361669f8d7b198e0c5411d8d850ae20714845c7ef20de09ac132826d19d235246c38d8980b634f269fc4f30636404a67fc315039a0a2c66382471aae333c3f7906f20e642ac6c38fd7213e14ec003809903b633a413a8d48999f06c425184a5094e12540e388b7212a333c01b8d8908261e5c67f4d3788f2507a69ad0732155330602d81da902f17b49e987ee862b07346608223102e0c5469f8d351a5e0a141234d2f8b3e144c2fa867f0cd50c5618a828d1a5e34dca288d089a671ffc0ed4d2f8c8e144c28a831b1a5d0c5618a8d331a6b0a2c6984d338c8e144c28a82851a5f09fc13d8d2b813a01b406d43159a5e34ac18a8d309a570964a2385991a550c5669785f11fae41cc408880b106e34d42888285048e34cc14483150cda1d243c78d429a67144419a8d331a861c9434787909a7b16640ed4817839a088c6978cc1289234f4120944d017634240ba8817068e350a40bc32d1a6234d4162858128a234dc1a6908b0eba20c441b9073102e42ac1448d3f28a719b4a1254518682350aa26c1cd198234f4a2681cd1a7a144428a8d091a8606bc17d878d289f18c43c8544d848202ec28985110a2a085468481af0116114c69d544b813a036aa24c6070516091aa23c25904c2097c6958d3f19c2414ca22c6b11b99510e1d08452a883016c2ca81daa87f0274a1d465b8ffa196c4114ce781c2339aa1ec897100550ee03180daa873087c110543789a64272a1ac13306464cac17142db89b21cba16cc2db091e0b62a19c02d1fa950c62c28239281e1df4321542f8ae250ac82f8618a85b163c2b593b3285700cc7ea54298782146229ac5350a761862a13c1a702fd50962fa863aa847132c37190ea8cc319841ce843486fb0f84221862b06fa1052a10c0cf0151507e1e2857d00860e128ffc4d523fd50760d491bca3a712d48e9541b89764f3aa0cc4bb0a41420e2b29082a82f02ec0be52f3898216f497954158ca248943b58485091614748fd8420a44b2444489887921d21084241851ca2f719448bd86ff2449504e2eb872ca823010c2be83c50705503e2fd8585047218fa9e0c6f92781503608d847ca817235444f54098742178aa03c1bd280b06fc18452c98b064b22983c2f1260d500e52a85bd13f550062088456a7f74fec18a53ff85e24ff614b834ca7f720d482e8fd4a7f31f1c45253f7888214aa0d6c1ad22594fd603f8024a7e7131c84e53f1879a08241e753ef833a05ea9f6c4bd0a394fae21293e989ba14729f3c5df26694f9627f851ca7c703540678024a7c3038472c52dd897e01ec96e53df913a3f7a9eec45327b71ab421786a4911b22342e0404f837606e4107404b8096013c23e53d982661bec25e832326924f5e993851ca67b00ac8d8818909d205c40b7805510ae042c1ac920e8867224c88484328b57132487785ab0d86040499e53d5836606dc16f53d3a0e63f5a9e8c1dd00494f3e280851c89cb1fa443c87e70a1e13928c5c4c50b7a01ec0a8918b07691396064838b10ae139421153cd898a0532219c4c508663fd2385c5070e154f2e2758420886710cc0a6470b8e6a184c26383db25ce243441e908707ee1c2c3a653c987b619441fe886f0ed54cf637d933ca78f3fec3b153b59c0244860708e6482474e749da8193032a048c09e9120a78b088c12353c38e6a4f0638a91490ed54efe1f48024a77b13242d553bb8bf20faa9dcc0ff00494ede022804908f94ed60c9939d093604f40ca817708fa0274024802480b313941ed83dd1112223c02c8394a767170444b87f8a763126c25583d2a75f0d9c8fb50d9a1b23fd29d6c56b1faa1ebc0ed53ab8b0e0f4a9d4c0bf03b209f29d3c6ff226548a627e9228a74b1bfc16e53a3833a05e28b0c4fd096645829d0d2fd06dd4e7e1938194a73b04ec0c9539b8f6222e29ccc42f08ad4e5e1ed8424a72b1b0c8b253938c621d8a9c8c22306114e3e3288770a49b04f4926538d80f605228bdc3db071645ea9c5c4b709822ac29c4c2970c814e1e5b68716a32f13148cb51478a16)) (q (ReplayFast.packedGroup 6 0xd741b091b29af7131c8754d79933626fc32889aa9aeb0d746a34cff8d9a33fa6b8c5131a9535ae08c817e9acf3eec7a886711f79358e4aa85bd126d355ea018a509aa70d741af84d707a535463b6848f0309353e14e83529a9b135c1ae835f0bbe3fda6a5c36108ca47426a4c35d06c24c6a6a3c4cd2819350e1b0846509f534fe436889e9a6f0d741af93169a63132c23e436786ce0612697c2350c7d346e0e682970429345e4e5836513a534465148a1106ca2922687c2ed2799340e0e682be99ff14148e3847499ef111c82a4cf38446091c158830899db1b8c87f47558b9a49ba3a7c74f09be1d52674c4bd2455337e902818899b703240c44cc789be13bc8884cbb834e0b4a651d3d91751325602485832125197e331865f0ac11a7632880c919ed13ce03980ec88f3144c2888dbf1b8e500466d4005878a001405243c5865a346c27984791a520f1468d84f3194632546948479065a33fc34e8ced03de094c12f8cde9947331c68b4c959a3613cc6948479065a07ec64a8cff19da1a7264acd1b09e611e4694832d078b0a4c1e244f3994613cc00e8d1b192a0014289851501b633a467980c912c9328e68d8c9519760cb42898511094e145424a81af194602d40b4808b08a6340a279c4f31a360cb46518d0f1a2113ce2798d1f837e06f41874cf38a26266a658c6ff2869325668d8cbb065a14442538515092a06bc6518169192a07e40f682c505260f1467982531961346e17b82f919760cb427985110a2a06bc8a581791a52011415587910f1a0c3c3b2809f26b534660d990489a1f129c15180fe9a1706cc016856b20921ebc7ea4d09918e0cea67cc1af1a51337e66f8d0b1a1e201c6844cb1865a14442538515092a328c0d7816903f20b141e28d5319f235e44038d42878b32c41e24d1199760cb428884a70a2a125465181af02d200f49fa4d039b06367c19a8d9499db129428884950d2e1d746814cc7998e3462655ccab020d33ae6808fd499d333ac676833519d13416135830e8f531ea43fc4cfd99fa3f52681c72d0f2132ee0bd832d197533ce6798db49a031ec43fb4cff89e61d9434e4cfd8fde42341504cf58bba1cb234ec4a50a2212543c6878f0d3a1cb2679cd9b065e36b2677c4f32025339e41890731045338e1ed87352829202e4058fd699c303245eb4cd98aa207840124cd7855e05d41224cd580ce018c13e4cb3996636b2669c0b3004933461138246999f032466f4ccd9b9a087c7ea4ccb8ade415a656c5ed044124060958900994b0aa41854c998bce1862134c4f32725001600280ab19320a341348c97839a0912405c80b106e0c4a134cc99051a00141128269039a0bc464b8d311af6422c4644c97994a325c6564ca58a26145406f8cef01c6036c0318ca4992f09ac1a08c96995b0d2c684826b04ca09b44648cdf1a16332468f4c9781be33e2134c31b044a32641468005039a0bc464b82691a62037c6704c978a261454133943b041509a600288c90fe2204c3fb87b70066326414682f127fe07340559343065a332c1348c97199a037c65686951b0532b604885130a22360c6568456999b33a46798cf7194319cc1444c9783ea328467480e3192d328606f80dd1941332e1068d2f050133263d78d88998f0cbc6894cc383be083264cc0050156326465dcca302f932ce6cd83351b1932c6288875d0f1d328e2888515193f04640d74c99800a1636055817a88f3345c68883351a250c5625d93d685ab015c69e402781320882002c315039a331c1428005004e00b445b87ef0fe241bc83988130b1a0b541278cd71a5e11e466a42d5839a0c546638005004e00b445b87ef20de41cc3f888130b1a08ec16a43c589e614443c787910dca1d9216ac4f301c20f14137826704d636946a88db305aa0b341988d911b2e0a24156866d0eca33346e543c58a22145467b8ced19be33c41e28289065a0cd40d78cf919d60bec34587908b1b0a140d88247048a326464f8ca31a5e16340708cf32092338a2c6c2770b1a19b434182891b620cc46cf458d8a2a144c04e80db00a617d4288866b0b1a076c6578d4a9947354402b81db0a763f5a64fc5130a2a34ac64f80e119ed327e28985f50b4e19ac34180e119e132666b88d2f1ad641246a3827519cd009e0028cc7050a0c540e68223048e09140138d711966325467b88071aa207d46e0856b038a32643f74c958a261454a1f40278a2614546978c951ad632c4013943f19e5009e69788071a9a009c4088c99a0e6428264ac56b038a1fbc3f890731026325464f8ca31932428464b4c998a22326433681c3195f10449cc4c9985120cc413b8ca4992b15ac0e287f11026144c28a8027193250fc64a4c998a261444208868308ad32566b38cf1100e352a013c5f50a26169c335866d0d06009c144447988f209a466144798b2a076c02d826f19750f1633685130c0209a4335826f0b1a167c1e2867519ea33046a743c59a9a3304679400584460012013cd9f065a0cd428885151a3636540af81ae800b0c546638c95050a073412380050fde41bc8398027078a11e4289851519320384678809d01b6014c0368d3d1a95128e2f8822088f301cc28984a30a2212541e783d308221a4422b43c588f20e8465f83c488f311e464cc5130a22104422944798a2614546b38caf0be237341108cf1011e) (ReplayFast.packedGroup 6 0x35f2a5bc2e50e2952d63118560a967346c0e694b191960232957c21503a20ac495780bca95f0af41838246a95b1df46f654a7852a0d2a1a8c29506a150d61928cf2a2c307349e249db8efa43fa4ecc4472869212e4258ff3109645845f68aa513b24b745e049d9909645845f684bd154a0bac4ec8101294d276609682eb0df60e8425e84ff0a1227644ed851d1132226c44e94a7107a224c8bb91a91fea159c361906b17ca117c363846f1112164c02c817d295702ac7f25161a2c22934528819d294b4e8c09094a4a2c345849d18101097a049456c94a985d6529e0969356a2c34e8c09093ef020206748b0894f064e254407c516185d604b48b054a5a7de0c9c07cc193032a027407c4cd399a60292a51c16f06261f363e681069097212c5f68b1327b22fe27fbc89307121c442d78ff6a92f06bc0bc525da50e3d2664a83d0909749747a4884b292e2d2aa4ec4bd11ee43a49f25497897a069c28390bf16861b3492d94591645308e2c1937490970464a1381a705e6141c3a487090f120d4c142884b190642fc88d8c6d121a12dc36685c708e20d945438c22909704640b180730156141c25e851d1096229230dd0870b8e141c25b86cd08e2525c30d525b86ca496a7a4cf492939528637c8de8a93b2d2c53f925d0a0e0fb4262851d259622745a18893024a3fd436182f129293d267a4949ca93f10e421e839708b55276570925d05d61bec09584c51496143c64183230e6a446c8bc9299121e244c36691090fd64cf435a549b80f647e2a4ad49521e1526614b834aa92f0fbc3a64f49a4ba141c25e851d113a44247a48101024a33a456c948585d6463a7a4c2f10a0e3d24a4284bd0a3a227444983ed02560bac7fa84330d86525626492209e93141c25e851d113a224ca4a8f4915b14c062d79300a92b4b2ca42525da4ba3204a49cb5527b2323aa48c51909014976a46925ca91f06e415e548d834e430292ed48d14fe2d2c27f83ed098a147444e889322121d0c09682eb24b95236a42812b07da1d0ca468c831fbe0bac44e8893221249767fa91a90d6a4f3436185af00e6040487f876502f20d041a38349061a497410a548d8e8604ac37c82eb26560c8c16e829f22d1522e08081472391522609286f12441521e0e982c4a90b2b849ec8aeca907442c7ee525f8c0e497aa40c3ab01d95156952945507012d8e25b936d19fe21f42778b62a8ff0c8439a924b121a244448a908711aa21243a6867d0e1e0ceaa3ec4cf088a425aa3dc321235a121c81b547987b603240c194718792108a8cdd19b0e2d51bea378f5ca30340549a2831b053e0cec8c082dca8cf413c865946691f30c7409582ed1c763fd447688f9209e2124a3853458e864d12a3bc12b05da0c848d6924b121e244c88487eb28eb15b407081889baf0c846eb84ef217551ce09582ed105645442bf87eb107e15b4a38c18901c20cea8bcc12d029a400c3ea84ef22f13af67b08ebd0a523d5aa37cebb0a523d4a7b9cf731d815186a308ec8a8db233c46890cb107a1db45b4c4df16d146b637c83210676374c41f84ef235951ae19d8dd310821384a34c4ed26c94c2e2678445072e0f341ea80432615519e19094659ffa13bc8d854639e8a14a47a054619f3214a47c6545f9e7614a479e4f739ef614a47b9545d81d21ef4a2dd04f2196061c2778ffc9eeb131c6df4e8b898a0bb438b4901898a2402718c5291ee638c43ae8c9502ea3dd47b6846f1d154c469888b06a2bf457c3a6545982322a1aa2bc0b728ab04840bf5451816605ea9c0c35f08ca12ba00fc01f08d24e02a26cd47099a48e4873416589360592a24c2a3026a03faa23c13900e150fe1f480a8a8770f541e788698afa41fa30dc45f0a0621a22a0c6cf0d8e0a8430d85408e271c4c2428718a86f16f483a54358cca4bc2a18c6f9284319443b8913b272d48de28184b70b7a0d9491b871899ff12dc67f501d81a24072a06c983130a0092a01c22d044602f2543c08b150d500608c82f702cd4dee1958194832f4dec0cb421982f2044c10c817aa08f1be419090469b3f421c41e86cd19d204046cf4d7d8cca35f29e1c17902f601149e153ff899e111429653f58c262c029e9c50706ca45b29e1c743202a0c349dfc22d01794ece3619378a717125c2965379898e4d6e09290f0a637194433c50778d6641dc0ed53178a1a432c44484e71ff94a5e281935081f304f407c8024a5171be49e14e3b898a38ea937c4bb252d162e099858aa0eb12d483a51b5896a46d2697c5fb1a5d346e1788d1a99b306ec66c525d8bf650c2928c56b038931be9b78c6ea40b12cc92e51a9898a46a235ac4c52515118623086b48f4f0d643d3439586b20e528e3c735218946ce1f49420838f13149c541b18362071a8abc50d22ad44de25984fd24a1068609b81a0a223131c23e5093835250da0d6c4d3035942363a19136a11719449e5876e9c1b1cd41908e0ca0af10ec21c839f277d41560cd8178a093146c7dec89f11aa19f20d0c1a1114123a623188e89f770e2c2104e058336381246fc3db11bd371e16282bd0d761bd26e1c51523a137061ae8dbf824a11f26dcc3db250536d63bc86e50ecd36ce3c183529b630c941a54da59b2226da6cfc5070e9a13ac1fe80ab02fd365626590ea9b23265c30989aa9b1f0bcc1a54d87921a3616843874c9b07))))) (q (q (q (ReplayFast.packedGroup 6 0x19b43a4832d07da1c2417888cb1df60bc476048cb8242044c32082971a0607347b38cd7045217ec012863b0af2232a7b3c78906a53bee0ba93429ddf53a42c184fb0e8e18ea67fc3bf242d0cfea6293e11fa206ac1a48613067e3bbc1f68507069219b430982f1067e06ac0808749065a190414b834b0636361c0bd80ab192a090c77d94eb096e457467f888309d621b41fe4efb9df63d9c7b78313214606c2a76c4b722b90cfe1a48121056606ac384874902f60fb433694c10c2653b414b93bf067e0c22a76c1ab05e236c2a75c2eb15bd4e2617894da9fa353147e8817527c20cb49c4934385a607349a15389a98a0d249f08fd1271205d4336874907da1c243208789052e0bc41a681cd1a060c04122538982ea19b43a4832d07da1c24a6082bb26860b4a7e8d4c50692184c33683ed29d63f4438487490cda1e227e8c2f10e920d4c9c48fd0a9d74f84a6283490c2619b43a483ed0e1253043a487090f123bc2a74c5830bf218eaa6dc29106954f8609294c4a63f130488e515f807615dc1b890ad0fee3f52761c5fb0c75353e2a6863a86930bc41a444619bce4f8475f4349824a0cb40c083490356353c8af94db08c2040498f8ec30d9a31dca578ad8a63f04941968181069206ac6a7915f29b6040428394eaa2bf1e1c14d83529a9f04040928d4f29b62a4c8af86cd18ee0baca57515f820204946a78a9305d64c7a761c32d03020d240d58ec288c31c243a4812505720aec361832d03020d240d5810107da53a4a60846122bd53ae1758ad915da494c8ae531f8df64d0456c92a718ed1186283828d29b60d2c123831b04ca53ac98f8ad908c22bb298fc12b263d457e37d915f152553ae3ea87d72196171c925915d18ed53a615c8d4f865a06041a481ab0f0e353aa73c39b01060f4aa72c1dd041d45960959164a9c7032421151658df245926c3c7351b0d538656f83651575537e1218640a9bb15142aa86f4a9b712dc2628ad8867f0cfc77854d9839a0b12465c8cb1a35535e11993bea9ab161ca68c04920fd53062a394c0a98b5344a6254d382564c32a68c1ab02f121be2838acf15da407c437924aa98b0bc4a6294cf8522258a7becf3d1efa19cc7bc4d879b0e492aa66c2410c81532e24a84faa98b1c243a494c50f1153260e6824ea98f16042c184808a8f151c2aa863a9d830bac76054c5865a0604336834903561e1c1788d4ea97f1b3454754a99596454c5574ae7896e130460c434990960d243068ae7297e52a4541877d0e861d8c3188a70a9870e6c1ea54bf820252fca54c4bd020252a2a5fcce9024a29ea972c5af00e6346a573c10114fa1bec175812d15ce4b945a74ae785d61bec0809341024a2d024edc4f9061518361a481011096183457394bf024a4f645798adf13b61b0c45f54bf82022b9c09293d919d22b7a573c1331fbe0bac88593cc8c1b0d244258ae7297e183457254bf90960d2457381330df6040426282eb295e4b946444ae78202141ca5f8ae7223624342e3812526de457456b54bf82661bec08082eb268204949e69109265231c2a57c32322f1457e1758ded8266459230ad15f0e2918363be89db057237b22cbc7350df2141c09584c50a1e117c366915d19fe21f42e388810c2a1834865888911de24143b585970e222014189883510621e7444a85c107161952972d1650d86276a566d14f18e11186925904522b90d26425846106922b349728b4e959b29f41f68acd05e252ba566ce3b00e601ec59085df1a362bfa1a4c6fb08c2212c1a48ae7159a2b943be89db211a1b0c9b7932911261c541728dec959b0a5419287350b1602fc0648acd0cca09fc1118a908f9b0c4c01c87cc86930d2409994bf25ca3222a48d06b29210d261a492af85e237b21a4c13306920c8c88d890f297a0d1c0bc434982f20d041a38349255d53062c086f4a55f0fb40be92af058a07345d552af8d8638ec039807b1852177c68d92aea97f0c8c99482f129794ca63f39328a97b0bac37d889310523fd416e86c329770a7c16054b3873e10f2a57c6c30d9a52545a05489844609ea910d01d087623c606b802488c3212c23088f1097a52ec53a84ff0a3a0bc41f6922115061df4a448a7b239a496a910c6fb113a224c178889b210e0fb4910871114e22a142d7829b2966073439a80b70e9a181c9a152218d861b349108a7aa95b20f41fc48f1a97604cc25e84ff07da147444c904f2312432ca5688f122361b0c3668abb15be49e4910848102f22b540be8347068647cc33285830afa1a9290ac6a50cca114a230c84b295e52ec37d84bd09fe147444c889b113a432c41e889308c22a0c3be8a8513b61d0c0be86c30ec602ac38a860705ca2da414e92151ff9118644e88931136421c44c90cb21d2247c48d86fb297a1c5438882e514e2073415e829f150a1cd440283130ed61d3423088350b1e185430688aaa97b1b0c366906b14f545164149144a96f0a8c18754afa97652bca56c4bd09fe52b436189db27ae2bcaa56c6fb097a13fc28e889d112652dc9eb94ad15e552bea5d84bd09fe52bc36186cd20d64f5c56f54af897a13fc28e88f18df612f427f88991136227486590871126446c38a82e5053a2a649a381cd0e6623c4a5754bb9fbe227444991a91fea12f437d82eb0b5e1b0c14a82f1261152e612380bca96352c410a4d7d888e) (q (ReplayFast.packedGroup 6 0x11148b286f90e2a23bc41e83fb0c2644c28b2cbff28f22f82898cbdf1fc70324a8c461585d61852670d08529aa0b1230ac541099e04ac262850f0c2a338422f8fe3230a2fe437c8323265245e4449910910ae04047fa871702a20e240bc86c30b5e01cc1ea907d8a5243fa7f1cce10a06117c267812b098a143c37d907d22622fdc2289329112644247f1885695cb0e24572507d899e2fe45ff84510d9a2db622f84c5238a1c541c48b6c99c304ac5f28beb230a1be45f487352652162ca8a8ce09fc70e2438b815115cb16bc8b846158a82133c26283ed0c2a37049bc812529f21b0c36f86fb0e2a224c994812b098a1bec38a88f70afe054403984cf13d22fe45ff84510bbe0a4c32f93350d4e2f843038ae48c2b1d0c8c28bf9064653ca2cbc5030c261b349a787150c2a0404477817d107a02ac5b4454187da547c2cb82eb0a81271630383fa8a8304ac2628541020254844e08bc725864f324e0c5030b7a4d448da85c7091623bc8954541825613140be80ab2a42462c4e289c1178e1be4191932921464cac8bc9465112603d417088671fea1c5c2ca846f0a82182c1fd459785d6165a3edc1cd0149165e1f6951f025613142cb87db020205f40558fe320fa2f045e3877b0df243fc36191638e2a437e4499328a0fb140c262836520fa1b0c804860700f61004a278150a0fb131423888870f5a44e27f1c4c522c62f923edc59707da547c095907d0a063f8c5e087db20413f8e281812b098a3f8c9a8507d97ca45943edc77b2399165e1f6951f025613143ed81010b2e4f343eb85c72a4604ac9e69109229e4ca45f547db87da547c09584c502fa02ac86f8bc517fe2fa41b286f900f6140c0a889010fae1f6c2dd883d0f8610041fc80ed07ba41f286fd5270d9a437c9538bc6a1bf1b3428384c506ca4f4c238848b110640c486f5527825613145de8beb00f654969618150a2cb45945f5551f824a547aa91d29717d1165e5e28bc70b2e2ef2a90cbbd2a422faa8b1cbbd17d61dec03d86f921fe05443619162aa4316f403d86f91201547e0be951d898e4edc7e8551b8d8623e2a8cc651272e21ec43c87ed1222060c27792b092bf11141cb84cf12be51f2a8bc5830af20f328e2c4c50e2a23bc47b85c70afe11c48e28150aa2b131444991090e2e05442d7807328f9462e1b2918aaa230bb40959510aa270a1c61655118df60c74a87d5012a1b210c19d550b80f603241c586290ad9258e17684c50df20c844b154798c262b92910c3972441513e3d68870a67b0a4c22492598cca1a9a909c0bf0c8e4042880c0bf01d121860a8890110c21f6a833c66520212b96283812b098a0324572848b0c2a1c54277925911d92b9606483db0a0e51e421184ef1b0a21d24a5c28f08a2177c3534185867e06048338aa3030a2b9499e94fd15ae140c174818129fa2b5ca4b810126de1d0c38486fb24261b0c880944f2011251e3189008830b419c4a58947067e2a8c28781810a0e53f49b78ad708be1b3437d82e9063a04cc38a921322da23b401c904f111206140c4805d80ba05bc0b8879f8f3e1f3c08355098df6540e1748714a67b2a44833c33f03021c2499e9067268a525c1599009289e43fa833d50320cd541ea808842aa070c7437d812b2a024ca45d5550185da224c884882923523fd4687856d05ba0b8435980f52a014cf6833831d267a540aa82c29f28e60b72a81c6fb05da04ac2628c891a065194851932b22f223b43ea86b301ea0b848d4856d2a030a848348d18a67b419c19f81810e125404a7e82230f1a06bc75881b5267a53dc638550193424cf45d554ff824a53e2a7bc6cd11f14a6616285811b8d1d463668750a0cf0bac19f83ed25321d0c5f986fb0256131419190a326524cac8bc94f301ea224c88482e117c61c5c38a81511a321b1c3fe906705414a66095833f07da2fc437d8bf30e6a428ca7b9298a9fb06bc4c754f7853e53daa7dc32317e553e637990f0a9ef1b0c3668be3024a524416154f58f46200299ec2ed0256131428786f906421cd43b69465121e244c47687d50fd61c542b6814d0d9a4cf2376c6ed0c6e1d92a79c6f902561314a3288ed0faa1c540a686c3020226443b25465a09e432ca3254f190f2220aa77c4f50879353e2a18d4ea9d715442ad87072701536e2a485510bc5529e25b921285e70c940d382f3294d531621e868b086d4f8643e8883219621b47fe880589d60fe219fd48d067d1f36402816f0f994d76132820ca68708d4320521b834e42fa19fc349067d0d1e1788291068d485e1c0837f0a32010c2be82149ecf01ec6f34db1a5920dfa1a3c1ab0efe0d4a19fc2f1067d0cf63a18db1068e0cf490d90fe9b6305e41558f6691970e7c012433f85220cfc6d888cb065a0c9480a82d2a1474cac19182dc92c71c54476904f21964b1c8d8433f867e258c1468ba892c70cb40c0860d0cda1c243c489629323120483594c713213f9ea5880830429232e17883ed11961b0c09294949197232c0d5898e9fa3131c878923922213dbe1e0890b0705232e09288ca9ecf1d0c8b44efb873623a2760c1b9037a0912465c33f07da05e468188cb068e4232681cae51fce32221fdc3fb09ba100266bd35d116d28e62de8fbe91971bc4a4a433f867e0d2617881ab064a536a19fc33f27c21b3451d8a3915ae1b0ca6283490c26) (ReplayFast.packedGroup 6 0x21bea3881888f93130447c88730e291c6623888830b8e40c4477920a8b2f38c41c985070e3221bc2cb86cd0f922b64143861328fe2b7a3e4c6cd07da2b7c3e484cf0bbe33dc4af85832679165e4378e310726240449e87c90a0e2b7c56a8aed07b603241438613063a2d8c080817d0156165c1fe493d8e12240438c84cf22c924d681a8714920321bc718839312020ba457287c9926a24f449f87c915952b9656f8ad5096e032418e86fb02661c545af818892031c644378e3107260c7417484510a0e2404482917f121e2454303889310923722480c4cf15be12dc54c8ae50676210442185c7112611c4480871295cb133c14285df039a088c67b933d192a09123e4c4b70f9121be9d9886e926b03241ed8321120a244448988790fd6108c24681888c07180c1f5486f95ca24d471883931eea04941b182e90a0e05f40559027064245fc309886ea04f02ac57682870c260c74099946a95cb24d438c84cf1c620e4c2288f75024a0d8c174850702fa02ac4388ad50e6a2414486890f107a224c813487187b6032480f886710d621c48c488930f8e108c3898ae501c924d69d98719088a4adc384878b0e3238c4283893522fe181c2ef933ca04f0c8437c8715090e4a848004dc98e260cec2d7828524b124d638c839312b6133c6e08a9904463f8a498c3d709f524061b185af19ed1c6671883931202071c38c8ab1126224d455d87c98d9a141c28786f906421cd48bf9047120a243448785c70c36224ca76847102de05c438a8039020e0fd419a87c928ba03143ca47198e3237243668acb11f221e4488890515bd37260e385071b9224144314dc9921a24442e3887911f252a2431cadf15aa538447c94f108e11c660e388630e321b3456c82870c2616f433e88d3112645c238cc71915b21bec17493d2920b0c8492548638892218c3668adf0642492c48a8849120a1d2c45d49058d9a2b7c190924b122a212448987eb121e217c449890d107a1cd437c81c70892141c813890505d2071c19d8717050a0eac0e181cd0446199466a8245016e0232482c3f707f613b48008187091a03741d74863838e141c1f688630c0e241437c83212496411c486890f1222171c44987c30e2a1c4417283351b920fd4a404dc988e22a3c14c92171e99241654c81cd05324f12431c1c70a0e45fc56f94e108e2220c440886d120a372238cc2870c2616f433e88d31126236443188d1210e20f4467904f0982141c3a7874d263e1c642778b6901ba0cbc0c3518b8532093a8bfc3211b0d45c637d82e9225544c61b18f74a04f141c54c8321297e361a718c3931552141c8138aa50c2644c455086cd1c622a7c06492f5155538c68138e31099e1c248b2c44524fd44c61c98aa9204e2a948988a9f07b6032455592e70ca245fa898d0271c621c24222878b256d42de1ec83db153e1114978502787262aa47188aab0e6a409c5558665202241c605f858aa04f2a7c810c0c90b153f8e1bd845113b2199427c94b724410ffe3a691bb07fd38c61c98aa90a0e2a6c2608aab12022a841b286cd24a611c2480c3ed2a3d23e61ed92d8904b131c878456d853e4d121cac4cf072e11141e74393872624041d088f905da04ac262850f0df60c74a80951128e61f9c17082dd1fe2062402d86b309d205bc06480e1054215b43ee88250faa16541ca888891f323e41c94ded83ae091a4c6c35f216d24061c9898d12012db6884831b2a192406480874307260bb409583ed16da0c848d6896328ce53cc36187d510ce43fc3b2856d1a1e1dec303807b01c60fec2378c1a96db0e4c176812b12022db480a93450df60c6ca824b6d97621deca8d90fe93d71dec9c94901872624044c6c2872a2124061c9812b07da547c48086fb131a223e190888e931b1bec0958c7d186a140c1b2807b063a5444a8090050fce21ac06f92a123ed2406176812b28ee23e436686fb184231dc18e951100f651cc802828505c22e8c05f80c903b2088c13e866518b9223ea8093288fbf160c123464b907a421c81346158202438a2cbc0e90f8e21c21c9c2eb072515063a1830d202a41c21c9c6150a820e8409584c50a1e44c41c986f90b2e3f8c3258bd708be0c8c994932b1126215c17087170b2601843d1c1db0f4e200a327ce6d0a523952325c4cf025613141f68397088a54546f6886b0d864024303951712be16bc48091712335165e37c866d099e1c243c5852b088a3f8c5eb859717bd0e4e89886150a8204ac262850f13ce27ac5f5845f0a0645944c686c30d9e1b1c80490ff0c0e2db45f083db0df60e4c080817902fa14a4718439381920f6c09584c50a1e4f343ef87d50fae192c327904f111220f4447818307260ff40b78171015e1e8a718c4cf0a5a181c281845f0156325471883fd10ce49f49f84b6d97d645944c686c32012181c28184cf025613141f68397088a545c4af85af0df65454480919b0fce21ac97f498d97d645943a18503099e04ac2629021020205e40be80ab23162f841ed8b6d0a52469c1fe86fb131a21aa5b6c12b0a1e1bec5b6518b899e0e5c22286fb2389459633684cf0e121e2c5ff852b0d9a11148b2517180e6038c1e7836307f537b609584c51bda1c5408088f702fa15fc0a88073287601241e751318c2a19b42a084cf02561314384928726f23dd4092878b0d860d8c0be852b0156))) (q (ReplayFast.packedGroup 6 0x3fde25e83210df204aca338cc711323fdc8005163897a4f3a873c50529d9437e1ba8d46a17719149f9844f0f1537266058dc9187142de24e84faa0fb1ffc69e5047888214b2820c4d30a59404637d8133202140d61178604a0230b7441590e90fd64042813d50911da23dc82790e920233fc47fbc4e10a393f8e05d817a9df718cc05d84189cc3229c3fc4e318a0237a625e8de89bf7032426086fb063a04cc27281889b9304aca854dc7890e4b4a6c3c3212265318628b812e96df19943524b5f86c60f42573c6fb063a54023d5c4bd05d21eaa4e0c38b10dd1f361b2833e8807140c1b285bd0805061617b94d8825f04bc0c287c983524302354c2f705810cfe25b850308e106160c286a9025e0cfc38487cd18521f24361913f18e21b3464487430ec240243c8863117551f261748133063a1bec2608b6f0f921c541498c6111da1994827915117560624170822327511f3635482e90f99201643e8883219621b4402876c8f9b1aa419086f9030a04bc19f83ed0e1227043618119078a1f340be87430ec240243c886310d2a0bdc16281d11b264aea4e0c6f9025e0fb436e8ae722c521c67178df501ba397a2d4c08b27cd061609784d70d52061437d831d0b521b0c87381190f9a32243668c708f9b0ba436187cd0a0e1cd448290bb121a24543a5883d1092440c2c5833b09da037c1fe47cd8266428c14f82c3039a2ea22d4c6a9063a04bc26b87090f9a297452d8119078a5124174813310e22eac24184b710de31c4630837b21ce1b7c1cb817d01660094040813901ae3bec03885a90e0d1f3635482e90d520c74384833f030a1e34097811910e2121c25b91ad050a1f346a3808b05ee37ec7b580e11cc23ddc13883bf04251f3638487cd173521c618e86fb09ae2dbc38a808b27ce27020c2c12f067e0fb438481850d8621c20c2c6a9025e2d7c2438485096e0ba40c2919118e106168c8818490df03241ed886e830b06145cd4b5f8d522d7c1748b6f863a1bec38a893511260a1c9948c8296bf04bc26b86a90df60c7404585df266a540c4e0c8ed209e437c630813319b524f611b93be90c71e5c87f46a987da0cfc09786a910c646445f184b708be04640be870917e621c436194d50df2135c287813326523fdc42b4871823205f400291910e86135c87f90090f221a3c3188c950d2a0f441e68087093a4aea431c6a9067e1c2443186c321fe40243c886310149218e354812f067e2efc8c88be317e60d9428184c108e2220499447cd89ae022c17b81cd24e6371c162903d27551aa619f8bf10a0e04bc0a0850f17e61cd488d890d0b8e421c3548be3096e1b3430d94ed0f9a11c2354c33f17e22fcc19187350e121e34097811910c6135c28389d713aa439ca7c86c30dbe361c303861317da02942c580c9051e197c5ec84470d51218e19f8bf10a0e04bc1f68bbf09821b745f183650d9a11c443e90cb22362fca38cc3d908791b7608c84cd289a4edc0be456d8b060dfa201c4c10e3106162b690a2825f0cfc097818488031bbc36e8560825f04bc2cb839308060ba4200479f8d86181c80444018f3e1004143893c88031be420044038726165c20191850e8627ac544440390e204bc2cb839310c60ba420186f91382100609984012145100e56f8aed0df6100a4e0c2870b7a51ea431c871025e165c1c982e90ef613044e0874321fe27ac36188630df21f24546486387422b7c281886293831dec1d083ed08921d0c6d889eb1f620d94547479f95da0a1c54c86fb02664602200c56d152504c61ed94e2825f0e4c5558393125a24ac2cb86f908022a7c0648871154204bc54d9185154a0c8ca10412f8a0612dc22f83db0a1e0e2c1b288f910ea21dc41e85c710ae0fe49a8812f026202bc056879e8803165c1c983ed1b922a944388aa10a06100454d84cf088a0e5c3a189c10b5e2dbc36187650c0e545c1918b5f10ce233c33b867d0c8e0a142a090b7202202941fe826b039a02ac1224b6f896e1be486f871093830e5c22284cf12be0f342c395170ec910061c988711542140c2cb8dc9154a1be43a483ed074216f41b280a508060b9420089c10d861b3c820838120fa3e1c0e6935f1e09270625b8b6e88031d0c1b28503096e05e40bd810101564d4444185c710da23bc200925f0e21100e1b28503096e270491b912b02021b0c477817d201220f42014dc987da46143bd844915364adc55083651b623ec25b1c5af0d861c425afc6f92196516c909877090e34ae42cbce310726165c4388aeb050e2bcc572c2e9127924fe26784450a5524f609991ac90e338c41748597072621c45794873839a462a438ce310b2e0e4c190887115ba140c4398ad307b60324a2d883f10ce0cec1428a97039a088c480c247048a181c8d2487395ba12dc19086f907da19944398ab9202202fca2d88ed0e2e16bc54b933d0c5a257a439cadd0642199443986cf089212dc28186f906ca240405f945b107e23b443e83370e2e4d4418b85af02022a5c41a933d039a05f482e8c95038a3c12480c665087213e454b8223051e09f418781d9053e32c2439c503096e1be438a88ed11de516c2e380bf08e240441b28ab890e30e4c2cb8e310642255c4ac83ed098e4de47ba81250d860d8ca8f845106f605f405594031fc62b4c064887109c2137c0c3816d1ff91f7e28c87df0705) (q (ReplayFast.packedGroup 6 0x4cc16e813905ca021aa7bd3d917fd53ce9ec8bd4a4b3012401e83cf07a249cc2d79258a9e34f645e346f3897a1bcca76d3cf0a3a13fc5e946f3899a05f49db8111113a224c38485170f1a44fc36f86c30de635d46a384bd0df61c5438882e50b5e523c32f80a5051e02cc35580251ede04e40b454e18c720932a67c41901762e8aa5fc17d21fe0404361936aa95316f433b548f837e523aa4dc11902f9021ea4d8bc7010e4092a4dcbc713d227b481280810049520e1f08438a8ff103c1e9501186ea12f428b8181202251faa40c2e9097a0c743d582a10a4234ce37d8133113222748279151112606241708717062e016c2ca8d33106951fe1ba947728f70464a0b80a4a8ef0dd428b8181035d343e0958d0ea88f13f4238530187c242dc21e502783ba511a808c2e9063a409c80886c3053e06bc08c86a8a543022c812515d866a03b2742c07302d10dd69ec83749d071df48644e4788860df41af923496c73a1474182671c8d18362ef83cc86eb145c0d3832d03024a84336860d26020dd43be90c915910dd69808517034e0cb40c092a10cda183456493010a2e069c1968181254219b430684bd0a1e25744ad8af3279e226444e904f2312224c37d813322ba51dc1be8ad5019249e446b8abb07121134877837509922d8c1e6437d88c6144c1f084430cc20df28aec4bd279e2274449889b0b8e2264366915ca2d7144c8b5515da2ba1c42803c51307c2110c33090070c561884893547981924722a38c789260d481e03d9206a8d703248f05395a77a43bc0809394a543069c25e87090a2e4c049508749279e1e2444e889328f21b34a3b92e9024a51aca3854798df61c5417294cea8ef4f6456f52a1834e4c04a398325202a4a82a39d3d915e551c638485170e921e24361899120d6116ca33546b8d861204209840f28cf3e3c3a58fc2a88b1d0c378915b092a5112980c4bd0a4222744498ff5097a1484361889d11261bec175930095cf0d8c57348f181a223c2a2ec6470cf144de31c8909a82e04040ba8909226d01c62548070a2bb140425e845f22ba481444480390ad2164c1d185c106de516e42688b4906720cc3fe51b7819246da980d1a905e24c02a24c101282e0b4aa22c46325d204942048480a23b01ec88e5427824a526a9f4c125090110fe1f0843f25e103ae03d80eaa56b1fa4827887911324fa421149318a261984893437d86fa24c21bbc44307c219842898397256a449c3158377200d449e2b083d7224d060e0c183e309c2462444c8fdca7d71fa4827887911324faa891c4a10272448a9eac39d095d4f4e2d78676a58b4b1401253ab85d610cc99453938b0641fa9c3c84b179d4d46016934f8ae23f5299ecec51a07340c75f506991da41a447b5003a006463c2709482a66b229c401531f88fa48e487853198716506497fc8992312480257acaf5108d46be37c91aea5eb18d43b241118222512296cc4bd25b14bbe099831d03114b6641f884720d3432c8749068a5a71fc47ea52a7825e2ab2950d3d915314a46093906aa4ff02fc80c527da59241fa819c3ad206644aa92cc2e50e2d494e1c583aea46f160c2c090eaa44321ec3f68182a427160c31e520b898a0bac37d9386a38b1cd427851bb8232509a8c5d18b11ed46d6925904521cd462e8749162a297018c0124ed3896e4c62754c6cd0805328e114824495cf141c977405da18201722cbc1cd04460834347824680bb017409982e919462b9c196859702f63aa456380bb152d3aa6262946721ed328e5738321065a1c243c68ed319463afc129826104be09647588ef31cb23aa4850c5f101823624358c6b10441328e384832d0f1a328c17b8ec51a070cd47664ca380ba2b9c681832d06421c243c68ed3194607341118ea31d62425410f90a09a074f6468150a19fae42842f88e5904ee3bca85dd4451b1141a69b88ffca0a34a4420b5005881e4a92630c31d0266374a573cae70a2e01740978c5702f602ec5db4ae780ba322402e832d0e121e341748ec515ce3fac4c78c7c95cf227457382f715e52b5e01e93be959b4144075405d98c22b34482891321d2458ca3b90c100b92b368608acc854312f49e7889d112622648a8904f0df60ba418e81332022409c7f882e10e2e0624362816f00b61654150906903b52b36630900500ba0bb40bc898f02022b3202ec05d131e2b5a802d005131e017456f5005897a4f3c44e910905da430c8c74ae782562b9a701c98f15b10ce6424833898c343046304dfb889e14b202ec6cd0a0a12dc22f850f0df60ba418e81332a1245b49a088ed06ae00e4827915111123fc40c493d500b914e615085391fa931866308905121e44246fd82ed0256430c9e64dfb98c20cb43848e031bf642ec0bd80bb151d37ee6308e030a2e263c6fd4e03920a24342e38505218653b26fdc12f157d31866308dfb089e14b424b91c10c8a380c176918b18420c7403d9005017e03246bf8c5c9c0705ec05d8a989bf731848e0832d0e1242ec3c585310882071c6fd82ed1d8a46d48a58e03184146d6a7b8c769bf72aec6fd8ad4a34b4424421919b863a0cea8c0c17902024dfa6e4c6fb05d24592630c32d0e12318456482ed23021e2c6e48c432317430c8a74dc98c8a11242288dc8a3034fcc7628c4322971b348a58ef4a2ff3f641f55171850e0cea8b2c1012681) (ReplayFast.packedGroup 6 0x316425d8b5ea06b046c6ba9417172a26bc1be4a478a0221cc0528a438642188220cc217034e145c3c68419121311fc1bbc37717fe31f427e8feb02660c7444c8621209e31ac942818886ef232c96088991fd6290c5228c5b06ee506460f4489830e062427784889197060496088991fd64d549024661971e0f8433046218a3e279c44c4419842e069c28b878d0c4213e43a3847f206a106489a8133063a291c7f58899209e062446586331211232e05f81810222046417d948f02fa02d405c9311298a0d7c4654a47948e292462e8443126218aca6751358a02361e96091f68cc32e3c89a8b7488330c545f089ed17d627a42218feb126222943158418862b14046c390cf13a2274c1bb8314883310643e380ab0cc2498c1429100a06b085c0d385170f1a11fc81a8cd3023249bea0b831d0266107c0c08ba31fd622648279311031140d643980a48c43085c0d385170f1a11fc3104d87a19e2f5a38dd2c117d51886439926f0c421364088800502320beca4782c51a8605f405a80b9224600940b480730102080439686f70e3640d492c8d871731496625d84b3181940d62808cd3206a3fac45287c728f140d692c8c208e371c6c5eb90cf17c11c6e280871b24b22f1a38dc501219e0c5618a8bbc8c431c6c38f87230c4121ce05d863310e5188626c8111000a046437486db291e05f46a1865f016a02e4891802502d201a403384af0b5a13d486e8621206949be3328b62a4cb19a421e525f82fa103c23e50978bc2425a92cc13311af032425d851b0716226495a918911ad48ee190883f108e231c86590e926e21222916c7050e5d482619192058192162c4f384df23ef226428f510da21a3f828f5c77919d946c6885814aa3370d841ae841a8ea71cd43a94e1d9c3a038c72e5167a0023242845c7710916422a10bc2170302145c19681aea16f1cd43b74dfd8faa4424827889d1bf941a618684fb04aa095c24e843ca047140427e8c78a02343a43f58dfd9fba13848d8422f9fd6408ca5f4217842e51140c08517035e222c19e87431a3e021c192830b061a0a8c152822f045a40445788a6b026612fc7f0889d221237f4148807300f630cc98a8215042607449e850118302145c0d7888b288a021c800924115b5400625f812b27ae138426f83231c8f1bfc8004d33899643c210bc1810a2e06bc10b8d3308fe0a4472382d29edb144c3348667224e4374a434e478176088c64b4dfda892052a6dbc2a50ea934ce192851728e1334e39a9020842f060428b81af010e085a5afc37706fa3072573c7470cba2d8a4f3d189209e0324475c189030e123491642df8256062210bc295064a327c10b82de8cc319943308b6287c712fc9e742df8a42147c25f850115dd085e14a8325193e226482791892196085c323866502664af41f18c68842f0a541929407042e0b7c330c4f9088648d4330835f07ae18ac20a857d0d4d0b7e19294071132279c10b8745219646248278295193e0b7c09992bd18d23244578927925c6140425f91771866122c03982f10bbe4c24475821485bf22943e3889d2212226c2e38899219646248278133257a31a46488af118f649e40648501097e30cca45844d029611cc2ef807316bd085e192830b053e0c3410b8b6311320a5464f940715ce0b7a64fc78323d50b7e865918922a2413c09992bd18d23244578927925c614048bb8c33091601cc16f82f10bbe48ea4f3c47f13cd2b9e44c851713ce2b9c2598c6e95cf2264865904f02664af463480c915ce06225b1c51307c2110c85b923495cf0b9445287c7113a442444c90cb2312413c09992bd059a31a45789279019230cca45844d0bbe052c5b18073055e08524f3d0cb2312413c09293bd1c8e04cc95e8c6924f230ca4e2c4bd20d120e605589c48f570bdc950433f867e497c1fb4087a902021a39bc2f70116177c39b474f88de3d32388c1250de22644804436d86ca4822043c375010e51dc8c8926f1fd6226c41e8899209e4044a7984ff023205f405587430e12145c1b6879121fe1d8c37786070a820ff418d84ed23ed0db61ba808728ee46449378feb113a224c44d85c7202253cc27f86fb023205f425e836d0de61b0ca6a87cd1bd21c44a7882e50b5e1ce6045873789ae4ec40b446f38e86402434a876086db0dd40439477232249bc7f5889d10be226c41e901129e613fc08c817d02221d0c68f80051a9612f4379926506da01cc0af873729e2496c1b283b50e1e3db239bd4f324de1bcc68f808119a51bce7f5889d1126226c41e84ff0df602ac25e80490de6135c92c436da9e613fc8c8926f01560014932836d0de753c41b283f91b6e459a1b6c4d7287612747ec898c810f021c1ba85170302327a043c1810a2e0dd40d79011010e520428b9387097a53b444e88931136421c41e889921961beca7994f706da49bc89f8d470d862b9a1b6c61309fe12f490286cd06ae0dac3a6871117221d3c39c87370b62279c41c4087a022021c25e82a106da13fc28e84bd05d20c7469987aa8c370ba48cd436da7b2315a043c3752022060428b81af0de604440be81810a2e0dd40d79011097a53b444d85c7113245440a0850f29e653dc043873324de481487386cd06da186ca518dfca4df4f645f54087a9e61bec25e8d1f014a404c11180b701660c6c1879133053e27b45f5802524de)))) (q (q (ReplayFast.packedGroup 6 0x1beca83861aa7a304cc9a2829f21454e1e3bb9186a7070cac80a536b8882520a9aac12102f60cac88b534989a21ddc86d53098f02436a8ddc4d121b7067c84e50d3834e46ec86d94570166434a963c217218148ee09b90db82320bec86d47e3907e48ec3f190cb090a4b1a980c775230d4bd63a192f502f516863b087290e56168439f52f588163832971c12d05d6053296fc2e721713f4626891dc9217242c7e850998dd215e43944cfda132087229fc5370a7e33f2473d4c7090243c420984c923e521462b98850804f17b4013485188de42cc42886d690431acc07a88e68a73202482e88210a714ad62be94d0999333247ea4e239d7e396406f8e22a55b15c47ea87ef20e617b410e46bd8ce2326235bc6b70d7a0b0a950c575006e3f52407c803101e4a5e0ed8007044147b617391eca50b133c2955139898644e293fc329270545ee191917aa4f30fb4235836528aa3772937c77b269548fe09080b702f9058e89f8d470b0e046c26681a902c63dbc32250a38dfe428a918c0f5020d488670083ab1f15484e1cc83d2a41f008400a80bca4131fc40d8520587ce10f2901c6730cea3f3a8fbc3f5285d47561929498a33323348b9d3f901d144de7ac86731f7d44d689d84269df70f842218efaa22f05d407c484d8ad234641b7884d0ff9121e243848d076543be0ce898e828b130c2468145076541b628a8d42a06b46248658424a0471b344b15007898a0bb438a4f6d89a214aa742c5fb0bee0c3272ac4d90e55391e37f82e09c1b1d0c3b14df1851e197c3524c5da41e04225afc8cf11b24624874851f0a4213742418420884b109c212848b23b110a60cf91bc8833227437c812d063e54021bbcb5f113210641bb41878312061c246848f09da13bc214913b0ee5316e0d5909c96d7067c0c94029805215941fa8b6387560dba244d149238d11ee3288e5482b30c84244415582b2055c0aa847a8913432c827848896bf462482791b695cf1fa49f588790906109a1bbc51f0a4213741bb48fd8a02147a1e4c9e711320f22265c6e7099623f2388d4450e2129b6259936a94d312cca234407880e53a2271c4b5252d0166271805888670bac2194a478986445a521c4c1240524c625a923e91af0e8496f48cb825a48c2371c5011c1916ae17585aa8d4712dc95646358a1a2daa310c4b520d90eee25c83ba876f484c20b43678d56103435243158dc643ba117c49723a9085e1b3822f062a1d0c68f8217034e021c1db84d922e6231c534851322d6352c23386690cce37c497a43b78e86347c28b831d0c42144c8b58d4b08ce0edc3c887630cd218d21dbc3e10e86347c317844315ce401c3b2858712610d9e1178647062a085c0d38087076e231c46b83e10d460d9c5f5913701490d9e1b388991fd6232c27084df0e3704cc7234367a1961c6c3b7877109de123c1b346a38e8645ac24e83e106360c341378a43086d0ede3a18bfd0d464b048b5889908c63fac5f3422f862a085c0d3822f076e231c3a1917309b2291c534ca691fd60c741e48c5d0dfe04cc9a4851e94d31d0c44c88a510921f1c534831d2582319451b828706760b9468f8111000a04640be80ab017203b48918e8494d3226418e89e6876f08bc18a8217034e021c3a18517063a18848b58b63093a1e4491a876302320eda310ca6911323faca0c83c91826437c62c43c98192188429084e109ba120c0c383c929c529a64f392c118d108be18a8743042e069c043822f11ae291e8b5849d246a290e3a1811902fa1b9420887649213341418548d7918e235a1bbc48706ed235e46b8feb17d648245eb48d79132235c9608be091af279c18d90150149231e08d9198845f1d0c28b8bfd0d4645ac5b1843f093a118c3c88bc3246a2f9c3b184bb082208ba351d20917b91066270851e86ef03249108424862b085c0d380870a2e0c543c7837708321a8c5ff8c8f050e29bc5368133063a11fc63e84b309fa3fac463862111320cec635904f05ca144c1f08189017e04647b6843d260212a41ce874711ad1a8e10b8087034e0c5420c8377042e069ca3d85010a3e229426c811102320beca47817d282e02ac05a80b90f8e2ec44df8287004a03b409c8e8488330ddc9318bb486ef0ddc3519135083211fc484811902fa02ac96087bd11323fac2908c7509760a1c60f927f01d124269208c5a88334c9c7f5841921be2fa246bc4d902320beca4790dd0e55232e38d91f68d4744d49938feb283231e486f8c3086730ce4452437786ee4b04465889921be1064330c32124091066a0c8bc486ef1404521947a862b085c0d38087062a0ddc4848c9086ef10643308315042e069c0438a6714ca319c1be837688330c5410b81a7010e1064330c217062a069c484462b8c66106a20ccbfb064218844f390231132437ca0c8c30862b106410b81a7010e0c5433088d710e62e64573844307c226ec4df89310ba218ac35148d794d629a4634900707c2110c57389310c5615f4351c6650d451986280866111ae046423f926e91af136428081330192235c28f8bc71132229422685db209e46243e392e3071204641ea8073239119865fe831d0c410c5610b81a7010e291c5af847f062a21cc1908735264e3fac9e78487090a12ec3b689130fd6062405f866096bf291c81a932716bd498e08c941696bf3fac9e78a41147e) (q (ReplayFast.packedGroup 6 0x2be24dac31f22b21dba4d7c7af1a3126ae3d794329353192c8de91c1170e4ffc5c989ab13522c024d5c0a5152604ac1c980c9175a429c5d78bb10e6a0c84a7b818909164aaa4d4c9ab13525452446c6cf0d8e2232325d30d135e133c89691c120f6192c9ff8b8915162e2c5c68b871702131417587350ca24f0436186cd26f22e0a4d7c78722791c2e97383db0ca24f24a40891101be4aa2325c70b099e44b421493ff0c9626664da89b72891192e32589a913565122325d07b0c9626bc4d994488c97266454c86fb05d643bc5d1864b27dd26666c28999133651226c2c6f90e6a184c28393c901564fba385c4cf225a47048f08b0515f241ec8de850727fe2c0c58093f515f62c1c38592e70e6a2bf448686cd1b094786267912d238255cc5c5907b237a4ffc5c48b8717022e3406492e7084a244443c91e0aae7133c896851720f604bc9ff8bb51766334c5ca530d93262654986944915ed4c3683d8b7b0a2e04bc5b8945516f24c345be8b7f02f204048ab898f16e94c3628b907b16f604bc5b88511225a1dfc24992f489cb139442b84e9261944562619114aae3130c40c556f871653da314c0c9071604ac31491389a3b130c03d8d1caadb2c0458185bd15ed55ae580918515ed55a60dd81b90419559e1b28b8caacb0f2c22d47378e6e2ddaab1c5052ac5409638285c90e5d3fe62568ff901161e5c8124b63805e2d8a9c0c01d004604fc9c05563896a11d2ab0c119291d41661b29058824706741948122aabf111c978555d826629c2310c5030c41053e709814eaab7442c8f65559970e11245c0555787162162342c5f50d0a18fa67fc40f19fd55562be91f2a87b051c015807ca57716542e0943d20a51026024840925751e560da809900aa1e52aa9c8950ca942ce01c90b291c341bc47054cf878223ac04646d38a221e4229ec5750756533c3fa87f911ca225c369853d0b8555462be906b80920e0c835907e870f1a4c1c354f98b2a53e297bc04325ed1c9e2548726a737170c9cd807ca9230494a484ef59dea553e775870f1d8955361d0808c8e83190431f87411fb14fae237803910413d260be8e8b200e16bc36190ff201241ac2948f4890c304ac26282ed0b7a01ec4305067971a419c9f5925d166a05e408090c11592343c88488430c35419e8338c57050a0a1c628863122c14fae8338c5724ba2cd40438c4b27d60a1c62895498e8627aa9f5d25d166a5524564812b20ce315c3a1901306364faaaa5c6fb2a01552604381a91895550e3188e0c890f121c89c525d9fe62b24262832d2a86067c625925d0a41551e19593c2aa8728a4513817902f601140899289032249340598b8ca0cf419caa18c42a0cf551c83387c91895419e1508b352a92419c85f8ac8aa93066caa3d0671591550e25b86cd2a86312c7f59545913a224ca845543a0ce1f2456450678e920cb48338b3517aa550c5649545033e312c92e9162aa8b550c56484c505da263c62186fb21864cfaaa1c19b0f9242fc6258c4323171bec174918b1da5497644e910911262f5428b84c50e1254248d486b523da4b7436185af00e60404605906b18864b2c62b817d21fe40243c886f324b9419e62b82a11896419c605951f00f61a8c621506780ba06a4564812b0df60c74a8087e710864bbc30d80bf01920a1c61c906718a155063c590daaa7f04b4219504185160912475d44d070121d60d49040884b1fb448a87e910f2032432884248fcb21d43f288eaa5a31354968553da5fa06c2a9dc48502a122c603c88b0aa734a3c0468177807a05daa9bc07b01c954d608d84cd02d1109e1c58426aa6712f437c84eb09ba4c82a98c11b20a954be25b91db8d9a1be48ed51d9833604dc06c81909f7747647dd552d8c7238328bed17d0291105e2208416aa0b1784a8251f9834a44b20a2d1f9020205240a5870f02894a961d083651c424a9476a515589821b348aa50d18ef24342a95c08502d154a603d80ecaa4f0d947a65523833648eaa90c117021e4a22390c6e50ece1d8484c87210e51546e043898eaa33011419580f8aa2f04ac17691acaa2b067c9aa5511824a497a9aad35502f117fe2ff83eaaa1b4424a86550b8f8a211a21fc43f04ee40628e5c4d523955126193944882cb05940b555078176105aa82c4d507a92d8e2b48b62a52f16642f89296843b41bc83990530a760872a81c19b032153e60ed943d0b7d53de190812b10dd53ce043812ea9e315e431d539da51209ac9ce52c58272187a0e8c215042607440ee92c4a9db0be497c50b985d242e2a74c5ed29060254a1c4311837e06f4188464b8156140c3098ed30d9a192c47743ad87ee19bc1d654e3979e2c4c0978bf4a0cb4194058517fa2fe13eaa68d4391145533e2ba9432a98f06ec0de827ca24704d489154bf898647b28b4d16902f1528e7ce870f1f2518861b28620a91718e480449ad89b20bfc4d654878056159c1d5846f06e2516c2e154838ae250aa9cfc1a5273d44d6328913525cd52063288735248e233ca3dd18921964804245876aa8930694a245479897e44caa3bc10122f14c1e1929306a22f048488b817aa8e30c9c0ce834ea2d31de43a190ff056645a21a8c32906a151563c3933aa89305e49f794478242445aa22c329033a0d2a93dc4bd24f550ee0d4805ca85f112493553f985f207343aa820ca7d7) (ReplayFast.packedGroup 6 0x49a45bf844526211c864948925152a1ddc5d982e50e412ece18e833b259e20fa5d7c07b09860b9c5d4d50d02a12c161a38163160a06ac05281a914e201ec09684c305ce0544884884317522c04143833b063e2c1a5d4c1a914e201ec4b289610ef62e847e88b029743473471d4b05868e058cab58af7160a2c0c9348445035206ac5388afb014a0b9c5838b97850e0c7c3c29174960b0d1c5828b7d835229c2582c34702c606acab580a5050e2c1c246c2eb025a1bec18f950e868f43040b190a7068e2a54538955d160a1dfc3bd80a51526123454c4b058a2e429c54a812f1516144469292f4868f031c1d090a7098601ec1a38b03025a1ad43ee86fb0f5a55b43bd926f1a4e348caab8afa868f2c1406390a716fa031c5c5834701492e2e09592c105ce2dca5becbb5153249845d848618a2e04bc5c680a52126402c54c8b7f10c243245d848f5871619449e592b0890f01ec2de912b11ea23dc818857f090d2c1606383a10ef64cec03d8de705263fa47118a9780c654e24d4c77b175910ce0808d0e82c710cc5828ee9152e058c5d49001176d058e2198ee902c626a45d949ab86563daa42cc12d0df646a490c86b488673ba454b812d10b22ea425f8433176611fc5d08feb113622742e3910905f22df42f08b8b0d8648a4534810106c64e8c05282e713560544039878f25a12df642c8ba908662ecc23f8ba11fd6227488484fd1dd22a5c0968b7d26e64454173810113312e2e7748a970bc2214c3948b8b065a26ac3c74b8b814a0b4c87044339dd22a5c42c8ba9025a4b745be8b97174216ac2648b8b1fbe10cc44e4b9790b22ea42358feb1dd22a5c175812d113a44249e68101176e10644ccc2d302f121664cc80a5033e3ba454b816317660bac26286fb025a031c89c926100f61f543d68baf0fba432c83b908b10b20e2c5cb84491ee5422e27390c5176d41de2868bb69ee719141d083890746377c76a91fd00864bb46bf4ee99dd23fcc5824ee99dd21f245d491931fd53ba63e48ba91ee62c147748b8b23262332774cba11dd2437c5be4f73aa622e82774c7c91752506490d889d11261f245d484bb014a3ba423f8bb29dd344fc5c0c6c32a112db609b940093532edc54b8b05135240045d449a9976e2a5c58289a9098e04ac9d549a9952e2c144d4888f014a0b4c0638b6d24c22eba5b6c7871dcd223e37c812b111d26a654b8b05176e2db429482d30a4a545ca79828713512dce3ea913896db2e8454b84b906460baca3b8178936b04cc9958e4693570b9c0b18ba9097e2edc09686ff063e148444c889d114a4544884884905c2054419d81d900e60a14325c5dd05f2084a0b1c4d102c641ec0cf81a9014a2c1454b864b175e1e0488c913d24d62e2c5be8449172e55bc5db4995863e2652325c16320f60294143819f160a06a454b8bb70c962656960883f22b123764d582d482c741ec0528163201e2eba0b1c0c709a20a1c2968995160a2edc3258391172e4b04220883f10b61ef43ea887d06760b940b18a9700f604ac07691c32229058e5c580c702c62e8428184b506ca138c23881010d8623724cad00f175e192c4ca49a9975e44645c54995850e19b40cf8bb7132a20fc19d82e724762a5a4cacbaf0f0a2e5c9608b05033e03e23c2d0cb23121944845464b976e192c3c2831f0149192e5db899523762c14190864a932b134484e464b83560292246c28705d246b21c8c321030d065609b9502818f1f2406341878ca210940648186818f031c5bf819516f22a2432580a507222dec17684c5091a113c99d8dfb0c8a1dec24d8b7516fa476c02e831b16d62bda246c64b014a031c544839116f613141768b71091a2df44c9c12d21f11236063851707222dec0978af7032a2de44c989950a5e126c0c880d3019a08621c8c0c7032a403c5bc4195818e2a2432580a5032a2dc4143839115ee2dfca8b8b7b09a214b4220912d16e50e4632580a5018e0a1c544819516e22dfc1c88b7b09a214b42208b730ca20b9c9bd80bf063e40d48ba4391850e0bb49bd80bf01b20c7c5b9833b0ca240d441f4195818e06545be86130cda0fb4320864b014a0a1ca3780c71512192c5c0419587da031c544864b014a145c8538b7b025e2bdc5bf8ee916e603e606c937a818f192c4d480f923822a2c05293ff151a0a1c0638a9729022a62063c2871246249c5458517214e2a5454c812f0df219445388f73121e2444449882910f223549cb92010cf64c6c05f80c7091a120c1c885b70c16065418d82e92a12391c83b82dc81f326a48e0864b014a145c9ff89b5214e0a1c07c8b89171a545caa38af881f303e45ca812f2a8e2bea07cc0a5050e3ba44df89bb176a04bc17684c5160e05e4090817b020203e45b691eca25b04ac0648321084a0622774d12d107e0a1c774915985ce0cea896c6512312432c900848b1ee71dc4774c31b278526d633691c10c824ffc99c80a5050e26d47b98ee9014a2e5c14382e7067620fc8658bb70ca21bfc3b84f73814a3dcc18f8bb69ee7470499c93ff136a0294143866d0c823ba6309946f170302945c082e71ee52e0610281f703d6080c7748ea11d4e342c6f049b597022e2c05282870cda1e2c5c687350ca226d40bd817908fe01140808b83017a12e4282809d225a1dbc48689110b8e235423a874b0cf144b618d8321032a))) (q (q (ReplayFast.packedGroup 6 0x51ac72c8159063625448c98c9f125d35e66e8894509fa38446bc8e4f259e24ba708c21712420674727892e9ba30d74708418393660d746e881831c2304946984183830641b4399836108ca370c0068ecb001a0e2c0c1850b1c224b44a0c4e11830638446bc52d1897e4b3c44e9109113204b489c92d105ce117c4e952d1825a0b9c44486ff13d94b3e3c182f528e13b2e25f89f7141228447f5889921964e9c86288fb0636271c4fe829d193d37464d981831a6e3744708c4bf001a41b40ce87330a42226444e90cb22123844a0b8ecb2283298c86289dc9d9723ec4df4e118202384447d91ed13b938468f689ec9ba3060c69b898f1af30d842328dc30a92155c7f1863d0aa219ac0bc81011af2058c4cf8ecb1dda1d2c45f4183803a008406d800d002a060c0468e111fc612fc4b280c9199e37446a5807b141245045084e11802a00740468517042e06bc4b7807b1e7e262400685570aa219ac22c897d0ca238420c1c4bf001a34dc0c18217131225f4290889921961e1418d92cf19de2592967c21713120d8423284fb0e6623ea0c1cd37001a3f8c4b28d7903054afe6a5898491f7194447d4d37889a34da847c2e50e513eee3288fba9c9f256428f90e112b92b9e0028d4a936726cc0068ae71c9e02fc064939f1301393e57383251366245c53581ab0a22352c88c92cf0dfe255452084b908be299c399800d0042007472780db0326126c86d878714be194496b91bf12220e2c43c8a05272e47045114e4fa73e26041918e4e95cf26cc9678955001a278448b873314d614446a58a672232290425c90211302067c173899293674b3c4aa8a551366260457380bf26f6423c53385011fba2264865819d13c2471c535508f93661e9c4c04ae79366260428a92cf001a4afc4aa8a550a023f7444c90cb14d6423c52f91c713c20a54178944493674b3c0068021003a060406d895514aa060c32389b313c20c741e4418382560324573818293670ddc535865114be0c9414a827f044626ca967c00d06ba4b3c4c087c914aa351c5208feb1132279c1918a6aa59f4b3c3f98a54a59f29ac0d089e1026e1454a75831f09624e9c95fcd4b14cd4ac63668a3aa557116477352a9928a1b344ac525b94921b34537523b947a1b345305229a232156c2a486f503564ce4a6d82f11de948663668a089caf032472b520b94ba25749658a48a40306741a851e192f2477e0978a18875b3fac44e885f113620f427e84bb07160f6c1b283ad2631476e096920aa34720f480f4e7385ce44e26b1c55b0a921bd4a6d895912aa24844a889450192358c3668e72a33718a44b851938d421a5c4a05179aa160cea8bac4c91b8145ce36689d2a233131c6e0462b86ba0d8405d862a8c1b0d741af84cf08a21832885c4b324b543e60559364a063256403d8a089a8700342ab85510cda194433584571f8928de04585e11aa528d61ae80150046008400e897528465032517c78114c528b605d89a694571e0484949cfa062494a4cdc4511a6d25ce2688781223125061ae8361082900360068a36922f14446a1400d945a00345198a348f4f1d0c836400d9336273c5178941221628ac25c845f21f2245c1aa917312e60c8488189b50c6a45e45c5816f02e2167403087a7020a00328b9d10b1456266c4e78a2f128228b425c90f9033e264a8acc31f23b544b605d919aa2170d747ba8a2ca1f328bc4a0899b05ce273a845c2ed0df23b4a516c99b139e28dc8458a35145e250451684bf1a25438644c90d9a196471a845c99b139e0f161e28d4a945f28bc3e48a2c9a270c7c9d34a2f86ba351c51584fd096628dc517897323ea41b418d873326b128be1ae8d4714563fac44c904f257e28da4cdca2f146a266c5168a338a22352a4cdcd130d8643e451590e11282266c86c8a329a2743844a0899b14660bac5178a3521fe1dfc5168d4b067a422c68950f9945e1c4451a50e1945e28d451b899b146606840d6897327b228b2517ca2f145a266c519908b131e28bc516899b1466422c861899b146628ac5178ce9145928be3a4899b14660d742ad8549035605e451b8101249e1be46bd8a2b268246d48ab82e5063628bc863c787069d266e4cd888b1469266e23f8a2b20f628b451b899b219e25ca4cdc2f5033a47544cd508b86ea06744b950778eba18ea82fc5e70ae2185c82f94328cb345cc28e46578cae14ec32c4d1d825634727e8c62d29693dce2b383ab21653dae06f8e64829f12d40a784e29dd30e2c1b283db24a6468c2114e23825a0bac9e6910b27d9349e9e784852491348e18d93a697671944a3d4baf8b7a46ba1a3c163068e067c28887431a9605ec0bc8d1f2a312c160968bae9353067c8ef909c90c30b9c1748a948e430c7c0969139262e1f52317c6ff0df62ed21a3c34703562c141a38163014a06a4390831d0266145c3178a93230a2a244308a8b025e2a54934844913822a32430c77b230a446422784c7218d18be052862f111e2ec43bd88608c5f18bc3bb89a88c5f18bc8c38bad230a2dea317c13305ce0c745d78b8b0c5244e43ea87d7209e20f49778ff101be13842768e0d0c0e0ff45d9862f17612ece5c4955924d11c860528721176602925dbd54b10852ece17486fb063a04cc143861b235a210ca808a988e430a1c099831d0e420b9c5d7833b107e413c96092ef176a) (ReplayFast.packedGroup 6 0x34165897912fa155c09484bd0aa2262433586511b96352c4c28501219a4b9a167c00d059604a4167897d12f20d746a389751fd6226486591890e1226243c888f5034e51644b742cf801a0b2c4be81290e120b3c4c487910f1219446a5892105d60cf46cb42cf8aae154433542cb8a224afc88c82cb12da04a44ba84b713120ba48ac42cb8a2204a488c81ab1a9625d40bc8985096e04044c491b50df2455c18d933f12fa0b948634129936604a483d82cf059604a400689b3092226244be896d0f920bf44904491933625bc4b989710f020d7400a801d21262484046807b1c160d94a8f8974859f0b3c26d849113d9136e1678129059626cc00685570042154400e849109b61e044ee866b0ca2036c064864e89b71244279800d059e032400e82cb0042036c09489b306ba136c4b9899b138e345c73444f3859e26cc09482cb001a0d74010801d22220404849892f01b6032426d899b2ae2271a26dc00d0aae15444ee866b0ca239da248c9b320f604a2242c0bb0c790b3e09485111366003416783ad090a1f2409444859466256417382fd0c5229844cd8a08875b352c53742cf936604a400682cf0f922574173831d0266032431481891422413c4cd883f22e2298a167d1c712261fac18e813319b60032094c12914ba04a41658979001a155c0108551003a0eb4242866b059e032406d83231ccd0b3e09482cf064a275a242c9b302520b3c79f89d6875b04a416789d7136600343288f3f14a10b3e09482cb001a25e41e28cd314b10b2e09482cf05963fcc4a642cb859604a416785151a96296452e831f0dfe0b9c09691c7121e20a44d3832b05ba0a7c9c842cf833e0b2c4d9800d214e0b3c1d68a6f21e625740bd8179137e02ac080847f1fc62924514850309720f6c30991ed289e0ff21d6c2cf09a228bc86d42cfa14e00342ab855121e60b3c336866b075a0bf44ac43ad850e005400e9481075a47040468651050e0d7476d8de305fa24dc18f83ab0f0a467a1d6c93b05fb0b9c5cb42cfa14e0b3c8078a60859f0cb439a900f12a24504173812d219643dc23f84b914790b2e4d982cb20f60b3c00685570aa215244ee819f214e27944f6866b0ca202947f189cb0c76184c77642cf89a24c22165c12913ae067409489b3134e0bf48ea429589fe121424592ff0a39059e6e58d4a826f13fc6c34129825226cc0068021003a04dc06d82cb059e059c323800d06ee25c44c289890e6a11ea0b3c167130a29bc79f866113c9059e1d6898907920c6c0b3829504fe088c4df43ad89221cd42c583ac892303244b8898513121cd423d8647075b259414783ac88f713fc1ed922528f61dac44c84850a390eb6111827f063649c448990e911f90b3e98082cb801a145c1ae835f08ae11ec1658749059e03244b8897d12da28d414383ad1fd626244b7889f0ca213541e688d509b50b3e165851708ae007401080db19e2352a165c47b0a92155c31d851708ae007401080db001a0b2c167878f23ca39c4064897c88f7145c22b801d0042036c00685570aa211ec3358491019225c44be898903062612248c5490aae18ec7358e6d1b4a12444be8a6314c2137639a858a892319c41468e5c88f71de428b8457003a008406d800d1ce203244be8d43131104de4d98129001a04dc23d92cf09220c9c2a485411b6912465378a2514c20f6c27f94150e664d1c0b1447b936604a409b851508f6352c4f2447b8a2a352c4d98129026e29bc51284ff0a3e226486590c50e660cac8098162859f29bc3c78d4314c104de3a485490aae04dc31d851708ae0b3c7708d9108f61e3c773447b9d8e1d2c8ea8ee70e463b92167c19d059e04dc00689cb13ba060c4f642cf8e9215242ab81370c76145c22b832d11fa226486582cf0f1e4794531873522810b3e3a482cb94361e3c6a18a28826f4b3c006850106ba0d7c28f889911364624865883d026e272c4f6927107b61cd4a3d831b014a191c111828f04fe09ec05f8db90bba271c26a83d303ce240209bc7490a02147c44c9189113a4424865835d06be0b3c09b8e4f097e0b2c09682e72272054450880730bba106e26a83d285971404870851e826f003409b92a31b72471c16542cfa38e28a2165cd4d1421060e27f8ce2825326cc0c18129042e3fcc094800d13120b2c4be8651034e003428b897d16be0d741b0896d050e351c33d867912ea16bc3038feb1282106c452845901561f1c2798d52859734dc4b784bb0dfe069c16741299fe6003409480c9146e25bc23d84bb092225f46a489850a02147444c90cb13120bfc8e382cb12d9124625d85211132462486589890dfe3eea23dc00d025203247f9851712de11644c484bb0dfe0bfc16582cf92da0c7c64f913321922612165c2951b6504a6094801d00423fcc06d800d1ca6145c1658a3708b10b2e72c878307920c8c0b3c31d13d904a600e80211fe6036c26c8129131211ec24885dd05fe059c72682cf0596327c72582b30e5104a67f981290923007401080db19ba003428589890dfe11ec69b896f071612ec248888910f2226494184dd0a3511ee4c4800d0aae15444be866b08f5327e69b877512de261425d93a6830726cc0c1800d06c21194010801d193e370c6a580db1242085c6674c9f801a25746e889451fd622648c4904f09fa008400e8e111af2036c49080c913ce)) (q (ReplayFast.packedGroup 6 0x98466d4ce399b607046718cc51a0233c46b28d5d09ee118c1e08381253e10346b98d6d049a1d943a581629a03336c0218cf1993a03740718ce504be3552671c7f9112e3594024846319fe103c6b494d5070216546b983a10e1e170a464cce308c615dc2b88d611ada32544648cc499c73f5401b803319f6331466ec1751a19336e27b830c999f00f42328469013a452a64fc493299531862cc8d89266a195262dca3b17a9315623184fa96bf12d48a94ae782b22262524c4f5086928ee8338c54946b40dc8334a33805a22dc680807c8d6317c435882d4860b0c1427d4a2f80f6382a3e6c6cd0f99214634693988fc70c843f1484d80722142017c02f109928b626192068f4f14143d3448980761222514c4c525c5286e2b993ea93ef1e0489e49b780fe409a485c4c7121526ce27f910a86e715dc1b9499783364b12301c573216501763a4805c814f029c30149859b06003219fc503067d01661ad8058928b130488e45978526165a48bc12d29790db625b836c91af12fc9ab4819801e3f9a3d3c4b722d91c8e1f688d68e0f12fc80146d38266428a34ec50324ad0dce01d8372884f1dac89d84268c5708340af820e89230a1c630833b09c2211c874851e891315dc9d081b0878b4bec7b043ad96822d3c3668b4c86eb2c5c58786cd16290b2e145916084d34ac452c4167839a40f2094cfbf1f8619bc7e2400d875a059c134818102520034010801d078a523416580db06ea29646698a5c86eb12f41ba8179020212249158491131e2512248d163113a44241ba8179020212f49714489897a1c244ac80c91032394c72c8a09089a1e22165c269025212241ba898f02ce156c09487090a921bd4134848906ea06040068021003a036c72b8269291a00740c0802101b6059c094848906ea12f4006835d05964f9444e9109092229144ac80c9290a11bc7284491825252341e2826909124f649054489878a09a48ef8128878b1f2413481290a2e04bc134818102521c242ad855102ce06ac38385112702133c2588179020200341e2893b103227ba1e2c1810e12156c2a8854903561c1c288938106ba0d842ab94551fc618f420a852324510eb60b38269030204a4384800d0ab600842a4801d075a0f144f289d722321bd44e986cd025e036c4e580c91cf21e2c2278e6e878b0eb40b38269030204a41e2805d025e28640d78a2d29350f161d6816704d204a4097943b003a09a40c0802101b604a4384816722321444006855b0aa20f1438382e92702133c244862b1fc61494248462ba33627ba248c35d06c2541a244c93b0c56358a1e2c16704d204a44db8929137e408c4cf43ad82521c240b3851704d206040068021003a021c06d80c90f1a39620b3c269030204a40068021003a059c1e28a33075a275c6a5808701b6333a1d6c77d1d060cf44cb94f31a52352a19ec743268d059e0b3826903020034010801d01b6333c6a5416789121d0c0b3891714a1059e2ab85510cd6122419e8749025200340b3865114ba14441d6416782ce1c243698d4a891309a40438128867b09a409483750912155c2a8866b09220cf40d58a5c892306ac528433d867a0032244c5570aa219ac134818102520034010801d0efe352c1ba8a5d14a2036c34e4481899e316a134c723092209a428a81290f4e25346a58a5909020674450849b0df60bac6e08a3b22ca09a49d184818f4e124413485151a9629640948723129a13144eb82ed0df626142408a3b09123b4a240c5151a9629641ae84810d865424244c48914b926164a686fb13ae0bb452c81012682049451d47a784d228cc39181290e1200343d3849b033e261486d89171b821ccc3c5939f02f202fc08089b312b229bc5308a45098a194447d845f122246fc43c838b272e28248e08a24936726cc4fb895d22ae25124fbc4c50df60bac9a08a490ca244d46c293c1071628548e082ce93671bec91d8a3d12a20bac28294a693371b349454985930a003409482690e461e9c0cf849b1466142c6fd870906ba156c2a4801d21b618346e08787138e1bd44e9892f13ca345ca9c86cd119638224c2c2690f4e067c24d89851bf6436c29686a10d2a05ec8b0920e930b04a41348a33065a1e9c24d87092a810bce7e982f31f6d24de88882b91af51e9e134819f21ea09a2391c26921e6066c13444db90ee243c47a449184d2136c248464f8df604b444444db833a136a28dd0eb057611f226dc32727111246134812906ba124426d89ed1a8e1be43d389e50e6a140425e892f1b82126c26489c70a364c84452831b0f8e066405f92eb2a6d136e248851502520d746a38d4b1b8241b4264873309b612f4279c5211132432c86244db897a29bc4ae8a11279e0bb4903807b113a123c42f9109028a38c2248c1290f4e136c279864f148a13f419591f50921193e0948541863e49ea279c1290f4e274c4f2832b23ea4b2c49744db82521e9c4f68a4924b61e9c537812909b649746748101282e26fa26dc129097a55149f24491897a147444c90cb238e10644ac42f388de3a6a167d21913ed0b2e512893b25962852134c98902520b2c167826905e625b42488ae71309124618f927b12f109a61678129059625e44908269130a140425e851d113a224c1ae920d1fea25d436193e884d309a43be8ae684d3352c1348964867b19440b342cf859e) (ReplayFast.packedGroup 6 0x18621a0c6832849070604a81c085df15d47ea42c78a521e32154c53f0a7208820e0d073213d042e85688c3117214d42e040f5a8b61702018c03119ba0702018cd5d0216355407a8d2d09ee00c419a8d5b05520c3a018c03101ea1f6c69642498cda537a018ccfb01ea34b40e084630942124c1788d5b04920ac46b982c700620bbc6b0846f0ae60d04121834502d22a3a1a2c1c101ea34b40dc8ccf0402079c6728d691a8a1c3ca2088e10dad0d0667d80f51a5a092415882c709ee0d02177c0f51a5a07042319085081e3592018cd5b01ea34b42318147193a0bbc6b085a700610bbe6b980f51a5a13dc17783418eca07340b142ef81ea34b40e08147193a35940a08243082208047f48d6907421c3c42642c79ae60bc46ad832d0382357407a8d2d08c61d2c6b68243058e05041698d0c858f070407a8d2d1aba1d2c6b68463192a358423780391aee1d2408687d30f4a2154417909105de0fb438794df0d1e35a2124c2f11ab63564163834083830d1412480f51a5a0bc40f381c102f90d160858d00868334341a08d5e8493042c6aa8d5d01ea34b40be82b51ab60cd43ed410b81ea34b408581e303ee35146ad82b105923562085c0f51a5a35cc08581e303ee07066a28d5b01ea34b416482af1ab1042e07a8d2d021607dc6ad410b8216327467d802b01ea34b4231814703c607ec6a28d6900ae16542b3870f290e358401883a12735042e07a81f91a5903d62328d5b0216080c1248cfb01ea070466e824486871a5431d424988ca356c085824919ca00dc1a18d69116e1fbc837944103e23512124c037068635a42b5810b01ea11946ad81c1093a124c1248d0d02be0d146aa88b70ff2225c122803d199e4bb40dd83a127e2351465e873908b235bc336873127310d162328d5b0406042a124c4651ab6042c1a28d73006e118c021929f0742080c1a18d690ad6355445b87f90492225c6a28cbd19e111760219392868b00dc1a18d690ad63f5408584651ab60d146b0845d1a8a080c124c3431ad2165408580430fde41bc07a81c108c6330467282490b4e0e12124c54b0b06333c124445d821611940f88d5a88b315ac2ca85c0868b03d401b83431ad215ac7ea87f7215a1fbc837810b08ca356c0e086030742080c0f88d450b2a3304672834525da00f4122434588ca356c08581f104060d0c0e0862b1a190d0e08584650412356a085c10b08b2355423282051ab5042e64e80f5038235a41a1810b1aca1c9412643439ad2327401688b70ff2225c2b584591aaa11742328d5b068635bc2c785c10b8619b43848d77068a1e421a1cc9d005a22dc3fb87b108b2355422e84651ab612843438ce500aa01f46868141068606bc13081988d0f11646aa8c9d005a22dc3f7906f0d0d11666b28c9d08b203846724459993a0a1445688131ad2232434483a108ba10bc22c48c9993a0a144568813119235a2456cc9d115a038c66248ad993a0384672845d115a35a439c89af19271a249cc49af9ad23274464c02d116e1fbc83784651ab635bc16a81f31a8922b601688b701c233943fc88970fde41bc2b58cbd1ade09d468c8d44902703d40e0810b0e4a092239cc3ed081e12246b047318a5235da22ecd6508ba35da392c46307420eac6b0840d0ad91a1e131825b1ade0b546a2445d8a5234321d3c7fd0fe2207a085c4631a9103d62328d5b01ea07ac6a282051ad20e9c64e810b0aea00b44d78fd4874f03d423282031ab500be1d5802e8217042c6b940f59aaa11946ad82f91aba11946ad82f11aee13dc07a8d6f021635cc1d387490eca0d1c3408790874f35dc0b1878b0e961a046b6410b88ca356c27b82ad061d03d63438d690ad611946ad81c50ff2225c46287f50f9e35dc64986730b1e32fc2df82f7074e1b0c15c82ad19f6356401b872501ea058c918810b119638ea1d3cd771aba118c6b983a702c61d2c3668d6d0e622e721d3c4c11aee324c27b845d08c61d243b283470e622a4c5ce8ba5025a3fac3af8899074e193a398c6951ac91c963a4875d115a35b2343cd7708ca356c39287311a8a08241788c9d005a1a1c6b782d50ffa1fc445b46878d0e1e2c3c88749068d1cc623281f31ab511964648d451a961cc42324341868235da398cd550e721cc4672473981c207d464e473184e2336a232cd4b1aaa357419a8d690ad607143f8881308ca1cc46b644658e721194686473988c600ec0198d61192a3312232cd4d193a352c6aa8d690ad607143fc8897118a119469b85a787823592232c8c91a8a353464e80671a9635546ae8d690ad607143fb87b7066a06ec17281c108ca118c2348d610b4e331412282d31aee02140ad8739004a350c04780b08b4f23246a281bb199e05d467d85a7074235942088ce31aed169e6a58d550ad607143fb90ad119235140dd846708ca32fc3018d6f1ae6169c8ca4d4d9a960b940e080730429352e4648d4504b2336a6a4c3a1075635848028d649a870fb41fa8d651ada14a434a845a9a6f010c231929f23fa0e146b983ed0b061c3c6b686750a6a16fa680cd55198a038c64e4cf184ea35ba671c4f5093a14a422994c508b5232666d8463119215dc2b8856b1ac235b46b48c95283e33c466248c999b6338c12f88c91aba1fd441b8d0099c723246ae87f5106e338c680d0791aa9338e4648ce31ac200ec6728cc91ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11962c0846499ff012467f420b9e9205e20e8c20b03a1370e096950090b3131442c4145898205126dac51320d11d0605987409b2f11ac9524d91a80e445a6c2c3a124f1129e25391228c9f13143274d83837a4e72417c58f105d35e64c683d48397072c6934721898a1c826bbc28f291135ce43c8db89ae3037c6ea4d6fa8c6518433a8f9286234934188465d8546489a302cdb9233a54da115c65d0456181264bc5490ab6325a6b6c2e715dd35a659d838b1649134e1af836109a5124618e84909acb55a432f82732639358e86e94ec9ac30a1c40e431186560c449464d559aaa4e5a6afd16b0e8e0f5c88293d49abb454487e4d5b88c648dc3e84d55a3f6147a6a9c437001935360dd81bd04f135263e5863c99eb12d47744c0398060afa652c2cb0e0a1c0c7e844f3895217742798ff8992f197c1b093030019310e142932c9883176c26a8cf6987f1b0c8e94c3d88de3d5a409c7430e060a9440942f585ce0bd261dcf230a523c8261bcf4d0a523d3a601d18d05792f2e2209234975f0a2c64b4ba1839a088c8204b838656404a5b6c2551e4d082e0dd81b904152cae8dc847495eb0e2c8c4922e957f0d9459248c99f0a0ccc7b4411d823a232254bc44123c5285614c8a14946b37e49e742118036004c04682109317262c06a8024942b18b42e986ac94271d246aa49ad892645aa4c9c31f16091f063e080e4914339ec74485291d0d222e84488648c0b0f9c302477f8a7e091a240c481201105ae09c816a8e1743a446646638df2184c39a85070e1516a6111827f0cc616a23bcc4f9268d109e3288426834712f40d143398672147a299c085041513ce226808b2a09134e21e800c89030ac412343c9895a126c17c8cf486a3084c652820e869f103c127432981b209fa17ac31f097e0cdc24092de834312fc279419785ea0ca450a8a13032e52945954197834230fc621819727b230ea0d0c1a105eb2f2c19483c916562854509935483430bd419481a121a231020d0c1971876068444c88fc83430d3c55f81a116564b04621434f85ea0ca46218197187612fc1a888992196134c595834f0ef21e0c6208c3d0e6a23ec93f8c3686a3065c61d93cf06a1134e6218197200230ea240c4df15e90d464458c4086532e0c621819718760d445e5819d06522caa1a8cc430dfe065c61d83c9063e2cac195938323ea3104a3c8abe865340040d38abe834b162c65880bf03b209e20d1c52121aa45c20cbc3511656067c1a88b2b142a284c0cb94491795065e0d18c411886065c61f87c9157e35246a541978346310c1a88b2b065a065c38482e90f1610a460184c1034a2afc2698b6c834b068c4c98c40832f068c6208481187a1dfc55f8197179606941948c3f098a0bb4621873526720c7c5d78c0286530d448dd8b2a834b0d440cf8b2a832f0d4459581a5032e14cc24d88a0832f12041a88b2b034a0ca40cb80d9267211523bfc35123422caa240c3511656067c1a88b2b270a300c84990db157e126c03d8191152e379a1a8cb831a9a2f2c0d58d4d179606b617891d4834706b45958d4d179612040d68b2b1a9a2f2c1a88c3d230a300c3bf81a3157e01ec5d04351835a2cac6a68bcb03462afc1a88c0324c2120683d8c3e86a306b45958d4d17961dfc24041ad9aa6068c55f8c43098a1be44d681ad187a1dec8c28c0300f60d445e587dd063e1c842d78b0507160a143048c3686a326b40d68c3d0ef606941a849ad83460bac55f41ad98861be40d18abf090e300c26791f917960a1c24641a3988606b45e583c9165646840d1831f0eee1dec61f8c3d05d20a1c4d693ff180613042de8a34935b30f41748b97186d16a67e882ca86730a1c19c43c99a9a30ec6218321142a284c80093d90dfe2afc61f84d9135a477462091330976300c1e485a9186d26b66a68c3b18864b0444c93d9187e400455f832d2832300c17f8fef10a626b4372878e9a9b310c6ae8abf1ab630f46a68c3f0f0244f45c58c029abb356c61e8d4d145630fa6adcd5b187e35366a68c429ab7310c19092c1107e356c6208def157e0b9c8b84d5b8f922afc6acc2871a9535364478abf15ca0a1c61e8b832a9235346204d55aa920d1a6a9d349187d35360d4805c9a971cd440ec31f1039352680782871879207686282e7103935161278245246e3b0a182c0a70609146e28c851a9a8754f41b94799837a06fc3cc4d37a222103c95b4499892e12642d64d2d8e860c3a693c65f04f534361af8361086a0032680c2a3061533ee10486a48e4f125c3934b5f8a062d7a678c9c52649197e332800d0cbd339631893c48f530d941fd46d78f521b5a671c28501c2387266ec54324d9333e78c8fe0998b1a5483b46c1854a1b0264ec52d0a6213443c54c99863e4d62637d1830ced26be86590e91a4d23862de867a91930bdca95461fa49a187c10c48b988021cfc3b048ad893e17f4882434f864e0d3a1d7c4c310be44248f783ae915319bc64c484d8ade00d41b7482f8cde22a2358c0950d61204e36c86c08fb70a9c36047d398de4dbc25984b915c51e962ca8cfc8e7306ec0de827a8e6348dc31d43698aca179c1b485be8e4b09d478b43b7876e1902343cd710019169e18f881d24e115ce195928c8acf0be4a09446588ce118c232453f858a1d7494c4539878247f2232c75d0de90d1633885e707ea) (q (ReplayFast.packedGroup 6 0x1d24321858306d107c6135826d060a112499941eb80023c840e781e505263d1489e866d21263e640f981eb119219b414981f3045a09dc71b9403001e3e3c0f8844901b509de1498f4501be3994071826f19f638020f9cf991e8a3c9c411880920ba07cc78085191f16332c71b8fe9008e099670080bd01c207fe04e8e6483e753a49a88f3e83d736a46d68305083e09920f2c2931e8a19b41118f2703ca0a2440a881120ba41cc3d08823213e3f5c71b8f99000614dc1218fd51e01079611182931e8a3c840f594071192404c0ff87451f3218b4693865f03ba07cc0f290170c12512c12241eb852644f42d241cf8002073c0d582912071073e0f590931b5236b4052822305163c9c7a28ecd04ee40540e78f99048e208c8398811051219c46b78f9b1f1e07a42cf8e4d205909de1458223212609dc7cc81cf1b5236b43e5828b0e8643fc9a284fb056605f405983eb127e16920e7cda91b5a1f2c79387af1dde1f44a7883a11f16073c7c98f01048a48849b080b725da023403387ef1cca087478b427785163d1479386071046091c8398811051219d43388f931f36080413b93b483d73b340f58f450b523e144648309074218bc111901503fe1ebc7cc430983d63d142d48f851192424c184862f850e0c7c5d843099cee36a46d68223202a404c0ff83090e8e3e647dd82ab1dde1ebca7880d702fa3e4c05b808d244116a60f58f451b5236b42d483a1127e0c14793862f0e1217847c987df244619043558f988fbf1c247938f450d563e649c387af9b5236b477787d11f16073c2c08f01048a3e748af817508de3a42355c8230cea20243ce85c48c5f36b46d485a9127e133c18d81eb1e8a424c3558861066e0a1c421862f175a370c54946ab839a2e84165817501661f2c1f584fb0e860c0c6ad94c1058516a60f58f451e42424c2d2828717622c045498b8b16f10996135826d1cca3e6c338826483ff3c9c3038823048e20240f281ff03fa1ffc78b8f931a323802132c26d04ca3e6c78b85e718c1169611181cd247e1f7c7938f0106d33e2c2bb81c500761fbc85890731cca3f5c13b85f11f3507ae84985a903d639dc2678dad1b5239dc7c2828b244619047cc86ab0e1217847c983691f3640b42d2821a86d319bc2c7831f06d107ae6d48dad0516488c84986ab09a23db43d781eb040a07dc1018f171f263c046858e008f5f3e141458da91b5a488c3208f991b4a3da43d78e6504b60b3478b47afa80e1ebc6da87450e8e1d54394872f0e0a43723d7c41f280e13e41f3842b13b60c347cd82510bce3c5c630866f1b6e3e4a355c6411f3221847b481eb040a07dc1018f171f263c047008d190f5e4d422d4c25f04c209641298e651f363c5c85d8f26875b3ba453a400180020eb490086ab0b520292355c32b1f0a1aac2d4c28f0b511aae18f8baa8b530caca038c9717064e443a282a3247e4a242d44001875a39ec78c841f030203641118e651e4e4d3404c8809101a41743dd80cb0002015402d8e011e2e07d47c981cd103e3c021d6c3ad1cd113ce2ce806103b50eb61d692af1cce0a4c7e98f851bae0bfc949929d09e61b7490b8f8b18e20bfc2ee9569253a4b0447f86ab143232945c246aba5260bfc94e84f30e0612a425685dd2ad213648c38119022204746b292d50d561a942298607203a1d4c52c802498e331c46254dd79d363b2c09986ff1bae4b0417488ff188e2e9caa182cb190a181c3a943ada55e399c5968b1116a22bfcaa18b4f0a0e42bc3619293227e0eb27a4c03d02f907c67a28e6501be038471b8e01007a07c4a0182789cd339a47a293071cce3f9c7a48fd31f093d2673d82231e4e3fbc732827704e23e6c78b90ab10121ffc16a8f489fdf3d140708f489fcf2d2c1438b109f773c9c7328279269a202482e81f303e207947c98e011b963c02734ce7b1e320a347338fbb1f0a501c80a8fe701a2035c7e98979169e42a4734817d04823e627f3ce7b1f76404c27c82231f0a0a347938f19083e3994a4f8099269a09744068f170f76016c0658fd3863a53ea7ddce7b04463c9c12f826104b239947cd90bb1e2d3d267c78e010116116a73dcda91b5a488c73d4f3f9c6e3fa47004f21833e3b3278cc4571f1d3ba69538ab69d97312c0978c869d372f340978bee98e331c41b28c28957f2cc455f8b449d172a740978aa69d132cd45a4836516513a0e12e8f169cf7190472b8f989cf32c9c1b28b469cef11547c747538a0e1d4a737c0e31c0139b65858613162d39ae0978c8c9cd32d2c3098b2c9caf395c0b14e67835e3b3272ec26b1f090b4616884a29cb32b0453e812f15c5395e5d286131709394691b8d489c9f2f041b28bce8e370c8c38d4de38ca24e5a47ac3d71bc5136ea9f890e884f16f426086f9084e136c1c588f510be03841d94e4d885e09e2725c29b0f060d326d9c29b1b6538c62d78e8a9c23073414c820e8e2f1bec17487169c130ac46964cd18eba33442004dfba42e3dc2315c1cd0c5537e632890349bdf0ba40d14a3380ae28ca6f3c31f271d23d62de88f4926b1bec17489349ae7077c69347e99ae61fa247ac6510cf6233c8c490cb11e9378e3fd830c91770c7c45d8bb7825a2eda6eac529038526d619189b48b33166432a4dd19a1a415a454c5651151325e1af8c969b9700b440f484d87ea2132360c7450d81) (ReplayFast.packedGroup 6 0x380404b83a1224203d67cc8f930aca3d1433a8047013a02f411b8f270bda03d478b82751f361a9465e858f08ae22cc20f955281eb16542e08897101d025e7a28e0122424f7422d40919f323e3c7a28e012242145c7008047013a324c05e8f9b046e3c9c048865b05a902460f48f1680af38047cc802900023c042b880571e8a4d443fc889701220e840708e65012e3e4c33a8cbd08b2079204bcf8f26a2038473287ef20e6145c6498f9b012e026e4118f26812f4d440708e650fde41bc16a809384ce3c5a048ce01000200a402b85171f1e024490a845a812300040148f011e8a3e649a88f8f0fde2254839906f0a2e369c6d595551f16024c244915f09fe0fbc7f5889908b6114c3368689083e3e6c16a905f1e2e024479384a30136471432b4093805255547c580011e0200b47cc93511f1e1fe446287f50f9e1fbc83985710a2e024c79382470bda009c732809d017a116c022866d0d123a4430c8f9b06ca128c005807b0211024e7a293510fde41bc000851708b61a247cd82d51e2e024607080f480af3e6478085711c02145c7c7935100ae1fbc3fc8cff0092225444b8f9329ae3c9c04883a1039e3e6c4288e65043a3a0a048cf8f0a2e116c229866d0d1a107c7ff8f9a80af3e2c1ab8f8f0ae23804016851703621fbc3fb87f90f62225c048845b0742457c04980451d22015c7c981cf1f36214412b8e65012e3c9a0e7c66f1969015e0f782051e2e3da402b943c81273e2c7c785171c0215c40d887f9112e024422d83a10156535c0498f26812f01543ca807d0206073a049d15f1fd622943e381b10fde41cc14280931e2e096c0138e648127087407440918cda1a7c3468f931f360eac65a4029805202447c582771c6e38041b480911f16024c842949103c607dc0f940939c6e380404983691e0238dc04b8e00812702447c58029012609de1e08f8e8127024c7cc41f39e2e3da415882c91ec5024e0488f8b1c6e00a404992e9210903de06e8e36812738041b48f011c020e8400085171f1e0efc7c980dd1cca21447cd866f2859024601480930742024413b8e371e8a03dc7cc8f8f07963e4c2b480010a2e07cc793809501be39941828f9b094620243ce8cbc83e716142fd940f0472190c9439301011607f47b4817b10c20b4a07bc3a103e615bc42690ad02c2037c4618f8f012a399407b8f2684ef02440fc809283d73e6c0f58f268123024c71b80290742000428b8f010aee02447cc82771e8a3e3c1e58f9310761fe444b80df068b32f47328f9b060b1a0c9cc42779c6e00a404980911f3209dc78080010a2e36a46d68f8f0d3205cc79382031f3617c4a1c81b0853b3334732420390a209747328f1703e308743f781b082e708d4911934282c300d41014091806a0e840f9884d215a215446187b9016202540488f271cca3e3c07bc3cb04de3e4c4548f9a812738dc0498e6f1e89024e6d48dad012603dc11f85851f1e1a640abc7cb0c7d03de7008e37006a00a41d08f9907ea213442a87b901ba02c4732809516d9024e7008e3700520e8478080931f32025e7c782770002145c04b8f931b961fbc83980dd1cca214412a8f9b09463c9a04bc6990002145c2bc8d2f1e4e037422b8e65085e07c2049cf0107ea1222014ce3700523d1414e80931f1647f4021944d01be4bb47324093853a00a47a28e37068a0c14049866d1f1e1a443418f931f3615a404b87b50f3a3e4c2c781fd03ce3da42df8f170592528c1588f62812f0104000851701be3994976845303ce07f420f842d1e2e050401a8569000236a46d38dab1b5a3b340d3815b033605840ab8e91095e1bdc04b80ad119a226486580f7197a22cc44b88951036166432b8ca10bde431207bc1b306ae12ec1d183651112017c0788c5c812f037c73280010162001c04a94f91e4e09ac04388c91615024e182866d068a38dc0148f450002145c7808577071a1fbc3fb87f920ba41cc44a87b7215a225c7c786910d06114c7c98f9b083e163c65e85bf074612ec06f8e651b4e36aca0c8ecd11322274043809309fe0fc405684a31e4e09ac7c286570df21da442b84f101ee05ca049c0351b4e36ac05883730126025c27e84f10bde19521c6cf010aee00d47ea43459c6e0a740148f8f060a0e341a242b5856a1ca21c6cf450002145c2298f6b04024f6a1a2c3051c6e00a414e80730002093c7cc83f51e8a2dc425d866d1f1e15bc28b845301be506420f8e65113a10bc9ed885f1f3616bc2f38345076622f41c6955286d3038c7a2429d80523d147378e3681eb099c7324029860a03d40144203a0ca0dba014c3050cda00a47cc8f8f0d1a3e6c2f381f91e020da47c5804311d648e414c829d040602947b492f910c10da68fb8e368613098c73240299c6e0c140148f9901eb1a647c740298cda000428b8f8f0d3e1a347cd8029083e114a014c5e71f26163c70080291f16146478093512aa61fba014c58f0aca0eac07a802884ef02540488276860b000428b845b1f1d0a462c191f284ef2db473241f387ea3e3c1e08f8a83e3096c7cd86b11e2d07ae1378e6483cb1c947cd41cf9d2205d476640018002073c149903b03ca029400081cf03ca07ac0f88f851e4236a46d687cb227a0d1c3a486430b02160c6bd8f8b063a0c7c74441f19b5236b43e581f103e616143218e0921fd07ce7938f01068e))) (q (ReplayFast.packedGroup 6 0xa47c98093013607e4700409b81263e6c00083ed115222f4837809b1a323c5a04dc1e3000d024e7cd800107da22a445e907320de001c0498f271b9a399412d92971e2d025e0199060812700041f688a9118241747808dcb1c021e7445e906f0cde06f40138f1708b2520c9a78d8903620e8471b80371cca3e2c04f8e9100c60d7485492da8053001c0fd80071f3200a4048c2071c0100a678085711f36001c0488f27005200b42b8825b053902462b880270053237478b402784a2001e7c780290002104471b840d1f1600d41f680071e4e025405881c10f65001e0038f9b005200042088e3701e23d12003c029000e009c00084111c6e10347c580351e8a0fb402f8f27047207f404b826b1ed5017e04a82d10161001e0148001082238dc2068f8b000e1ed482e838c800f001c7cd80290002104471b840d1f1600d47a283ed01be02c4732809500bd001e0148001082238dc2068f8b006a3d141f6838d0fde1fdc83787b701be02c47328007012a3c9c1338d3d1e2d00a60148f8e80bf09bc79340299f32024c7c985651e8a19d4014802700020fb402f8e3701363e6c0f38f170b2a024479380f184de3daa04dcf990002009c01480931e8a3e4c33a83ed0bce163c45488bd118a41bc83988951036079c78b9441252e194c1448e651e4e0c7c72e405f9f323e4c1f6840f00be15947a2867507da079c78b859501223c9c0fe823704da025a02fcf8b1f323e4c7a28da71b563e6c0f38f170366163c2f383570aca19d441788a907520e8c45e88c1118a41bc44a88910f3a206c0ed86530dfa1cec2df8289063e017c5b38ffc812700a41008026812317b4998880e80533e3c7cc80291c6e3c040198f450ae200041f68fd50fde1fe483988c507e6037c35e81ea80533e647a28f010ae2009c00083ed1b4e36ac01e840f1f1600ec0148f930cea4d3c2448d430fde1fd43fc83a120de1f3c4628897115214d430e86191f3616fc28285ed0bd217ac793875104de23fc4838e6509e22214a2090e71e2e03cc083806702820232014cf0100763e647a285710b5e07d478b934f0912350c3f787f9096a41bc46286bd1f3600a440b8f26805301cc6d38dab04de399466084f30b360ecc42d888905ae09b47c24027804e38047a28f8f0002104401440279c023d140148f8f1f32009c7008f4500020fb42078f8b0ade02447c986752442042c5b140919e8a3e640488f9b0d12167c04940979e8a23241a680a4812736a46d680e11cca10bc8164091881e3e2c2b783ed0d7a22f4460906f20c60b545b18f1703d23e4a013ce011e8a0004013802900af10447c7402981c638da013c00107da3d147cc8f010ae23804016934f0ff2231435e8f9b22423c04700802d269e1fbc839826f013500060008029004e015c049809103f23c02048cf8f0126090402b803d017a027473280a129ae3c9c28b8da91b5a1a6404880f1299a115c7c992c9293e3e2c12e803b1e2e16541d390528127015c049824304023e4c0f38f170b0a00f428b8da91b5a24f405e8f27013a1d04732866d2882200c4538f8f04023e4c2c29429012e3e2c7cd85691ffe4aec20f94428127015c0498f8e8213128c0018fd481273c047a2803d0c0e02ac28b8143277e02f4793808f01263e6c341901b08b6190496483a10211050e28b8607015608ec79380931f361a0c9cc845b1cca0e841e0809902133e2c9b0915f09121fbc27e8feb20e6226c110883d0be60ff2049c0931f2615ac08483a1078232f47c588b50fe24d82084c0931f2619cc22992f7083e3e2c7ff8e6126c1024e348956480af36a46d680570126011c2c28f8f01e3090434c87410179024e7c78e011e02015c12082850c0e145c6d48dad0d32116c22b94cd07420e5c0b98f2701263e4c2b580f10c8e21443428e6525923e2c1e984b104ba3c5c95d802f0cf203d6a0593e481e33804a6680931f260904078858125923e743b08f8b09f2527c04e80bd008a3a4495092fd1ee503c61208da91b5a055a049c2411b5236b43e5838680af024c02b40978d06406a049c047048609947a240579f1e38047a28f01005a145c02b8f930ad6024c1d08fd50ad61fe444b80e10689024e780856b1e8a116c3418f9b05223e2c9108cbd241222d202bcf011e8a33fc7c585770a2e1a4422d83a10c0e02aca19915f09121fbc27e8feb20de41cc44d80e1107a39941fe830507be3e6c25182d501263c9a013c0290002015c01381f91e023e6428b8f8f007a535c79385710bda02447c9809707420f047c5820303623e6c3fc8897039d025e0488f9308b61a347cd858f007a535c79381ed05323c5c05e8cfd03fd024634f9564804f00a402b80010122145c7c78f45007a3e64a148f8b0ade24f4793809707420f2c07a8f931cca19d401392bb101241cc78b879d102232f414481fd1f3609cc464409788b6114c1008b6e81233e647a28f0100ae00040488f8f074215c46d38dab07820f2c7c58f93007606c48af86750fea1fe42598feb0f9e231444b8899113a17042e288930a7616442c98617111233a4769814301e2041a048cf8f1f323c0428b845b08a6107c5b7866d28221a247c58f9b0362179c3f788950b3207d478b40578052015c0488f9903f63e4c11e804729ae02f4793809d0bda39940f187a51e2d024601480570002145c0488f8f1e8a) (q (ReplayFast.packedGroup 6 0x1e64192934704464e4425d874505460e9c800923f016629bc317c02503ba4fe230cc501026e0a3417891d5064a4d1c11193910e663f7444d90870b530e9c0ba862e874f18640be4137851a0bc434691d5268e069c39983a715e604dc56343a78446140447e889b210e07345d081750c390d4e5af85a925290d2e43883a701c2038c70f41ad8f6a0d2c0d68353169a321c642812505e2505c62394950a0e1b0c39a92c111fe1af21a9c353069606b43568501024a1aac32b46bd8e9a181c14694348d5712fc9e7889b210e14041788297039a4d1c11187330c39195e35e8a8086971ed41a581ad05e2195c3558b5112ee2d3c4bc86cb06360a3431f934704464e443c4874525d248fc15185c1016600940ee8d768d97492c4878125122d1aae32b812d05d60d2c37d81ad0d561d04644939525822dcc61346ab8cae0d2c3dc465786960d4c53e812f0d561eba1a5c1ad0cae0d2c3bf92dd164e13242d5953f27be2cca1a5c2eb05e2021c762878905360d2c18d90c30e0d195e37d84bd035a0d4c36585010fb22a1439a86570536049454287350a020bc49749417292a4f3c1928cf30446226c12190870c39195e54282f10f12195c99047d9aa3606b23bfc4bd0efd1ed617887b48f730bac192863f27221e2414f88730d8a1da23dac28d288906b617881ad039a0b2c5d0817525311dfe9e7889d112644243bf46cb8d962a0a3bfd1a925ca1ad2356c6ad16b10d4e0d390bf051a04640d382f11b1e1dfc1a947b3834e06b23bfc1cd0efe059c9ae45cd8b9a48b23d8c083298505ae03f816a8cb302ac32c47af8f1218fa3d2ce13222918fe178863e8f3b460c96b479585e252623b4cecb16a11d8e27f84fd032d1d1e0d587468ea304ac4f3886f0faa120c0a847478f0e4fca3a0cb4f025e3122392c12502fd1c867a68c3d1d0d1c3625b899a860b0c14578434f881a0d3a368cb4f189204bc64246cba8e62bba362c13306464cdc88d46bd9b0e2bc2356d16715dd1aae4398ac08d1b085c7f146899bb637943a58de08d0b12fc09587d88cb712fc09591b11fb9195e18d93fc8cab051444e46438bea19aa31fc32527f918be0e6861d858a23cc1234619855e09122f7c0d70bdd185e1b586cf14d117ee368905a8be71ba416245ef873e26da2f6c31b020246d22f5c31b23690afe0df81b9057d17a63378f548bcf06fc2a581b90aba1bd415f45c5a5662e4432686490d961b1445545c18d0237b432f45bf820252ea2d4c6c302020b120a1c2e90285169602194ce8437127c10d459b9ede14e2148c2eb052108ae3a3822a8b330a3c67245918abe325a2b7c5131abd159617487208a770a4c6b2421b8926086a29bc4a5115914d61f68d968a3313fc6aa44f18d821d5439644e581b2003494444bb8e8e3e8222cc4c92a7d0fc619083f0885f2c640438bfc885b1e0ca7643f391fe26bc48343f1907e1f8c82790cb09c2137c6a8438f85f21ba41c743ef8a0228d21f5c1df041d051603d889310be44240a28944871b38bc1c68f5c87bf2bd443343b9a1f615b43564203896a080a1d4c4c31116494a1d3cd711b9d0e8e7058dcf07ea38621c6c3f51e9d0e1e261807b23cd0dce1c5850b098a04ac06486291a3a429438684e486d301ec70a41f38a0a07ca132c26515dd0d5e3e280ec844b0894a1f406580ca01a4817401180220074a9c4011aa720044007801b00c6024a1a6c66504f90d165528781154d0c26288911112160ee44744305950a04bc56441e983d22ff216bc32314e50b461918b168593118c728429d80f62c92148c6fb239d0a26366819684e709cc57442778c261d4a061c0c3116109ce53f812f15850996563812f150508e61c4848b1c620f52101c50320b107fe03d8dde83fb143437f92e1238d07de8a4900683e7141c0cb41eb896e1b342828b2a83d32c640978bd483cb3a2c53941e3833e2dac24d852c83b7067c922852c839f4e2c21d41c1816605d49dc41738822116a0abc23b15ad050e1758aa28277523c86e410b9fa62c42084c13b0321005e1af83611aa5004600b801081ef0a2440a881120ba41cc0844071895a01c2079c3a108b503c603289028163444c3b14093a49a0642048d24d033101be0ba951c805f036c017806e80af12e4281807b20b100be03580da805341cc94b402787421152003c3a107050006014800101e200041f68007004e015c0fc8e0103f63e4c12e802f1e2d015e7808029000e00041f680911c02024c79380571c6e00cc04b87b520ba3f542b582071f2502467c78f01005200041f6840d08223e2c71b857701263c9c04b937d286500a600380271f3200a40488f92805f00bc7c5409184ba3c5c2ca82571e4e17b467e83088053001c013802901223c5a049c00704ae009a048cf9903f63c0412b8f2704c6399410e87ef26a20242014c02704ba001a013c00700020fb4014802703f238040498f9301623c5c0178f8b01e310347c740b1800e078c0134093800e07ec013cf01005200041f680931f2615ac0138f2700ae38dc04dc09726fa50aa013cf0101263e4c2b580291f36001c00082551cca009c78b8d890ffa1fc40d8942b1f16104c71b40939e0200a4003800101263c9c7cd820703de380478b86b105aa38dc3fe84130fe206c47c54093800e081c00382551cca380407b802900ae0002014cf99000e) (ReplayFast.packedGroup 6 0x58c1738351174a2eac8e38735063e1bfc487881d221220a4142815105c201cc0ec864a86a319b4196878f06050c2e18581630b7e05b487780a505d604b41a88b7722721f54865858886a3132426d8baa86170cac4d3874313463404186830b053e0a9425d8311024205f4024803d0d520d445bb46a9a4c201ec5d28e3b1bee1b0c3794351a62a4ec40cc826704aa0d422dfc6fb05d611ac0a0914f1da6040447690cb133216268e38baa8a1f0cb40c08bab0a1e058c548888f174e13cc54886e509720be417386d30b7e52ba299c2f90bae4c72287c0a515fe2a444d089a5094e223c0b6847f174d13ce23f816c894f1cd425c845f05ce26d40fe94af2206162c030859d020604140b894f519810c0e0528bab05ce0c7c17c89aa850704b418f881d13260cec39a8b771086058c943910902f205b408090e4808f02e402380491a8e05b45d58b850a0604647f98aff025e2e9c17d82bd058a0a7c36186e502c64b04658873511fe07643a685330526395a13ccaff0266143c00280a50222268c4d38589053e2eac37f92c126521b4c65888cf05d207645d3847f25aa05b4012845f011e02d404f887f170a09e42538fd90f5600c45bb909f096a202442b87ff09e509e63a1830302c60a0c13c8647050a0a4c9238ba48b13044405282f70d520af42c48bab0d864b04476887d11fe1c1c5d3812f2a122e1425b84c102da4ef45bb47078d86268c4d3847f0dca4b540b68163004a1cd428280b50e9a2e1483f8e5716be1cda365d4650faa343a30dcfeb02d913c617c84f085eb12fc9d3812d05ce0bd47238151062e20cc16a44df862a058a219c347098a06ac3668934862308b418841ab835605b2213c90512c6243c3619109086620920d5c1ab035242fa0d5c4df018e067c0d580a509be031c2138347098e29c426d86ac8357137c0d580c689bf0e84213861b0d5a137a30dc42707421b2c38384c7068e186c580874709b6029230dc19f0c35136e26d91c68e0f29c40cf84de8d97109c1a38749098e1c24336926114e25504091c929124a048a356c19f160d109e21380a50356031c30dc3a109bf19140928f7502fe103ca8e4427884e0d1c02e81a90e12060428b8a9905da04bc51d89bb098e370418e8bb72a7e45c43f38bb105be0df4988442782660d1c48289151092186c1a3890512261fac19081890192243c884842700ba0a1c26385171b8204bc0d48a8b152624941be8a8c884f0c8409594752a2d05b626f8b9b1746109c3568afd0d9606a4547816d111e2e7a0b6c4df17361c1c5ce816d24d611245c7470789be2e6c21386cb03522a3c1a38d59174505b63568afd09be2e6c2138ba302da2dd43838b9f145625cc547956f032d1c1e3568afd084e137c5cd834700ba06a41b98a8e82db2e8c21386ad15fa0c8426f8b9b068e507489e8a8f0f0203245cf82df02da2412365c6ad15fa109c3658a8f1746137c5cd8b8b018d1b2e26f87c917351ab626f8b9b0f92137c5cd8427033e1ab45cf900f173a0a1c0638ba313262a3a356c42709be2e6c0cf8179133e26740bd944706360404063834717461cd47fe890f2212046454782ed2719109e26f8b9b133e2674052842728922bf2213cba309be2e6c83d8b9f0356031c1a38735025e065ca2a8b9d084e2e3c220887524c22a3a26fc6ad15fa1c1c0cd8a8f097e1b2c052812d05ce2e8c37f831f0342137c399851d1aba2262383c6ad15fa267c4ce93548d971ab457e899f0d7b0674193c3271b2205e2356cba320022a3c355d2c11132430410b88cd032d186614286191acd19de05d94e08c7f06f43fd462fa26e3f122f4cf510bd23d4a30cc6731f8117ee585808717a116a6039865a87df1cd41f743f38a021cd41f9874c8a772ecc32888cf0ced10b61628767048605f219ec73f278d0a6e98a821510324c8a025c04b276e093a044c33d01110a5e26f871a851b2b3416f4225816e05d498f41ad816608920d2c7a92386138a09bc0c91bc50226178808903564752044c7b5011206946448b4f268e1ccc09b41a58f6a06b417881a51c961e0c14d82f1085a17740e686db0a7655a410686a504e2077c31184d31ac506960d6847f0112069437f8735052e07cc2d48b4b165a184c5968b4b12f225dc14682f1064a47541118779272212ec15282a3074e48fc05580b302ea4f240128b3701ae527c33488f521ba075c16245a98e6a04de1468136834b06b40448a5b14ba0a341928223272212ec15282a3074e48fc059862e826f0c941119391053e0692044c7b50b52022409b81ad0bf61e0c31f45fb96ba1bfc5aa8fe11132432c1468325268e4e44399876b11f6191c59e9489202e077406882a3247e50322d4c7b5011204dc3d98a82811304dc0d680890f6a1cd437f85fb097e51e418d93cf1136421c3ca850105e20a3411185a9272117ee23f82f10bf636cc30c81a7096629ea2fdc6ff0e6a11fc28082f1065a0a5c14691d5064a088c9c881a70a3e29ec48d891f14fe29dc1d388991136184c05590cb107a421c3a9874d07fa4b5c2fd83130d920f743268b60852f02ec146832504460e9c9c840898f6a06b409b89871312434c23f8b490966140417893cf11360a5c0e685c718060a8c32b8b3506a62ca42f08d1b1032022401280b31945195e05d8ba08c330bc46918e4a826f186409b828d035a)))) (q (q (ReplayFast.packedGroup 6 0x29412981af010e351c8c8836302c61b8c276821725d22e2405588cd1a7e3f92164c12300c205b4092804704f201840b6921b024611fc0239001152909e6043817884a701840cec98f02d9048e030816d0246029490d8047011e01840b6847f160612f40ce8163279e22745388459011e29c4030816d08fe2c0c02392dd15ed067609180a5011e01840b6847f1606011c8c8908d250e29c43be8af716021954a0c412380c205b4092808f008e145c196812302c64644a4b4123808e023c030816d08fe1504581408f80c205b4023819d0246029423f9531152a12f40474123833a01840b695310245067602384bf00c205b487780a5008e023e3888d1302c5018603080a5008e01dc04790c1033a046403080a50336011c25984fd0a3a2274449889b107a22648658253218a471c0b1817d04f21b0c3729509160509e6055873312c2259400280470a2e1d84804860716d22be4205862524ee124c24f84f10f21094e920804683c713f49eb41ab82fa20e4804419d833a023e0478061014a0c7c02384b309fa147445288491132432c8e381630dfe1dc4862873b0e7a249c491889f11aa227444981ab0dca4c048048a930c0e0a1c32683390cfa0c5c2dc8b608357249c4918861152a0cdc38b85bb062e16d45b0408f80c2029418f8047096613f428e88a510924f5c53885151132432c37f8771218a1cec39e91c7124e248c44e8893151206ac4308a950e2e023c38a41ab82c62494494892712460184052804709fa0be437293011026214c8048a93093e1c1432683390f96158418b856316c10676023806100ee0292063c1d30be5023e8b8858f111901de25984fd0a3a227488488992196454418f86ff05ea1dc2030c46b065a32ec1924047808e01841a480a480c3023c063806100ee06ac0ce8047068e2dec22881e3172a0e5c39a866520e210ea0f1c19d008e06ac6698346818f01dc0ce81ab00c20cb402383470e921e2c5d6808f16f624fc1c88b94811f06740308077008e1f2454a8b8b035501de02381ab033a09e403b830310ea0d1c0f18a9307222a34492892909a20c8439a8511011e0f845b280c70976094c3038415152e012405a802508d20b242b79127095619a45e542c9868e161c7c0874b1f49094e25d83e10a5a0d1c3a485111b5e3e8c6a485810592160c1db8fa502da3e7c0ba846f1d25031e1f0892512520604286843f26ce557454484ab0712127438d93290dfe15bc2748857099612d40b6408f90ea2a4c492892909a20d1c3a486411516184c7a98fa304be0984178407784f2011c0d5819d03c60c841a3874900ee06a42948a9306060e4454684410c822a2c3098fab1eba097c12c825304c239d478f8f3321423f3a03bc279008e06ac0ce8303068e031c1d081e306421d243e48a93072205ec5468179088201143208fe9151602f49df8613011e3abc6f08ed11d76427c03b825904c22024753907d1dd90c0e02381ab033a078c14387c9152509e6023834703561cd40ce8d6104f10bc621c843b07ce12a41ce90dd09e109e61a3873503c609e417389b5103a162c5c581d9050a02fc5bc847f0a6640642f0895e850710240be42799ac240845c941e394561e04807897324d6112489e83210302078caae8a8b151a270454441e382560d1c39a850d05ce4314362871b25821bfc40e858b122606dc27487d5050a02fc0f1827902fa54740b684b90fc20d64253427982ea0d2a0f1c0731fd2499c0a4419d808e0d1c0d5873500c2078c0cf81a9033a2c0c13c82830f0225cc89e8fe915ee05f408094bf24ea4312141c04703c6067c580804703c606741a38d59035509e60cf819d068e09e43c0926b089244f457d8af70716130c03d8cb703f909e60cf819d068e1cd46b08b0083c7011c0d58061018e0e84141827902f200440f182f1060624a41958d908607011c807804702f205ec063807b02020d1c0d58735131e05b42828d850606104434486c3025a0eea181cd61170d0bc6023806105e242741a380c7065a1d2454a878b131e01ec227816d1b0a2e22178c0c70a4613447b38a9483c70cac0f14279818e09e4538828713250a0e3e4804684f32c0c8078b008357011c13c8047137626fc0d58b070d5a4d520d5c061176a13cc17384b900c22ed414182f903550a0e18e812b0302011c0308bb509a22c1419d8b7f107e210c827910925de05449888073088a425a0d5c46b00c22ed40238285050e2ec44fb878112e62dfcab38dfa80c3011c14182ed05e20c0c1a381ab0d9a0182181c04703560d1c356918085e30a0c1768047068e06ac170c31f2a5d0a0e023834703561c2414187c905c20c84430952e85c324a40d58347033a29c40bc85ed1b210a0e02382798f922a620cec19f16f9018618e86a31fea10cc47680e1209e0b7a023c0611522523402341558bc20552023c0611522067408c949b008e09e20cec0611fe62a42030cbab00c22bfc0a0850f014a162499483230282143c052847f024a2e9c178891680c304b4141819d061602945d382e708fe0d440b6918708be12e45d587750a1a0c7c37f8ba5050e0bf44c9833b107e454444482e100c216743d14283864e0294173830b174e0d44181877517562e941438282864f269c193458985a60c96192938886a311fc0a089a706a20294169832686a311fc0b684b9025a) (q (ReplayFast.packedGroup 6 0x12f4aa2851c814b03d4923405f8d9a25d201ac0a50aae152434382990c7a181c1f680170176058c01a805f017a297a02fc55b002e152434386f50aa2178c04487931f9a39141348283097a147444d85c700be298451e89fd24ce558a02fc35d1f7215a42de89c702c2122414380951e1e3d841188f34806b15242a880170bc60224343879304d20a0c1ae824d017a12f412982cf1f263ecc71f80350a3a412444f88d52952191c02f84d31e6209ac7d4833122e62792141c68709fa140452240bd84d2005c34380890ab6152437a8a4113c2281405e895502320612134c28304d20a66896804684d3005c343808913ae0a64528828714aa09a42ad85490dea1e4c7b082830aae154431e8241046a058c8218d571f990a6605282838366164450c801714aa1a1c1348a590112156c2a486f50aae294431d8793220d094e34385bd059d093634380172476297a125c00d011f11240474239833e05ea0d9c01723c2295200bc017049629741258239002e02240d9825313f6275c2c88b8b12f1092e0d9942f0019005e0d985910366094c044824b138e08e403d824d0a02145c00b8015003a0234006835d035e25b46ee8ddf0cb6110c0808d311a2d092e14180890a2e005c00a801d0366094c046823904960a642c881af1ece25ba14cc239097e093414193cf049622943e381b304a6022400b859101cb00341b0835f298a02fc28b8015003a02341ae81af12de01ec052912501ca37744b8869507ea3782141c24d011214040d98253047200341b0835f142227b403d941b1132229482787c70506531405f80eb0b222624342833305bd0a0e04481b304a6284411c8517002e005400e808d05323d9a126c24d03660a0c00b8015003a094c046823906ba29bca1187751a2228bc5084283801a0d749978a6e849b005c00a801d0366094c046800d06ba09349978443206234346548940849b11fc0d9824d26022892126c24d03660a0c2c88974850708e428b8017002a00740d98253011a02241ae828300f60d946ee82998b2206ba141c1b304a64c045044253801a0d74620424d84720224125868713c9092e25f83212022331c489876f0c8e134c05f8ae70a4108e600b823912420224497800d036650bc4a6895d008e3bec49d88cd1132056433280bf09a508e62c881b3835215242ab80470d0e195c31d41a98596011a0b1c00d06ba0d8405d9362817b01ec143800d06c20d7c7f58ccf113e02fc46a945d087902260448046802f005c05e8d6a802f1a1c02392630352005c0b18d0c835306a40239263036608e451b845a84730a6405e94c8836702f42ab85490c761a0c348869909a62ebc133862a834f092c023419d801a0d741b08416817b02f40aac0bb008d02f63e4816d0042005405e808906ba351c0aa89d712da274c92089ec82ab05b40aa84d3017e0d746a38687033a25e452e84dd14b106760918899209e432c97780150046008400e940d238e26220b6c0150046157c272819482ab008400a80bd02aa058e131826f001a199408c85570a9207340c282470dca18ea0aac119001a199400b8a3721ae116a091c7630a3d02960068443011f19946864061849a011e0478061014a011a08ec4bd2a8a458a052c9bf13762a640ca952120a9011e04780611532029403080471fd62334a0c816d171a437c5bf40a580c2023c54c811902f2011c0308b07024605b425984fd1136171c41e8899209e023c54c8517042e021c0d38b8d176a029426c8ff125de13b405f9311023a058c0aa8b7e82c712b417d85c7107a04645af83650d8639541e481ab0f1d04762f78111023201844dd89bf008e1eac08e8b7f004a0d9411694ab287d048e0308047033a263a081c0e119bd030e0d981b705b1023e0918061011e2ed405282e7025a011c5168b7f02c62e3427f88d722ee08e40238061171a17847ef889b0b8e22648c48073020213fc26a812d137a26e44df84bf0a1211fc17c816d08be040c67083d3242647fc1c4839702761b0c4448b990bca11c437e8701245e0dac061423980c202941738047025a058c5c6926711ad058e03080a505ce011c0968a2d16fe023c5da84bf02c605f4080814d221222747f593cf09be05b20b1c061011e2ed405282e7008e04b45168b7f09aa26ec4df84bf0282145c05a80b90472058c9e7889d221247b40a8810100e605e42f081af0cba00946bc840f29cd08e60308047025a28b45bf84d5062a05b43af80730bc20be4372872d23fe12a42079504811f0294173812d00c226e402384bf0a2e142438486fb04a605b422f8feb25961d7c44c889b113a058c039864f107a224c88480051fea46a48f688590d8611bc36386cf0b5e164c0808b7f02fa02ac1418c5b0472124c164808f07a10b26208844d250108e61c4947f04710a0e02c8fe484a7018402392dd16fe13242d5953f27be419a091c12300c226fc35e8b0682470cb40a08061008e048c169819d810e11fc5da4123a186048c0b18253008e12fc9e7889d22121404030918f0cb60b945da819d00e6011c25f93cf1136171c280806108e622fc1b186c3248601ec5bf4253808e05e40808ce90339048e095814100c2011c091916902f22ed408082eb279a4424092889d0c35048e1968061008e0b4c04391eb1769023e3a1828280c3023c030816d008e145c23f81230592) (ReplayFast.packedGroup 6 0x11a145c28b008d142631380468487090c023423f847e011a0eac1d5008d08de11b8046847b08f402342418482011a11dc23b008d02de05b8046846b08d402342338466011a113c227008d02ce0598046839b073402344f38c46011a147c28f008d13c63198046849f093c02344df8c6e011a269c62d008d075e0eb8046848b091402342298452011a256c639008d0cf619e8046894b0f6427c91a707f912566a28046892706fc0dc811905f60af2244c32b05e1088e0448222874b0e9407642239906088c57084891696011c5f6849305ce4f42249c22315c212245a58bed1496293c640888f18fe11fc2538c6c8913011c1118ae117da1224080812518da12e48f687d52196471c9c18c8089131224023923f149a05f4059832b01211226023923f149a1394089865c890b044c22cc4e50125113e9c1804684473fcc5a58047149a04442278c810e6a162c05f80c918be088c0d685ef175e02dc012444f9696011c08c8409008e31fc0979417188911364138443863e4e9221fc677008d10ce0448b12882f1b0c0c2c185008d105608b810f09c910461ae872c881304643728184805341bc014440188de3e5a03ec14719d601f2188c6010511003600683108537003414d433d801a0cf21ebc00d0c7d0f2600688f0876f00349f141c1801a070209dc00d0275024e0068092812300340484395801a33421bec00d11e90dae006898a86c3003430f435f801a22e21aec00d22090d56006853686a300349464349801a15ca1a3c00d1fa10596006816483a300340e84343801a1002196c00d24990c9e0068d82864b00349484315801a4fe2185c00d1be10c0e006912685eb00341be42f1801a511a16cc00d26150866006821885a700343aa42cf801a1cfa165c00d21b90b2600690a8824f00340934299801a0f5a148c00d20550a2e0068ffa851300342b04025801a0092141d24b105a0a420d2c83d0b8e0692134c223008d094e26c872c849b0034926819284971254252872a848f00348128fd084631f1407341b39a7234ec27d419d8c62011a0b6c4bd064233c20b1d377008d0566346804682471a6403040f5993e14b2072c5590a9614b484e8411068502ee7608046811f091c023405f8e86347a01ad451008d008ea4580468043404c023401d833e05e200bc00d0ece426426885a0802b12fc095831d05ce37f40a8400d8d0e008c010835d0112003400a8a2513ca351c6e0911912b2132452c82ed1fbe2824516889d091e224c42f9109284e401a00ac0170b2200841ae8d471b82132488c800d0112008c0d98015138e4b744974015811200841ae8d472232008c00681b322c622943e381af002a00746e084c9011a005c02e892112de03947b3401780420d746a380212232152400680890046008400b85510f2600d46e084c900be178c22d8a091472298202fc021002e0d7400a85510a92007425884c9011a178c22d8fbf1f6238546868d570756191c4f789fd050e029201ac01701121e4c2a4800d0aae18ec01089e5139627748f2917508b500360448021001a35d488c8035035e036401080891aea446401a81af1b82126c94d4035804205543924023802e1a1c533802106ba351c6e0911912aa12c42648a55140a049404489e1279e22943e3817d131e02ac0d795290b220a1c52f4021801a008c02f9093002a007449f808d0a92154401a80170bc61a1c010824d017603d403d808f1c2e094c53340f580be0034011893f0d0e005c1678a04811f008405d807b011d02ee02f802321261a1c00b92a912a9023e010800d0046017c8498015003a24fc04680350d0e155c2a48e151c0211043a5863b1c310086006802300be424c00a801d127e02342a48551006a005c2f180210ab61a1c37a835d1f9a386c7dc83ab13fa0a1c023828b1ec1017e01a8021065a1a1c00b878a80431a1c010808913c900860448021002e45cc4f040358496008a010c023001a023c01080350112272a01ac0230d0e155c2a48985090a0672010c3ed006a0084044805e8043152434385570c76008c006835d002a0d840108395088a40344af8d0d04c609bc0d382012971017e00b89e113a6271c75489dc806b008c00b800d08923434323803500be1e1c4f089d313da271c95990450f99017e00680230892156c00b85490d0e1bd47e340358c1a008e3438017001a0d840448269006a008c4f289e113a6272c36689b3138e276434380890046279400b89e113a61b3401a89cb0ab6152437a85570c761e4c88389dc804700d4134802301ea1644091889901760564150805e82b3003433284d3017e164400b898102b229aa05dc269006a008c07a85910176005c51182a112e102ee00b800d06c2276405d8a411366281207ac02304d20a0c00b80f514be28f425e82a10a3a25f444e816d1126298c845895081eb005c04486870f2615242ad86f502c203d41438f6081eb058400b80890d0e1e4c2a480350aae18ec01180f50c260a1c7ae40f5802e0a245114023806a005c34380890ab6152437a835d0aae291451280230c761e4c530828701ea0586145804681eb0f141c681751d7d008e3438035144a2464522801714ce09a4006835d06aa00541b08023004200742c889d90cca50345048d0d29e626cc1b286c71dba3b6c34a869b1db2420c76b40bd833635aa05dc2690506))) (q (q (ReplayFast.packedGroup 6 0x7408c80d3032626a43bd808900ae067c80784290ade00440848aef18a6035463c4109803a1dec11c80ab020215bc0ff80bf0212064456e41ff803a08e4022819f03b61a6c35080b306d504260558101017e04240c88956821302fc055810105e20c6c084850309c60d940c893e115e504260c88ac681a7064c4d4877b0112015c00e8239008a04040cf900f0ade034c25a81090d9a439c44385c70f5a23bc3f9834502260ecc0ff80928767179c17293251b8e44e44ad41ff817e0114055810105e20edc18d91b5147645540c88ad48213034c4d48429003a067c08c8011021200740898239008a02ac0cf900f0ade11240ed83b70a6a287a084c345003a04640898239008a04040cf900f0ade0ecc0ed80bf021207fc56243b38d361a841b580bf0212287c272436b809e024a1a2c0b304710c9e193809281a708e4059801d047201140cf900f085215bc1a280d306d651340ca810f147e13921b5c01d047201140cf900f15b6254c31c40d3868a007411c80450156067c80784290ade05040c98a3f065a024c08980bf06d6034a1a2c08900ae08e4055801d0202067c3f98345032202fc9bd4345803a08e40cf856f131e01140cb894315be0bc419680930df20c6c05f92491222044c43c836b1b722b2a0c8c07b05da1f02084c4e310fa46246dc8ad101ab01ec6c240d395b630740cb860518b1015e11c80ab033e403c21480d31786015c06a8bfa80af15bc5e8877b234249bc9f98aa717ba015c5f340d5833e403c06980d5131e2f9a06ac19f201e15bc0698bd10a0e10a45e189df003a08e402280ab020219b423584e306ca0e04441886d203e02cc5ee809308924d2c06a8875068a54e403d8e0681a70074080819f201e08e40698749021211ac0c891b526a60c6c17285e705e106462b78bd5003a08e402280d3033e064405989e917c20cb4049811306d506460848239015610a48aa8bc68213067c084898f17d5042600e8239008a10a40cf856f0326065c4e88bbd05e20c6c925891110f204245eb844903b6027406a8640821306446dc80bf0211064e0cf898e832302cc22c40d3833e034c32d86f90322263c5f44191847202ac214819f0ade1dec29791a124de4fcc24d84b11542065c5eb8bbd0322064c03d838b07b602fc18d8423033a156c43b887b10f21ccc42f87c712220ecc07387730b5e310a32dc19f17fe1dec9f98bea81a710a40698bc717fe08e4055819f0ade1dec8d0926f15562f8402b8bd481a710a40698a131789034e37c80d3047202ac00e81010ade1dec5e989e30a06138c1b282f106362012069c19f213a126c0c9831b0472064404e801d015604042b7865b1392034a32dc6f90a06138c1b2880481a7034c3204657976e0cea149c54f0a860a4c6b94655a0422b422aec55d0dea0b0a0eac0b703aa093a326c5e90385180e97e86028ba7174c2ce8025054e0702325d28f1e920232320c121022600922e9c3470512174c353459f813a01b401243118b3e0c4231fc4bd0e1e3ef49f245ff885617fa31ecfc30ce23f12129c2ff04a50ca633283288397134c0e583468c73045422c4631897243b21f7c4bd07dd189e3a1830c8c3300b445b45e999c6387406e8e2c8b2319f4a0585208adb17a430c86751acd12de1368090883b16b41444217842e2bb2139c6d3053e154210bc21704e6189c3188a7f01122a943888ad9258223b492081af0eee2ba431c84b72a121b0c011421784e6383430390ff0d86189c3188a7f042e2ad42c88ac329e62ba46768ad90ada140c1b28b5f1b7636f444191d110da10722c8c59104e5085e313863114fe18f410b900b044518f613986270c6229fc56194f3230e2ba2139c0890c4e18c431e81af0a2e0be42df815504e518f657586270c6229fc88184e1258223fc39a8161039a16fc13481750bdd189e3188a7f0b12189c28b863d0c722b3c06490a709ba2baa313c589158618c453f8089044613fc31393d70966187c56c46278c6229fc111862715d518f62c48ac30c6229fc9ff8ab502f20404960887d09c6380a31cc2730c63253c31882230913007424482388c6f26b482346318c6218ce0aa85be8c630cac0448aa51586233444c90cb063e49c42918aea8c5b243c41484428c57044c2724627931e433c56c46258dca4022311c155095a2a5a30fd08d08fe1e420b6d48d0f9205b230ec7030e0a0b3c14587648c370acc2a8440984860b120b6c16d008e1e420b6d093230e088c204861b21fe3fcc30e90c1010e2d5c17484bd1fe61b0c0b69325293a2cba30ecc8d1fe62d4c846924118e5186e5e7884b17e9102608c8532808f10240234247848e011a0d6c1ad008d183637680468097012c023442d885a011a1ebc3d7008d08961128046874f0e9c023434f869e011a2f7c61d008d17062e0804683830704023422b8456011a1cac395008d17b6708804686fb0df402345e3928e011a2dfcba1008d16eeaa180468b6b2ebc02345ab9706011a240c481008d168650a80468b331664023459da47e011a2cbd4d9008d059e0b38046868f0d1c02345939202011a2c8d52d008d0c5618a80468b133f8c023430b8616011a2b9d489008d15be43980468ac34e44023455f8b2e011a2adc9eb008d155e4a580468aa34d140234549a8ae011a29bccef008d14cea0b80468a474054023450fa02e) (ReplayFast.packedGroup 6 0x263422a459785f2165a2f3c3c9296600922e9cc6f0ee117063bd87668b77021c58b459f87923742205c7cb081645fa2b2cbc901922c2a2afc5fb17990b461688bfe8abb32440438b5c8ab7046474c41bf837e15722abc0ed0f86227c466442f885e2fca29ac25700c114be14382168a3718042fa808e8553026415444e987fe08e2211c2f9039a108a273c1250a6513960bd82f102f1136e0318024896307341a9407f80fe0092253cce7062d10a60598024884705d4162416b859213640b5441182324a621ffc2f10039048e091824487bf01ec14643b98d3e1a4412743af865e3d1a1bec31f067620fc42390cb21d24dc4862429385260a621bdc4bf2ab60f8a1b5c0a72776023a1acc0630c950d361739142868b138c92a87a8864b1bfc6f34311a2fa0cea170c12b06420cec6e9883f108613bc86591092a761db2123c133048d0b7e95c861e844b055411242bf857e104200bc777002d00360de800c8527154c14942d98d0632ba153c1bb0b3d0a760de8310845713cc11540c785f2031a0d6c0d103590a0e0df86bb0511074668081d0838302dc0e04203a80e0df2071c3650406038c07083df203d07f644189cf110621b443e918906ca140c80f80dd1b7106de25c81fd05ce1b141ac81b7094d09963f482de80af284c1328057029e44f44d49093164e2a0c03d84c3050650bc59e86ff025a0b9c0a887d52196451c27390c48507053c84982651352015c541913d164e01ec5ac86f9063e159458287dd07160a142d786091679080e67a80df040509961908057029e44f4849856f0266099425884830a561124141829d158e21bc569429d97163024a7b8c1484cb0994141c14f0b75099602b814f227a26a4849856f0a2e0a0c1328b8b181204bc61842838266091c02b814f227a424ca1785dd05062ae41c58ad285074ca4884813305ce054417089b4848f091c27484e70e35091e28686ff10ae4ca202bc14f212644f402b821189a207fe2ee838f29da0be436d8211048e0c2a0fed10309d207f202bc14f03fe1bfc02b41f7a1c60fe202bc2830642053c89e81f700ae49244888879029e44f4849856f051e2e2c5628adb11f20d941538ad08507053c89e81f700ae26a4849856f15020a3c1418b45157e0a746b482a788920ee47d8429d88be130c0fe4283829e07fe2b7913d2a3d07de3a4814f227a26a4849856f0a2e07dc097951f06d6065a0fbc14f212626a489e856f03fe0a0c0fb90930506352c198924b232e243a0fbc735212607dc40e4283853a0a0a0fbc331066a54bc0fb8283aa3e29ea0fbc1f700f61b0c9bc8b1e83ff1cd485c414f84d21f2428b832503fe04bc3c0877b002215bc141898304ca0bb418f88bb025a2edc19d8285062e06a42df81cd106a181c34a86810d1e13cc055905d054e2d1c64a82d9164e39e403d91d31e0a4a840a742d98166133c8de83cd0f6212ac1cc85d2854f131c7ba953f06c621ac1fd42838a2e0c940ff812f0022141c1538283123a29ec16c8f7525d20dec1a6836301560c7c9388a7923462432141c73503fe1314176831f249646bc48785af22120a0c35a82e183b201cc2f642a783fe0a7617482e083ff1f243c0877b002207fc19083250ade145c14e8a6504ca35b45c589b5186207642ce85df069a17b463380730ea10a76147859d053a0b942df81a9039a157c059868f09e6134c40c81bb03be009414882a705110a760ff8781051e1cd414e80570d8a26d42c5829f03b202fc064830f1afa09f45188344869b35f44ec83c909f252da14ec1ff0f020a3c39a8b8b136a162c32a81d9017e0d320ffc7810ef600442b78b5903fe0e843e4951f15022afc18f829d05ce49c41d7890e868b1d142e041f78df207dc92543258f9200442b78325032e1dec3c0834516622ccc53b82ed05c10d162b78325032e1dec3c08517068a0dae190836b07670ba4a97436b911e09921a2c56f064a065c3bd8781143a314c5628a21094d0c963bd87810ade131c1928193283a0dec1a28c53158a287c59894ff26f21b7c32f873525d2500c147858b05ce4ea44da4345864a50740c9877b0f0215bc28b8345166609949d98962868b0c94a0e8193098e15bc1a284db14ed0d1639a8325283a131c2b78427127253fc9bc86df051e0ba42c589b5017e076432f826904f90c9613482d9898e15bc28d81252a3a0a3c12241ff80ae1144935941d002207fc39a89d907b235f406880d70cca1144935856f1662141c4bf84cf0bbe4f9c2ab8cf705b2181c1b1845d022a0c940be86c301560ffa0ffc56f1662141c540873516760f6c18f881d24e20a14486883d01ab09a4069c1cd0b25015e008856f00ae424c069942f01aa2c6c58e873514ea207414281cd063e0f6c2839271121a20f40f5c2690b25035639a80d520422aba06ac47f06421cd42c582e72656032406189f3094e3032069c51701a62c9202bc0110ade145c3c08b2500ae435c069c3ad01a6547c60e40d3940627fc25340578ade1e040088517024a046460e83ad13fe2c9450184a6802308e400e80d3033e403c214801114020114089834508b1004606a80d3032626a40448057003a08e40228429033e07ac4fa801083d7372400e41918b8e23bca844109a36a07ac197935281ab034c4d4877b003a08e4022819f0852281c008c1130232004427281fe81a7)) (q (ReplayFast.packedGroup 6 0xcde614847f183205049b482e724ce52ba116c22d0c81071e19086ca8327064c0e38337163e1b3408e8b20866f071c0c98089164253f489f86c302390cc636685a4838f02240c987090e921e340e3833118520c7c55982ed098a492ca97890f122a30640928893109205f499283370d861d2c473832b1f550cc60c981c7066249ec20c83b3141a2aec17683e3114a212419d8285039a0cac092859d0802197419643318112064c0e3841907661d24384878d0692283455d83e3114a1f1c18d812509ce16740be8453015602cc7c78091066244021a4c31b07de1b0c092935b27d205f424d8049280e19741a444198d9a10642d2c3ef24f510669658aba87df12f428083ef065e52821d9cc21156210641f141c7a3ea0c6ca9881c718320ecc61441c7a3ea0c6ca9881c724f630820e3c2e9033646020c9c1930322071c21382ed163e2ca402b870d0ca22c8a0e3c2ed084e0074080937f1842015c17e8c1a83231f240e38ab114ea1b3400e81010322439a0c9c5a50f92064c53a414f829e1e2a2d2c08905da131426387090e92109c2d2878b21b62ca4591865123ae4a2a2d2c19300ae2ca2213cc1701121a246098601182a169460787c9155e2eec3458b1d2046109c606468b811218043448bbb0b4a303c02b878b1826305400e819f02024fcc0848c0c8d1302242d28c0f1776305c02b8689163a08e40cf923302aa1152344c0891776169460787c9155e305c02b8c110d0f0a1c4ca46018b4a303c30093871825180604485a5181e1f245578601163a04ac5dd82ed025e30042b78c11050e46b460b46018112169460787c9155e2eec17689f1002208e400e83ff1822040418d91711086442451445a58b4a303438886008b4b02245dd85a50d0e2aba2d2c5a51fe62c7220ac195082a4152343c077182d1806300847f182a49649e78089182a2eec44c90cb238e305a300c089182630545dd860123163032300c089182630542d28b1d0a2e54c455786010d864ba409284e711ce114c3c694668c0302245dd82ed097a4f3c44e8893264a305a2d2cc170b4a400455745a5982e4b1c36e876324b24f5a1bec2e706f915a61d083ed06ca36c47c54535825a39ca251c03d0082093a20fc6bf0d720b0a207c2cb0e511006059835887e315ac84d88b3116a41cc3f884a30006207a1acc22904890b3605980cd045202a2149c32b04d20a4c2d5425386420fc419d4237835a067c11c80d9016e024a10ec15520d507e6095913883db0b3c3b041e7822e043c0d683c929660b22070c0ab049d037e394872f0e0a0b2a065d3f708820f84263905081730b4c1ae8252816b02d405c8458813f1bd4927847c80ff044403f409981121e2a02dc1f91e860b3473180df1c6a05541668e6303f23d0c06f8e35013e08dc79280991f1a03846ff81ed1f2a08047c88ec928c23e64345808908ae116ca14841f07423e242b481e71e2a016ca2088010f76032c0c08595043a4aec45982870b861c24a79855e813f07b47ca81f91e860b3473180df1c6a3e34047809f080a3bfc76480e11bfe51847cc868b011236846d1835908b60e841e0817509f63e24747878f22be1d5c200435983f23d0c1668e6301be055471a42cd83da3e5413781ed1f2a51847c68f990d164e640fc8155034d0946137808e83f307b47ca82cd04a238d406e8dff03f207b429a8f94859b098c731425183da3e5412b8f2504a23c5411e8eff04c6201c73142558f92085a128c1ed04ba3e520f6c1cd03da3e3412a808f049e3b241288dff00c609ac7c1840f1e2a3d0c77f81550b4a3e242bb81b10ff2225c1668f6502be0d641d083cb197a3e42128c40f04a23c52207c1ed04aa099c047425184aa093c7c682511dfd095677f840f1bfe3e340f6825b04aa3c54030825185aa09443fe440f881e081c7c8440f9dfe15ac0f681c50fde096c12a8f1500523c92128c7f10d1907b673181ed04a237fc0708f4284a3094477f8f8d081e014c0338f151a7a1ff43f881b11f1233fc9288f90881f3e342078251007a07b47a18eff0d0e3e44344808d0c0200f477f808f013e0094077814105923a3c01b881f006e32aa207cf8d04a207b47a18eff081e07d40338f910ad605542d28f8903621fe444b8cbd07421a42207c2511cc63bfc78a805b1a7a1ff43f881b11f12103c1e08691a8c2116a344c3a1078215ac65e8f89116a00ec96941ed8d2237fc12882331e4a398c6e688090ffe07b43448e628d2301cc73182511dfe37fc7c682331e4a3734404905d0d1b372c7c88cff03623e22128ce631c6a094406e8dfe84a3093c1038061049e094477f8f910ad638d40198cc91e291a266c48f148d0f1a6c7cc441d893e107207ac17501e919c6147821489b700f404e84da8cdf19bc7e58fc90ce23d6a202c4050bfd19be9018f5d0cde19d47af46858a96156431d8600842700d4093817883a70c745ae41d18426077c10a81d30532074233bc6c10511196e5548b1717e240045ff465583ba335410945bb8b762fc220ec49d08ce1072270c4bf22190a5e6c384e1052d12de13784b68c9716f426090328c7b0edc049453b9cb22b140438a76801b0cac680800d06190d4639a86130a750cb619683508c73144467c42bb8576018230fc63d1eb11816706855104820acc0be4601837206f4047435786ae23622f6c019073e) (ReplayFast.packedGroup 6 0xcdc9b481e2817329d405a8173042e02e43a180cb0a2e429c1d686370722109a006c0cb017205e40bd80450019042619680b90342032c0bc8101131e02d40c881c70212306c61590a700ee0cda084c109032302e40d080b503222c8a0d0c0b514260a4a0c8c28703fd042634380b48173042404481a1016a02e412a87c9019605ec0b98c9d0b122ab430985070a5e115401a893302f2011405581130c8217b437f831f238e51b44868679107a0f24323871907f904260b981a10212032c0bc81010e6a02d48e3881d05ce243c14291090b1200d40a486850c8201cc17c81cd261d042604480cb017205cc0d0878b27e6042417a87c9016a2adc02e81908213022406580b902e61e2c9f981790202068405a8c2b0212306a17ac1a11ab202d205cc0cb131e02e419b81a1016a43847f583e3156105ce0b980b4817302e405a41a1816a06840b9c05702e6139c17a41a183420cdc06580b5131e307c259951301720df455c41a1816a1f2455c95130342265459341a1819605ec50381a0819711041988329019602d418183b708fe4e1ca89844d036e306a226c0b5050e0ca2181c32d06050f8632082c4866302d4198832907c2110605a805709ce032a1f0c52f01690ede19480b500ae067c1438b22865302241db8329065a06ba194c0cb076e0ca433680890b3a4e1c00282f902c207340d485bf296205d40aa85d7058a1f4438f8d8a876f02d4198c7c901710ca605a832900ae067c12a899516450ca606580b5066e02e423f84e71836085c25c837c84ab015c12a40cb865a02d418187c90196015c6158217111e2c8a065c089065a0c0c2ce87c90a2e02d4336832914ea0eb41c88155084e032c311878a865302d41968287065226545924329891a02d2181c089016a02e40d741ff816a154414f844c826f05ec1208ebe801b1d0c00640b5865a02245e380b516120a5c19b40b5866213443e480b50f0207fa05ac0890652109c05a8b0906060cc45e38bb91782115409b865124d221e45e289110dfe4b5a194c08906062ee405a8b090f922a6c1948089178e0edc5e2873506062ee428387c9153602d4584812b285e2f04309910326524b042c584ed2212219c47f847f07fa0fdc3a68bbd01ba11b488f43b7a70e0cc60448303177202d458487c915360ca61c98bc2860702241988bc5178e1cd419480b516120c0c838936a860702242b78331178e2f1419483e1088202d458487c9153614444e186670cd20c0c1db8d7f092e0e24295878b09962ef422f84b90c690ede0448bc706622f1439a80b520e22c22198c623065302245e38089016a2c24213856f17820c8c0c340b5833e16240448011016a067c91989c3046e115205ac08900222f044e1823907fe0c6c00e8045033e2f0c0898bc7016a2ee4194803501250ca605f83b72862109a05ac089138602d20d0c32b07fd005e37282f9002d02e619b80b903423fac44c904f21963fcc22941a182e60684a989523183906860d0811b0a661b720d0c329066d02e605c83370e223fcc19440b9852605b402f8173066e13f42598feb1132068408c833105f61b943128813058a14242c280b886634f5c59241a1832a033c198417381121c240d0866d0f220cdc2d08521010e43040b94521897a15045938521113a224c5c090fe83431c2419b86010b560a840d0460182e6064c0b645ab811216840b98709066e1e345938c2d010e0a3c17b933c8b4305cc3848181034202240cd81950e1219b43c880d90cda4aaa0b9c0890e120cdc19681af03261e4431c85a105423fdc55c8e0d02f605cc77345a181121c240c987911a4a0cdc2a08ee7164e4bd422d4331817e16820d0c089066e064c3c88b230b5630b439a8331183654c40d082168b57064c19b84bd02da43fc10b86c305da4c9418f89c48b4337e421344e788fe0a4c19b84e70b422aec61082e7025a1d7c03985a58bba0be40e686708b430cdc14984e708fe0cb437f831f0b4a16849d345a5964e400455c45a1a8f212cc558432d8656501c19585ab0ac213e4151859d059a0cb2273c11905f6548c23f84e7165230d4610831d275e14047f584ef1136421c134828f039a17ba273d52308fe0ca47f58899209e432c229d1c7257a2c9a194c6ab163d0a4e0c9930105e9064e0c98709089e10a2067c195132e415406782c88327139c14981930e1210a4195828f04d20ca2149c089066e1c2461a8a070f1a10a418f82e925b20cec142832b04d215bc149832908a61682273c709030210a6044842905ea0cdc2d284e7035e150459385e30a822c9c25e86c32a1223dc8748feb23222c7a273c541164e05ec0aa84e68b4b10a417a93d9066d139e0bd8179008a500c69682b30bc510a617a83371652021c0bc81010852056451d4429810e233444e91091a1e430455d42f5866e30cc2148b250cc2109c9938a011fd6233460e82f5180d10a650081a909a60a4a19bc089177e0cdc5908429089e309a226c31f05ce04b4226442981122efc19b8b2106563fcc5598c2907de0a7c2b043efa38e0b9c096862c87670584127433798520ecc5598337184a0fbc93381c6866f0ecc5598c29066e309c23f81b718310cde044818102820cdc0d781552602088c22d82871d6e10661208624876716fc1d98c2507df04bc0aa8c048767046408885bf13f24b541a4c0b70851))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa20dc28f16dd0fc626b800c861716ec18840df89b20bec8d580df0dd21554279830a83af075c269808e85970b2c1ae8676868f3adc7718edf1d5a0fc474f41b39a6a1fba018c2450a9a156404781b30a8a0a442fb85f90a3617940bc80fb0692001466a84fb00623f5c404905d1936186468341b3811e091428485550ab215340558607068e06cc288821108f106ce12280b7080215342ac8555011e0d1c2fc85f7193e106c284851b0bca13ec6ad8469006232541a485e71fae3354404905d0366115c2948d410362186465341b3838618640d9441b82aa0912042c41b001901fe042807e880b3d341d58f508143028420245958c064a821e9c3d30019115649f800c855300ec154436b849e16042f7429b8b2a4eb20e7d0b503610426047836b0eb213ea07ac7c90a2203d49ff8551006a05e40bd874300be03ec15990090a120904121917f08ce0aac14d40f5806a05e40bd810901ea15441599009277611540e7874300be09a401085510cd2098424082a50515115601a817902f6017c2ff861b201208ec12082431a5a03ec1a48cd505564c3a07ac17b02f20424509874300be144427d80f5093a119c22a861b087a4024334828a8213284c022874300be242407d82b32012090412183c908aa042407a461b8c3605e20d5cfeb113620f494a810103550aee13482ba8c4743fc804819d03fd06ae4d983650d8606aa1b0c59d006a0d82304d287001918060aa84ad049d17ee09c83488bdf093c76182448bdb51f40064083810600320bbc12102ed0e5e1cb800c8baf472c00644cf899e0032168d285001900f613481cd007a0a3c047408981120b422ddc0890b75042e044810a8b9b022432d4565811215922afc0890abd10be044842e8b570224a7142df81120b7a2d0c0890bf50b5e04482d683d302240f441e5811207920a1c089028515be0448e6c8a9f02247e9437581120dd229fc0891c9d14c60448c9c858f0224163452f8112316a1c9c0890725149e044896a8a4302244b344fd81122732273c08912d1138604489de899702244ea41af811206ba255c0891259126e044892a892302245ea446d81122f2222dc0891615114e0448bd0889b02245e7444981122f32220c089139110e60448bdc886b02245eb443181122f6a214c08917c1109e0448a9e883f022458643ff81122f621f5c08917d50f8e0448aa087af02245f143b781122f9a1d6c08913a10df60448792869b02245ef433781122fda198c08917e10ca60448be8862302245fd430381122f4a17ac08915390ab60448aa885270224551424d81122aaa112c0890f190846044878e83ff02243c841e3811227a20e3c08917fd07060448b14837f022458841b981122c3a0d0c089162d06560448b1883230224539415781122ff209fc08917e903fe0448bee81af02245f240d181122fe2046c08917e501ae36f8288807b01ac224803d0d1e19fc999853104d21a4c1228175033a035c95b852b24d6126c0c8834905460702035c449007a1a3c33f933301a2035c0dc8243008319040be403d837e1a5c01e81cd034100f601e869700820274027806b0a4e05e406b864080d7112401e80110f921a04046843509ea1a5c121804f008208ec26985110a5a05d407f854f0d6e12bc035813f01fa0a4207fc24307d60d1a046c03d0d2e090c0278041073a0d1c218849d092e112428884fb0a5a05d420f4041889200f4a3e86810d2e10ec21c81cf073e0e7427c804f095212ac24b824309a613cc3c08347044a05d41a4853f0fb60ae414180fe807b1124020803d032a1a040ab87c90119055e02081950d02134c279856f0892055c121916f12be557c32284f902ea239c0e38283061d071e34b8cc3055a24220cac195008301040dfc28f0c11010626984490ade1a5c34080bb037e01043e4808d22de257caaf806307d2049c0be408d811a4bb41cf843a837f1a5c0d0c269048906561208608800b0224002419387a200320c8c54b037206fa045c08b001906168e0800c829f02240a74173a5e20032011c43f0562008a05ac1cd042901be0d382450b0a18ea006c0b500de00346178185028205cc0c88781042105ce0b9856f0a2e0034594812f181506460068c32830b003405a87c9157502d605a817300de003461784e7085105ce037800d016a30bc008819309ce30ca0b8c24d016e05fa084c40106d501d61a68fe080df003405a8109066e1f2455d82e7025a05cc18e828700ea0404299817d02f2302c055806f025e30846198503270e30d4309833b1ba651a44204075816a003408483370f922aec0b9831d025a0b9c5078a0b050e0cec1888dd3107e210c03c807502de05c45db904f22121e6c0b0826918664bbc8f6880909a2037425c909f18423aac1128e2882e7003405a8109066e1f2455d82e7141a2ca411c819f01560ffc05980b70636024c14380bf22f203a2084c00d02122aec08c8089001a042455d80b5050e19b428b817316520c742488def05ca30cc26c804708fe07340638185186a1e3c61086db0a0223f42e693af11360f5c277908702c217ba0b9c00d2a6206540cd853318421d8c05f817f09661962084c089001a02d4143866d0a2e0b9c096849109c22ca4080853308b605847ac844f0f1d032e0b0945e817302240d7817a801b032c860898f02122ac40068a750172) (q (ReplayFast.packedGroup 6 0x8922d2c2e1002914b6267852c8b3f09a4047456d8ada162635380148ad30b7c00a42d188a20b422aac399070600322a0c1611d7d14fe0a081ae8a6714148f4443380860e02034c6cd08be1bec7fa8e3b0f4e23b403988cb06c6193c1c4838e8033145c0409419114a1f1c0348063003201cc002811901e213d40be80ab01da0a1414380b1002a14cca62843289ab046c0be4135826a17ea264d0850be641fa1f7c01505be0fba25bc1af02f10f0e2d783c2895f169400a44ad872e10ec226c6650029111e2c3838488870544257443380e602ac1a4808101e25064a2188a51b3a364c3e3915c8863055400344059086211488487c30292185407643ef86f20f961cb839887ab0a3c00a43cf85ce195a1e6c39708750f2e23c83c781ae0e5c0064015865a00521e1c36303250f060068869071d0efe244832b280d0b361f282cc85ff0e5c21b416b85fe05aa0fec4b503f90ef62358568874f06f425b41d383a6071a10cc0350431053e0a78224874313fc37540e38a06038a1ced06709210e6e0ce85c086ff0e841bf438587420e121c0c3a1070100361ea800c87330f34006438f879e00321bcc44700190cde1df800c866b0f0400642e18bbe003216fc5db001909ce2e7800c84470de400642178bb20032105c5cb001907de2ea800c83d70f1c006416d879600320b2c3bd001905661e1800c810302040064153899200320a8c39b0019040e1cc800c81af135400640d180f6291a03ec03700f9031eab0816480470acc18740158c66008c28b801516ae314473580d100e6073401187c9042e01ec00682f90bc2040a00ac0c7002a035c28280230f92085c17384b9063e06dc8e383ef2a5e243414f8b53039a171c17c8c02802b008c3e482170a2e034403d800d00e600545aa8c4f025e322c17c85e1039a040e0b0821481a3031c01187c9042e0b9c06380230f92085c06b84b9002a03440818b55238e04b44d84103897204aca9240d1818e008c06882850f92085c06b84b9002a323c5ab8c510a0a04ac0a881cd0faa1f5c827883d04d205647f840d1818e008c3e4821701ae12e408180d116ad040e06380230f92085c00a82e11a962d52068c12b063a2ea2063c0d1002a0cdc39a84330206031c2c580bf0192406421840c78206034421980d70046145c00a85ab066e178439a80c700e651f48108430818f1f2410b84b908d6178409593290b164424064814b08620404063895e8207008c00687c901ae005419b8505042e10cc09581030a7e0994080844d01a204fe88192c109da219c0fb410381a2005419b87350866008c3e4821701ae12e42c58247017e03241c48d7f0861035e08180d70046145c00a847f02a616aa081c023002a040c09f8c7718ea05b4960886682db1f2410b8735103a0a1413485bf039a0554881819703e605662768592827f008c00a813f02a711fc09292e9013234da09fc153002a008c3e4813f042e11fc7ba937925d2547c04c83630d8602ac49f896318c641346268c8b0fca0f6c28394ac82a70054011847f098e145c04c8c8d256e04bca889066827f131c3e482170a2e0c8423f8099191a0bb4097906720164fdc006862918c9040e5a1847f002a2d5401187c916ae2d4c10b86f901324adc26381251eea4de4a7f92e924be0d8c8f986c301562cbc49f90070a0e2ce48d188ee81eb06bc4c7402381ea008c1118103027e2d5c2a08b52827f088c15082971919040e0118223086603449ec813e81eb008c00a82232926322a011c223004603d45ab801516aa11fc5a190e11fd503d61118015042209a41c781a902b207340b080310c7502c66cc8d8b066a36a2011c0d10446005419b847f01ae433c219401582da1d0c00a8023042e03d444c80b10206145c0b081cd0c0216aa081c77702a503d696080d081633f841114077873a499200ac02300ee05b410b80b1063a0b9c134801504461ddc646812f176e419c19d8155095a0a140d3401585ce0c7409584bf1a12040c00a40b182da01dc01180b104461ddc2028272816305b410b9001004501de87f816d00ee145c0d7817901ea01dc28b816d035e02c410b802302561b0c0808797117e3b74706824304823a8c68188d71a8503d603b851702da02e2058c1af0b1101de011816d042e088c07a82df0dca3234639832100ee313428180b1127e318c82683db0fca20f40e6816103d502c610b8b8b001901de0aa900b095a01dc05840f58d861c244b1812f0a5e055480584ad01624ba403bc59d253d008e03b80230c8e2d5c5a986f9086605b410b82ed025a0c7c3b8890f228a154203bc43302da085c5ab82df168601dc9c3822280472d5c219816d042e0b7c5a1807704460c7c0968b530df20bb44bd8bb70aa209a419d829f00460a8c142844301ea0e9c415915102ea0d242bf88ed19aa14d4105800c861f09a4187454d8756385228dc4f9014e0c32279ca870019135e24e94ee88f31784006445188a200321acc28f039a0d6403f40e18c0e0382225c44b00190e0e0218479070647f43a1860c88f311e4021928720fe1bbc804447988ba4a1c97b4405842e0b9c175813e87a30f4400684051be511a6334859e87573efc1d58fb0888b11140064227844e00c2199c5dd051e55a413481a9039a075c2798cc30595099626187a508e503ae06488f90c52099443d83330f8e) (ReplayFast.packedGroup 6 0x662012c06b009604240e68227080200b40dd802502aa0bc4a08838302a615b4398823b04fa335406d803d01e900960168043039a10040258109044e02ec0c5802500ca5044003809480cb02ec0e6824f0096042430084f100ee4adc0868064837700b408d817d00960424178808a805b01ac0164165809607341278165048900b60258109039a089c1078269011e091401682f102a60b848ad873082cb08ec135864c827303f42d1828280d70734025806b0092010c12282670c9901ae035817d039a10040dd81dd0c8101ae025806b024705d4001406b809604240aa907f039a06ec113906b03be01aa084c5830afa15b2044c2610271013e044831f03a5012e0d48123009e0424025844b184605f2091c04f02120594084804b009e112c0bf84510a22048c77741658a521c92084c04b009e112c0bf844508a214440b281cd192a08ec12080b3051204249f9417f8b06118c64a817e851f41ac0be4289992a05d420590f10eb6356a084c4630212356a138c11b2a6a072e09a817c81bb396c6f580dd1c4d02e62fa920480ef135405c407180e206ba027c26900960cdc19a81cd058e01dc05084570a2610ac3348161009e023c0938583054e0c1a050c28f0141049e0478c9504890286341808e80ef058403b94c704fa0734122808f192a160c113804b066e0cd40b2840129ca077c09382890dbe43c203bc1cd048a023c64a858300ee0b1c0258337066a05940508271041d0286122809d011e089c13d873900da049c8788cc51e963ea47d68cbf1e0501de18d81cd058e072c0b0808f048a160c34182d9192a0c1c05084571a9a01dc28982a7859e31520e5c31b280e14dc2b081cd058e012c0b28627061a13dc3a28161011e091413f827b1dde012415380fd03950c1e2c18340859b13e401042c782aa1034030417f88c64dd40be412390c605f2025c307069e0d9c02581cd05be0dfc269824e80970d9c166834f28860c1c0e6804b227e048c02480b319fe0bc42a584d3011e106c0bf80d9064e05d48788d33092e0b1c91e94c482ff44fc07a412386ce0b341a79443060e073412785830d2a001c021804d069605fc06c81ae80970d9c1a78307039a161c23b82f1000e012c2cd83b902461a541a58267041d0d9e1478306869f0c1c0e6828f069d0c1e16681cd01e6055420683b283cf05ec0be81e7035d0b36166858305e21034003804d02f90bc60248430859b058416642df809205541c042cd839a0d3c1278049000e0e042c39378845b1bc422340e187b6407c07083f681ef09cc07b419986ce18bc00a409582a2020c0ee8094831704540be418586f2005209ec3b109060ed2086c35d013102a62288014814f043405381bd027a08b2053c0a7021a04f4a0382f123661902053c199030a029c086813d0316501c28d80a90081062e0c5817a830b029ca0282f0814f04342508199014e145427d830703090666086813d280e0b34320415d85be0de41e341218a9a064a086c1210332501c315407182ba056c164807102190d1e081827307a502d617b808b01690b463bd82d0827705840e682270b2e1b6c09d82d319850bbe1ed83f711be20f41c488d127a60032136c4cf072e0f0212dc03d00290616195856082c711440c9414f8a560da4267413984da023a086c139088503de081800c813719bc3528014812f115c0014095801a064c10781532109000e0018ee680671f140744003806609a4001831b0c4e14c41084003812a3adc767800304c23b8a001c1cd1d3e000c76a826903621fbc756802904b23a9204ac033012a026c91980970421026e04a80330132025e0e68e9f00063b542bb803b1d8e1d249fd409580660a1c00a4033839a3a7c0018ed50aee09a4756866d051e3adc047816303621fbc44a80331dbe3b9c3408ee3068e17c42c780f70e12053c3294033839a09a4147808f0d1e3b9a016c08f08260912001c00302aa00b440687b700060fb40e68e9f04d23ab404b8e20805b000c1348ead005a104c3d08e20805b025477040038006073474f94111bbe00b40198ee10ae23f543f79073012b09a44118eac8067000c2be81cd04d200cc34982450092001c1704033800650446ef82691d5a00cc1208e2101ba394c12d8ea50d62098c7714033800650446ef8269039a3a7c76382450c32012464a87f523e2191441b8ee706fa1d2418b400384d2073474f8edf0ad6000c75b808f048a32542c184130092001c65f81c51dce3b8c3fa8681284a23941c1804f0309000e0e68e9f1dbe15ac1348ead1d8e0a3c00180611c42160c04a803301363f543f787f520e620dc08641859dce054c23581cd1d3e3b7c2b587490a121d742aa8ee502061b543578288821b088418b85e50e9218ea04dc1cd04d23b7c1478015013610fc0c282111dcd000e76f828f002a026c13481cd1dce000c21f81850421000e14782411dc23b7c086804920fe19147738269039a3a7c7568ec700061d241084003862e20d4418905d20e6000c40f410d84d2073474f8ead1d8e161c772874b062e20d4418905d20e60bbc001c0031959026e0e68e9f0ad63b1c2de809b009209047708155000e0e042c3846b1dca1d2c36b9094813709a40e68e9f1d5a0184710858328561fd43e7810d07da026a086c1cd1d3e00cc003837f009a010c2358e7d1bbe01ec08645ab8e86))) (q (ReplayFast.packedGroup 6 0x1b6134806909ce0f54008802109f201b422681e704fe02dc08883c880db18cc010873304d201a40ca845b07aa107c23d864700d9015e319845b09fe015c032841f0c8e0f6c14a9225032a1dac3b8873306360082034c01101aa01a4054cd47227e161c084406981aa01a405488cd1136171c44c92c102ae0fac3e681ab038d035605488cd114a1f1c1f880d500ae06141cb8003095a0e3c05f807302b6472206ac06901520a5c06a406d84f609fc03680db023221fa06ac3f1119a22648c48011085e10a400180c9245e012c1c4808b0b4a0f4a034c0a9119a226413483d509b2124c96080d50ad201a406f842901920ddc4f383a10c8e0c6c107827b04fe34ac0d340d5892613644668899231209a41ea88f90852015c1158d4707d626cc36182fb03ae077415f40a98c660a5c248406980ae0fba00ac1ff0029015e2268064802b00440d78057044a07340018ea300963b7413481b11d6200543f78d351de5015e00881af033a383400885ab06fe008c0bc40118c66145c00887c9015209ac02b81e504aa0c1202bc6330452145c03480d501c204bc1b9839d05a2015c18140e181aa02a413580e100ae0df418840e18c660354054826b0022145c03482290a5e07a464880eb05a10356034822901c20f6c28380e307aa0c744f3886701a9038e054826b0a2e01a411480e1025e032426e815681c318cc054826b00d208a406484dd0a5d01a631980a904d60044034845b01c62cc2034c0a904d6004403481c1098a058c2958211034203840ca4163845202a41358011099e131c0fe40e180d2058c0708011015209ac123ce3b0381058e3a480a904d600449d9837481c301a400880a904d6070411487350df20f6c039807b099e169400681630712096c894406984520f6c054801100ae091c16884cf16ba141c03480730b4a0f54006816307120d8c0e680e110ce4624210825b8c8e0192034c0570022091c1688b5d099e02a41358b5b05da08a4285825b00d22d2212dc057002202a41358b5b276638ea123c0a904d6004402b822900f60b5a114c01104b608a4123841e845302a4135825b045210e402b8c68845318cc12d8517025e11b4071c057073902a6071825b015208a4008824780ae2cfa114c1ff01c6015c0548517045204bc12d8c68845318cc05480e300ae096c61c40a98c66038c02b801104522cd411480e300ae1f240088a85015201ec07182470452015c00882d796b60bb40968e3b07521b0c1b183651af62d22123c22901c6015c05487c900222a1403d82e7025a0ea41b2847f169108a6054838b01c60324114813110f61fb497742298c66038c02b80a90f922b24173862881c718cc05487c90022096c071845b08da0bd41c584c3048e1242071c0a90f92004412d851701c6107c213812f025610e42148229086a140c1b2826502020c3409f834c8453096c07185170022107c097847f0871038e05487c900220b5c47c8191098601ec07181fd0736219421840e38c6602a416b88f900220f543e4819100f608a423f81b901c60d946fa85391e9d0e6e00880a905ae23e43d687c9032201ec1cd4431a262494a1cdc6b503810b5e05487c910f61f1c16b843107360932218c87710be02a41c587c900220644261807b070e494c89881b8873701ecab8861526250b5e43d87ed0f9200441be82d709de1cd415694d303410b5e43c89110dfe21dc42f80a907161f24008876d217a0b5c1c381b90667012c7ba421581c6549a0ffc2f9066507760ee81fe816b0f542d280b483fb18cc22d81b90a060d940fe84710d860e6c1ba40078c6601241c080070b0e2092106c215041a019caa6441d883a06fa215c63318a6021c59943a1913620f444c91890a3248bc32383890b120e64303836307411076319841d08910fbe06b83ee883b04bc07f42cb84760b2a20dc20f0a5206ea209c26300c910360c781ae881714440de42cb84de19320ffc1ff0595101e19580a6831f063c05343b3839a0eca12bc25700c91006267839887db11e41e3c15107a5006e336801a814319b4321403d8cda00f200ac0a100290436336810c81e719b407940278cda009a0aec15d00290ee63368456812f19b404b435986b200521dac66d2811058e0b1801485a30b4400a436b8cda0daa06fc0df00290cce1998014876319b42f7406f8cda01ba0ebc1d700290e6e1cd8014870b19b4342405780ae0052008c01100290dfe2f18014845708ac00a419d833a00521beca1300290de63368d5a86d3166400a43678cda12521a7c65f00290d063368530866b19b43e843278cda53c2186d30100290c1e3368d4e85c319b420342d98cda3bba163c66d0a8d0a9e33694c0851319b4a66426ba4d60052114c781002908463bd8014841f1a5400a41ff8b9200520efc66d0cd507762e88014813319b404c41bd8cda08420ddc66d03fd03c617c813a8037006c08680f083330804103824e8027006c009954c8317073417b929882cb133c1c7415981e255320aad40705320c32084c2f100ed02560d7800280d73c2c78e8e71100e3cba032c161004900f61c185ee805b131c26681ae804b01ac2b9832b00d600940e681270452012c0848227005a0594024815520fd00b60e68127037a012c0848043283e0e1483f856d083a05640aa860109e200b4288852b021a03c4020402d8422) (q (ReplayFast.packedGroup 6 0x3cdc2948f3883db111413640d584fe03540fb820b03d909fe13f83d2852b160c170839d02e509fe37287268313133c222818881c71114071427d9e760ebc7a041bb8772012c1cb808483130e5c27840c3872e0ee202cc6fb1086224c1cd883f22a2030c88488410b8e20f409684c5145210148d48ff505ba286c03c833d069e1acc4108059067d03ae03a88cd113e235427f8517050e04742468339062e383487f88310c0e41cc0f3860504d242ac791407584fa01d4075844f08b60a5c18f84ef04d503ae13f84ef063e06ea03ac29503760a5413e8287052e0c7c07580752a46062214ac27d089e148c18d828700ea0a5414b804703390a56023818484fb0a5413e844f04b609ec1e782a1050e265402382b0879f0a1c1e7825b15ca09ea1e7c20f050e105415883cf091b0c6c2914295852a0a1c28d845b0f920efc0c2848d04d5146e14a9387077e03aa14ac7c9050e102c28d831d050e0b9c5828995067606ec41f926913ce111414a451b88164e1c0c4440b88b62b944ca82548023102c008401b80360042050c0a1002104a60948010807b0044319803c82ff18cc0bf428f8c660a3a28cc61f0021043608680108a1718cc95a42ef85de004227bd14d002103ce31980f30021009e0088633004d0ee600886330771025e0088633012d0e063198380886718cc21944f18c6615521dac3b500210f0631983c0870718cc1c1426d8c6609b21b5c0110c660daa1d8c0110c660ec2037c63300de0042277cdef00211356470801089a718cc29d44cd8c9600421c2c0110c660e121a8c351002113262e98010896318cc93e44af8c661592256c6330abd0c961928010894718fc00844a18b220042052c0a50021125631986d0892318cc2d044878c661da2182c6330609120e2e28010828b05140084481976600420f9c63303e50c26319830884ef09dc00841e98c6607a20f2c63303c911ee319856f002111de319917e86f30044319837888db198c00841a38346004219cc33900210d9e008863306cd11ae8bd801086830d04008445d8c66117222dc6330a5d060e0c18010866b0044319833485fb0bf400843918722004222bc4870021114e966801088a33aa4008444d972e0042225c633184511263199550830f061c00844478f0a0042193c633064e0042212c4250021110ea40801086db0db40084441a8d60042183c0110c660c1a201c403002110fe319859a85c30b8400842d98c660b6400842c78c660b1c00844358c662642153c633054e0042124c0110c660922144c63305120042218cf7d002110aea18801088435084008401f8c66007a1f7d43700210f56923801087534bcc00843a18c6650421cec0110c66514a1cdd12b00210dfe319937486fb24c40084377948600421b9d15700210da6319879686b3192400843558ce600421a7c5b700210cf62d88010850f0a1c008430d8ca20042181c61100210c06305801085eb19d400842e38c1e004216bc61300210b46319902900210b163198b34858318cc24842b18c662b02150c633188d0a563198c38850318cc236427f8c66314a13ec633189109ee3198c4a832f18cc0cb42798c66116a135c6331661096e3198b2c84ab18cc562422b8c6624e2114c63308a508463198448841f18cc50b41ff8c6611020fec6331579077e0ef801083cf19e400841dd8b6600420ecc5bd0021075e2dc8010837b18cc18141bb8c66315a0d5c63305e906763198ac8831318cc56341858c6629da0b1c67b0021026604c801082bb06f4008411d8376004208ac633144d042633e801081d718cc59940e380e601ec1e540e185d2169a06fc1750b7d035698286d904160cf205ac15308f902a6080813a80db04540ba863c80d304042f580a68033128c00c4057889e06ba021c32d035d00660e6820c80230cb4008401587e204647024011802a00640ff804300221d2405a80a905ee073420881a88087010c1868056808718cc08881190022295c36892d5095e0d241ac4019802a18cc034806d00320a5c297830d18ad0066036806900860a5c00c847f232215744c74019852e046400c827901bd01b602180690542035414b806d0032037e466889b0b8e038463d40d58c660a5c00c852e80d301a4021801987aa0444249811904d2075c0be8349026a0f5417d849309b2046490f8cd506aa0062034c0d500d244fc26686df29fe351c18d9407069e0192034c0d500d2010c18f8633097a1d8c28e889b0b8e18cc59a80e11691035603480d501be015c31984bd0ec6147444d85c716662d1c070c2f7096202d206fc0111a8e42fc03b919106c610ac05588cd113620f47f295330ab9035603480430232105c08e406d8022351c26694ff021202d2034cb5b0c66010c59888cd1132432c034806d238e2d62036c19d1c1901a6008822500af0044311836905621542021c01100ae06fc20e854f00860044046830d066249c448689130fd611fc1eb890f1052171c37f813302320bec03486c305820a7c17181d9031202fc06483ff07aa1134140830104f901a63198011011a0c34198844916be0fbc66983fe808718cc008808d061a0cc4938890d12261fac23f83d70b8e04cc224908502320bec26482c500861b0c5af818902ba03241ff405780d2015c6a381b91fd6226486583d504d20654036831b24e206840ce84810aa1) (ReplayFast.packedGroup 6 0x176861803900d20dec01c806901a2038c12d805d054211fc0cb81b704f5038e068800301f20ee2068c06901a21cd401c828710390346071803902f20404034828701a2065c25c82c505ce46948f640e381c6134401c80690006012c0bd80b7050e05e401a80a7063604cc08a864101262c1403183ec826700e41438d4b00d1038e19680d1007201a40bc8101050e07cc0cb874908b602641b9909d026e3b3413584cf1de204ac03d874b077503462638645010b012c6df406980d205e40718101218200e4042818501a20ac4034819d0a0a117c2869233050e0e440bd81fd0156111409993290dfe4b0425a885711021ef41d28472810b430406882b1006a08ac11c801d016e1212034c0d121820ac43a48255010a01a40cb809927e501a600e806908b5034686080390a02147c44c90cb238e0672042c039030a017412a40398072034413c819f003a04040ff84e906360b0428687c9035604b437f92710286243448782eb0b8e44244c78229222a065c0f9847908be12e4239885702960d8c1c480730109050e01c80d104f2007408081ff09d20c6c3a4819f06820b043e481ab025a49c44879109279a44e40a4814d0452133c03984b9032e11e4109804b078d03460a189130fd603420a1d11b0581034616080390f9206ac3a4873501a2050c095890f1222442443c81f908820a0423f859d032e18c40f641438f9206ac160822901321be422b84cf0a561114140830d08a6109489d91b681a30b0401c873501a1038e23f819681a30b943e481ab030207fc17592c10b1608a43ea84af08fe065c25c80a90256052c88a80e28073084401c81ff08fe065c7f5889b0b8e034436182f9015229b2068c211007211fc0cb8feb1136171c259850105f2165c08084750286034439441438e920572068c119035611fc0cb8feb113a442442f85af01a211e201cc2110a0208a49f6889d007206ac0a192cb032d050e1148145016b054ca9f4039807254c4052c4ad217d00e608c8749044a02940c58038814b0844280822927da226c2e384bd032e1b342388363023222743a4822505ca02941be80f302ce0eaa052c11907e213cc70284908073029411482f904220294114847f032e3fac44d85c7096614047b48f7b1eee0b8c3a580f308e211d401c884f06dd029610885010e924fb444e80a5032e04941bb815326b6001405a8f76814b14040fa407f817242641684015814a07c400a8749044a01fc0a182d71ef60a1c79e823f05124ba42088ae31a96321a0a1c74903e201fc11282d71ef636646cd81430af20cd20a1c74903e201fc1128f7900fe07c43a48225002a0b5c7bd81cd1dfa0d3c0e287f9112e1fdc85681d9067a0a1c7bb8f3d00960a247b892e900760a9c13f8f7e80ff02940a181bb15c602940888a5303e201fc0f3c1cd0b7e0584987834880ff294c03f80b30b7d06ee173801482870ba400ac0a50e92089416b841d0a2a005409281e7016a06ec7e14015814a03fc1eb8451083a07c400a80a501fe1d2411281f104ce050c118426785ae050c7bd4231883a14543a482251eee012c15c80ff0e9208941eb82a70d9a3dfa052c0a503e21d24112823104ce0b5c3a494f304ea34a476280031de2012c14e82b7057306ec0ea42b785d60f8a14ed0bf054e3bd408c816684eb141c9f6889b05ae367a133c231014a0a5c0ab4231814a141c16b88cd1132226c827883d1fe213b41fe8205815616fa052c32d0a0e08149f6889d1126226c8438899219612f41189509040a12f428393ed1132432c44d9087113a224c3a4822503e208c416b8287094216bc05286470d86128caa78f7b1eee10c40d7804b03aa08fc20842318a0e1484293819504ee120c84042058a0e0cb40e0851f113243645ad41f18e92069c3a4832d044a0b5c20e81f1040a07041db8feb1132432c88d8156840b0b94283820503724fb444c90cb22360faa102c50703eb4fb444e88930df63b4a0f8c749000a079e09280b5086a3f0a0d3c15d05ae0bdc1968287035e04dc7784011802205ec134852900de069c6c087ca83ab43ac6bd80f302a5039e3a78e868137160c1ce8064800b026c102809b0af60be415c82b7000a089407386df03aa089c19341d5811e02d414e851881cf0be415381a8800b0adc1b58005013615ec17c80e729ba0a9c66e86f5076a082423386b903aa07b423b40e7856e001404d857b05f21b7c49b81bb011e0a74012409b81360adc0b0836a81370be40f382b705ee058404d8581044e0b4204dc0b3016e0894047809b01ce0e9c0d740e7844a039a05ac0f3009602d20f3c2f90a2206a40ddc581054e118c19a412181460482073cef11d7e0bd477540a381e606ea04ec58105a100a604786071e463be405580731eb2012c7a781b10fde41cc0148e5f1b9a0d5c0f340299df23d640258f4f03621fbc8398f2304ea023c3038f231df202ac0398f13100e039c04e87c724a2236c3f7802903cd02760558f5b07423d3c0398ef903ea042478988d903e208c2017cef9088a133c01780a321b6036c133826f00c63c4c7af8df505aa1ff43f88dcb1eb60cdc0d88f4e805f02fc04782450c0e02ac0178109006700cc46c402f899e111412282dd009602746c58d8d0b5e0f4c25490db005d09d613a90ab1ebd0b7604e806321b6036a13fc3710d9a170a136c2871d66)))) (q (q (ReplayFast.packedGroup 6 0x2640048039033e027c052845d014614ac7d88365099d028e00b80d10072067c01280090132027c052850308ba0a9c05185630b0a11141b28f8b1f723c1c1ba935f02560994080813e81a3002401c80250132027c22e82a7033e029418380a1019a10e418680df05e5033600b80250072067c06840a3802e009401c819f0146111406680d187260684236841e819b009416383070072067c0e08439030e0c6c10140a3802e009416885f90bee002401c8099013e11740cf80a50a220d946dd84fa813f0b1c26392b7246e10fc04f81d48013005c0128039033e002403d80a30132053c070852500960d9406640a38072002403d8dd5002e134401c800900f60094288852b1972012c05182d71c320cd4065c2f92131028e00b8cb91c160d941948d3103aa1b9c0ba83350745002600480d101461114065843901c70c8c0c340cb814600e4294804b099e009423c83d30e4e001411740a3804a053c04c80a301ea009401c8009033e032a051c017004a053c04c84cf0012141c23c82f9032600341b184a90e5a0da409f400981a2009401c819f034211ec0e0873509a2002405180e3083e03d623c85ec81c7005c283830d05de0f0c1a840a38a521114051841e8013067c23d81a1098601ec00b819f08fe06e41b285330d86038400481c91c1e381c22582c281c314a40258e0a81a3005c0128039033e1c241c980990342053c23685250096107c2228451019b36fc05240258072067c38880cd01a2139c070807300f6053c26780f701c607340b08227004a0e5409381df04de0b2c91e82fe81c700e4070807b099e01cc9c3819f01a207040668711014a117c286838f03260e242d791da81c3034401c819f270e1c4405281c1019a1d240e18383040a03843fa883706323e1c719817501c63a32070c1cd01c205d407a8f051d2a041445b40f5839a06c473f80e388de38ea070ce25036238e2068c017019a00e43a493870e22067c05280d5099e14aca7980d1031203842ce81ec81c3005c0e68273007253cc27080830412081c0d6839507c1035600b812b0a0601ec1b28265020a070c21981cd1f0e335c78240cd802e4e1c01c819f0e22029428187490a52012c06694f3025603442228365077a09940828319039a20d490e8f06819b033401c8529033e139c0e68161044e0d0c1af84df0ecd033602580390a4a14a49c3819f0e22029406681c10df203841a3807b01a9038601c852900e647349c38039033e091a06ac01707de100c22b81010d860b9421640cd802e012c01c8529270e067c38880a50e9253cc068844500f60d941de81610cd20c647a78fb7039a20d41aa8f0720ba4254310406980e601ec06a403980720cac9bd80a7280e03340b84039802e00e40a080690e12026407080150b99038600b839327e642740d081b908a2133a034c06901c2038c20f817b01564b0400b850710ce13dc276910281c7005c39a850707b61204433858d09ed038601c81a101970d3402781868147005c39a850705ae035c1ed8351090216bc43388ff07ee1d341b186c30e4e0f4a034c0690382028c23f81b88147005c01c81a10e6a028c0a08093019611ec0d2885d121a05dc1c3954d0916018c92492d70636191c28740cb802e00e40d087350146024c03d84e708f611fc0dc8365034a21744868387027a122c2d7924905f20c6c0b081d08147005c0d0850708f606fc25f93e51136421c3a680170d8606fc0ae81a10a0e000c0258edd1b2a06e41b2846f014601cc0b6908f1fb501a600b803900d2024c1cb815d0196038416b8ef105f2057403f80bf09b903860a085cc8197005c00a83108147000c23c80a280eb03cc0014069825605e408092c3222900e60bd801700ea00e403480cb0126034437c8393083e0c343a18523061e0c6c14f812d05d6443c3b840d1838210e424681868197005c388803900d201d4052850300f60d9406581c10256430c13240cb802e430c1f740a5802e0edc1c981b880eb005c03480390e2200740808075012601ec05283ef075a08da052c4e1046d024e222852c80eb005c034801d014e0c6c08080ab00721c4403a83b70872140c25c83db088e219c43e83fd0f3e4db203ac6f900d20074053831b00ea005c2a9855909fa077c21080bf02c2531a03ac01d022602dc01a845880d3005c01c803500d2107426580ff02f6139405b831b012602fc1b0842b07fd01a600b814100721c443e9811d09fe4f9444d883d02f602ac2528d291a4a474201cc03502f605e402f80b70c4a204c089850904820a2c66c8314802f005c0348039089e06f200bc06904f2032c0cb8075002e01a416080a5035609e40958039037a08a437c87430042154418d829f265644ba00bc03900d206f40ff8016819701a401c81bd257203d4052c03900d206f43e480cb032e54c446380a4819701a43e48ff304f201d6160806924820842034c03900e901761f883c0807300e4034805d065a096c280851f1132432c8e382c480bb01a402e81810a7e032c08c80e1022a034422d40e1819600e4143811900d2038414b82a1041e034617d813a81970604034805d09a60ac423f8501032e12cc9eb819c80d301a402e87c904d2032c11582f90b6a05d409d40cb80d2017401c828705ce0be4065406980d200e41438d4b08b501a601c805d050e067c3e4840b0309) (q (ReplayFast.packedGroup 6 0x6c477c40719876005600b8009002a0b5c3a481a702ba01d403885450a9642647e180f303ee103a03ac01700121d240ae81a7002a0cb416b8705060e3f0c77880f3035e082c16d407180ea1d240ae826900ee0554130805b002e00241dc81ad0a2603cc01280750e9205740d38015065a0b5c12f825900fe135c21e84f91de2347c0384077802e002403a874902ba069c1348015065a523c14882990042098412f805b004a0ee490284b706ba0a0c72a405b80b63f1203ac01700120a1c3a4815d034e005416b8cb301623d7484c833480db0094079801280b7002400b82871eb20b5c7e182411c7a02b411f8f0b046a3cbc32385f10442202482e81b100ca3ec2027c54304160afa011c0ab0045010e063817502d100ae46680168047005c0808175068a024a004c5bf001205d40214009802e0024011847f07d600ac0e382d703c605e40bd80350202044c0558641068a0be4022c08303cd00ae015802300124e1c046402b8056010e004802303c603c2015c0170012101c0ca8517119a22648c4802b00860ee42148003026205d40d7838900ee056c08b805c8087101c01580090a2e078c0d68397008606bc087811705920f244db40438012101c0ca802b035a0e5c0bd80170046035c080800903c613fc0ba847902d600342d4824c8057005c28b8009119a226c2e3810109c6016c1f5817500ed008e021804500da021c015804f0e8605e40119008809f005c0368517009d00ae00b806d0a2e005400481c7002e181c022806d097a4f9444d883d0a2e0054021808709fe00ac289817b0156090c1fe83d923a234546838d2508ca34842ba935e80db005c022812f0085016e28b8074808b00240ab40438012055c021804500120652022c017008a013e00a8009038d011600b802b001202340f184ff27da033c44e824d008a02d400b8009011a13fc01581e3019e09349f6889b0b8e047400a83eb0c2e0d842ce81cd0962013c039807900024fec783805b1d02051c23786fb1bd1016e0ba840d01b9013e00b8009011a00ac0f180cf049a13fc9f691971139011600b885f001201ec0a2836d07d5010e00b802b0012145c3e481e902ae078c126801d0472067c08080450126076403d907507d600d40364039878e1902015c02b001200e400e8239033e011405981e3090900e60158517001207a2015c009011a0ee40018017007213fc1dc80150012066c466889d112644240ab824d023a46a471186b51f1e0d3c01593fb039a3c2a01cc097001210ba012c0f30185004e1f8808b001900260048013218100260098009004a0ab42a8844f02f2064415990ff052e0a4c3bb81e4804b005c0048749004a064496088ff04ee126c2558038804b004c07c83bf0049004e00b8013077e00243e48191013e126c25582ad258223fc01c82768027005c009809f02ba0cb402184d901460b5c134804f0636028436182fb0e561ca437b85af099202941ac805b10163cca052c15d213213640ae824b0e56127c19a40a1802e1cd428382d70e9a0fcc47f9211037d013e021809f02ba0cb40098269097614dc66d804f05b20b44193909902be0482027c01701460b5c0ae804f01423eac025810b1a8e3ed405282970371029600b82d708de156a051c331052e0682050c01705ae141c39a874d1f56241c385810a809f005c7d38fc305ae013a009c017013e00240508013002a066c15640a18a2e0efc051409f8012113c050809f0a2e028e3e481e4813f005c05085230636113c3a1841d023a188c27f88cd013e3834011889b0c0e43e40be40a1a30e1ddc031409f802e233444c90cb09d61bfc3b6408589be1b843b240638c4a1b9402b811905f61024a4d4039802e141c26e910325820c4c06080c509da05bc433883509ee02bc3cd4025802e002415682930306109a00cc0170f3a0f52009c017002a0c2a004c0090282010c01c400d801a012c1e94009810a00240128039014200642948027013e004c17c9099039a05841d84013858e050400980b7048255341cf806300ce02e418a409f8032050401c8009014214a40138013010a1344288809f016e55341cf8063014637140ac88af05f2058438181cd05a60832051c017010a134400c8039014214a4025817508fa009416b830306520d940e68f8b26be3c1a04fc0390012006429480850332027a00cc009028200e405080a5010a134429580a90146058400c40a98e3e108c0cc40a5801205040508013010a009416380a5040e0b4c1008226814b028c0528735001205040508085004a1bfc05490cb24e21dac18d864702c209a4742865500de02dcaa640a9802e04b428386070faa23fc88a874d02021b0c2cb40a5804a00e4004819f034204ac0a080a10026021496087d501524452051c2f90109028604284d1004a14440d48479014a0284051839909520cd42c08566814b021423c81a9004a00e428885290196086c19a40a1860e0a540508064814712740bf8398813f09a40be806105760ad2042c0170012009401c819f0a22026404f80a30a4a03446e28085088a033418881c108720c3406484431f9e39d413482850bfa0b740374085802e009404c809f0072067c06880a30a4a002439180850149034600b847b05ae53cc18840a3802e027c01280990072067c2958fc3256e133c23d82d701aa029204fc017004a) (ReplayFast.packedGroup 6 0xa1c22280bf01d246643de8b4f209e4bba005c0150012008c143800b072e004c0078019012a14b42678175016e00cc4c1801b006200b48788449168e0f0410387208063006c01980190016004c04a83970802073414a806504c6094200dc009002e005400c80230066260c007800b002602542968175099e11540558397050e144c1e682ff0c8e13d41ec83e7006217b4200807306c6073407687bf107a0fe42818b4721e2088c002810d00360c241a480fd057900c600a80090026008c00c803315060254005800f0a5a05d40558397050e16bc0b188d911a61f1444980ed00e605941e5844916b21b0c1768712805b002400580130032025414385af001e02ac05f80e90f8e236c0b1864702e60f9c27c802d099e0e5c289803100ca0592018c0090af60a1c26d8209040e04e4682827c8033036400780b70012006400583cd001e0a1c0188f591ce23a5c11e824104663c2c7e18f2f006e4ab412e8f1c8063002c17f83e909f200c468f80908063002c17f801902f213d40ed839700610066091800f8012003c00c82871eb2002c01c83cd02fa0984053403981b2003a00cc00f0472002c1cb801905fe13d40be817b014e00c60c6811d0062057200cc17d031e05ea007c17d0016004c04a84cf072e0064007803b0016020a00cc0090016004c04a84cf072e0a1c2898019031200e41c7820704e6085c1008d8101760914167903f008100e600c8013012a002c0c492b900710066009800b072e000c0d78019007e01340b240198016004c00181af099e0e5c00c803b824a0f0200cc0030016004c0d784cf00320f9414a83b28033081c10082170761004e005839707e2004c045838e8027002400a801700160fc43e48397050e008c00c801301560124285805d09e201cc8ec8557169d004e00c800b072e004c01cc57d06fe05f200cc11b02fa002400a8017015644fca9887c9050e008c00c8983169e00142ab807304e10066304800b807200ec01e80b700160b7c116913e8017002400b80390232351c011803d039a3fcc3e48141050e000c0238b4106ca3a547a68f05048200dc7d788a30fea1f3c083800b0031011e00480170072351c01e81cd01561f2414384ff0a3e46642ab889b113e02fc03985c711aa011c1b283531f620bec08e4047801200e408c803b1fe60a1c01182f7008e49cc5a2843b0c8e135201ed49b007100ee01c8023007a00e4011803b0336000a01dc009002e005405587c9050e260c5a7855700e604d401d811f168d00f600b80150f9202f45a784ff0a3e227401d8b47227e351c23f86c306c60ea45ac403b802e00543e48b4f0232105c4d94039865a00540048033050e008c541899316b900ce02f855103520a94151859d08d20a2a018c0d70bae1c74278402d893a2922011c1cd006200b401181250895008e0168023048205f2016c003005a01840ba8023006201942098089059a0bfc21b82f105be125c2c390f0805b008c12b803080470054004803100060a1c0c08f411dee008c00482870b0600b411d803d1be617a41378064805b00242c182870a26049c122802d02ea08741bc875d1eb100c600a8009050e05847a08f4d039e3bda011c24f1ea605d474390b51145006600b830102ea08cc74a94d11e51005600c8269002a073403040158032008c1428269015608f401d801500a600c4019803880a7005c00c8023050a02ac01d8015047a09a416b8ea11d5e00ce0d8821f0065005600b82d7002a3ebc7da85291db100ee00b82d706c601941fd8647107a23441ea4039802e005416b8f0d0a523c22019c0170032008c14290ab269a00cc1ea4031802e005416b8f330a523cb2011c0170012005416b828728dd0066004874900620a24124822705a2158c04e83270046006400a82871e9a3bdc7a883d11eae1f2405b803b1faa014c1a087f72a9a05d485680e706e100c600c816104d21d2403785f5001200543a482870022016a011c74901350066004802300620a1c00c804b0e9209a401c817d04920a240388077036601d201cc269006205d42da4031802a133c222801900961d2401a826902f605e4124828901ca00c4193803900121d2400a817b051209240bc8269006a0a1c196806719aa03bc07d80db04da3ad47558e9d05523922033c0150e920a2411d80e519aa0d22011c0270012005c00c8015009601fc04384b506ca0a1c16b826900f2234408481d703ba023408080230d3a05ec275835b07ba14a42998f2b0d9206d44718066811b005c16b817d011a02ac61f408d802a012c3a4817d02f20a2429483c480f3005c16b883d0b8e01e43d44087802e00543e48507010e023456f826922064b04276886702c2034a046c087001201ec261812b002a1f2414385110e92167418e8ba907be0b9405f84d702c2073419a85790419021e004832d002a1f241438a7b1a962d2203fcf750029006600b800900961d2418380150c8e0e742fa85811af6021c03f828707aa1f2446c857f003214d456f4019802e002414383d511b215fc4689087119e432c00a87c9065a42dc13b801906420cbc247913914f5021e00a844503bd01fe00b80090c8e0b5c1b2828707aa234441e85c707f601e630a84e280cf005c855909f015a390a029c05300ce0a6c7884077802a3d7c2948f5480eb005403a85291e9a06c477b40759e9e))) (q (q (ReplayFast.packedGroup 5 0x5840d481e70b7e00a420d8eb4800300143e4800d000e008c01c80e3005a002c02580011eea00c2000c011000e00143e4800d004600e4071802d0016012c01e80010a52003c018804d02c23d3a007c007000a1f2400680230072038c01683330015001e002800100f6004c007804b039a070c2198161098e0d9c0ba8006801f058400b8013007a0014000800f009a30da00bc013000a1444263911102ea0de41d94013800a000c02580111eea003a008c003009600f4000804d02c23ad2007c03d0002022c019400d807a00143e48001033e0074053831b0682009c11b80790081001600080f3007a058400b400180760efc00080050026003403f800e800b003401e8001000a023401b4005801a0014039803d01c60324049828c800b0584002400d80761f240008023005a038c01c4005839a089c01d84cf000a0034193859e800b073411380010206077c032800501321c240a88385007600f428880110692007c1348299011e07dc2c08ebd032614a474e8eb51bb201d475c4011800a00ec01e8010800b073401d84cf0a56012c84e803d1bea3d3c77c802f0aee0d2c72f817500aa22842ca807d1d7a001479e403b82ba026c01d805900020ee40e6806b0446019404482571dce014c0308175000a0a3a035c3b900d6095c030850b04ba04a2035c3b904ae0184285812904c601aa04dc09b007700041dc81cd1e163ec47c781b10fea20dc01d4059800200f41dc801782ba3d6200ac01500b2005a004c01501d6002204ec215002d025e2ab8016812700540e94091864a0022046c9950011022e4c98008810f068c004408388d6005a03fc2fd001101e6582800880ef11340044075802a14f2038c593002d01be64c800880cf0e4c00b405d825e005a02dd0370011014e8258008809b0d9400b404987b6005a023c4ff002d010600a8956807f0b9c004403d850e002201dc015062d00e600a8af2806f00546354033802a31f2018c01515b900b600a8ad280470054541401b8676002200cc2e90011004e00a8b3c801f00545ae40018002002c2228161065a057400482871d7e01b40d74001865a002c19b816d088a003c00080150012005c2d7828708f2089424a84ff0a3e227c46a81090c0e0fd41c683a31dba07bc0fd81af1e363c1c0a08a328003002c222815d0012003c1438397000238bc0098e41058e0c1c19385790406097c05c4013802a09a42538e2a801f05840058445001e005c0048015169e13fc28f889d112616bc23c8b59097a1c5a007c01500120e14007800b03d605b4143844508f2089424a8461035e05d42ae813502d20b94129400f8012005c00a80ab0016) (ReplayFast.packedGroup 4 0x12ca118a7b1fd6226c41e84b3008e01bc2a8826900ae13ac25b82af00e210640bd400f808e0124186922501210026002800100121f248c88ff3168200440058b3700260e0c00781610139004e0008ff300121f248c88b410022002c59b801300121f2426c83f1169a01341c580190df61332009c7c91fe60024008800b166e25dc08c801302d20b9403b8b50802704640e540118f9200247f989770232012c07983f1001e004c09a80510021004e3e480f307e2003c7f64011823205f4059813505ee010a007c7c900123fcc4bb8119010205f40888348800b003c002800980020024000803d09b2124c01588a510921d0c010831b00360b94a4d803d015602dc0598135012e01cc0214005800a06040d78011000a00f408e8540802300042a48003000a03cc01283b9006a1b9402f874302f21894409808502260a2c30e866919b2082c2d6400f800200140c0800f129206bc04a80f30aa205e410c82ab01f60112007c00f00020604243811d2582383487f88cf0c0e181401e81091eb216bc036400f823200040318178800b00f4000851700ba1f240c080050a460c6c003800d060a061c568400d888a002a003d387000100160008551053e09a402f851700ba1f240c092b90b3a4e1c151838115b60c1402680830da62b4417281cd0016)) (q (ReplayFast.packedGroup 3 0x1ec00684cf0022003c9348777000d00460028001007a002418d801b0e860052007cb3b088e2d6a005c001000600149c3806700120c6c01e800b003620fc20289e700f600340468c68801700fc00240098a460002003c04b00d1000e003800100121b9402f80630c4a113c4098551096e0864001850905160aac0f083b901e619a41058499009d00260038001007a047402b8540800f0504002c00500120cb4542800500120cb40058a79000e2a0400c8076801700141968009150a00043a1802106360024002832d000e2a0400c803d010e29f400681d90982016a003c00700020cb4002800914fa2a140078a790016) (ReplayFast.packedGroup 1 0x2017c0018489000a00fc00180050002002c02f8009063600f400d883f080a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44322 : (runProg 6 (evenMask 217) (s44322,get4 s44322 0) p44322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h29 h40 h64 h78 h84 h87 h90 h93 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s44322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),Z4610,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1969 u40 40),Z5789,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z176,Z3710,Z176,Z176⟩,⟨(R u87 Z1199 87),Z4934,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2206 u110 110),Z5864,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2868,(R Z7201 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨(R u93 Z1503 93),(R Z5218 u22 22),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2332 45),Z6208,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7460 u64 64) u94 94),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨Z1779,(R Z5481 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2553 113),(R Z6470 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3307,(R (R Z7770 u40 40) u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4639,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R Z2017 u40 40),(R Z5806 u127 127),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2763,(R (R Z6926 u16 16) u40 40),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5015,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2234 107),Z5984,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2886,(R Z7303 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4056,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1582,Z5280,Z1582,Z1582⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6286 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3090,(R Z7572 u40 40),Z3090,Z3090⟩⟩,⟨⟨Z809,(R Z4349 u22 22),Z809,Z809⟩,⟨Z1837,(R Z5497 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6586 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3324,Z7799,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,Z4684,Z1137,Z1137⟩,⟨Z2077,Z5826,Z2077,Z2077⟩,⟨Z2784,(R Z7033 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u8 Z302 8),Z3813,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5031,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2250 43),Z6044,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2942,(R Z7358 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z565,Z4096,Z565,Z565⟩,⟨Z1661,Z5298,Z1661,Z1661⟩,⟨(R u49 Z2505 49),(R Z6346 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3139 109),(R (R Z7654 u40 40) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z883,Z4553,Z883,Z883⟩,⟨Z1876,Z5757,Z1876,Z1876⟩,⟨(R Z2651 u20 20),Z6680,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3394,(R Z7837 u40 40),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1183 87),Z4716,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5846 u127 127),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2819,(R Z7136 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z359 8),Z3842,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u27 Z1385 27),Z5047,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2301 45),Z6112,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2983,(R (R Z7384 u16 16) u40 40),Z2983,Z2983⟩⟩,⟨⟨Z609,(R Z4194 u22 22),Z609,Z609⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5465 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z6422,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7687 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u87 Z981 87),Z4580,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1918 109),(R Z5773 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2674 84),(R Z6775 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1035 84),Z4616,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1976,Z5794,Z1976,Z1976⟩,⟨Z2736,Z6867,Z2736,Z2736⟩⟩,⟨⟨(R u84 Z183 84),Z3716,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z4957 u22 22),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R u43 Z2221 43),(R Z5868 u127 127),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2872,(R Z7237 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z481 u14 14),Z3880,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),Z5268,(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3052,(R Z7475 u40 40),Z3052,Z3052⟩⟩,⟨⟨(R Z749 u16 16),(R Z4252 u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,(R Z5485 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z6488,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3311 u127 127),(R Z7778 u94 94),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R Z4648 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2022,(R Z5810 u127 127),Z2022,Z2022⟩,⟨Z2771,Z6959,Z2771,Z2771⟩⟩,⟨⟨(R Z244 u77 77),Z3767,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u90 Z1335 90),Z5019,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2238 107),(R Z6005 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2890,(R (R Z7319 u16 16) u64 64),Z2890,Z2890⟩⟩,⟨⟨Z512,(R Z4064 u22 22),Z512,Z512⟩,⟨(R u87 Z1606 87),(R Z5284 u127 127),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2481,(R (R Z6292 u16 16) u64 64),Z2481,Z2481⟩,⟨Z3100,(R Z7612 u40 40),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z816 78),(R Z4354 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1851,(R Z5501 u22 22),Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3328,(R Z7811 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,(R Z4692 u127 127),Z1144,Z1144⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨Z2789,(R Z7056 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u8 Z309 8),Z3820,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u27 Z1362 27),(R Z5035 u127 127),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2270 107),Z6064,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2952,(R (R Z7366 u16 16) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R Z586 u16 16),Z4102,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1671,(R Z5302 u127 127),Z1671,Z1671⟩,⟨(R u113 Z2509 113),Z6356,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3158,Z7663,Z3158,Z3158⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4558,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1881,Z5761,Z1881,Z1881⟩,⟨Z2659,(R Z6706 u64 64),Z2659,Z2659⟩,⟨Z3412,(R Z7845 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1187 87),(R Z4726 u127 127),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5851 u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2832 87),(R Z7157 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3849,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u27 Z1420 27),Z5051,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2308 45),Z6124,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2987 90),(R Z7388 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z615,Z4214,Z615,Z615⟩,⟨Z1746,(R Z5469 u22 22),Z1746,Z1746⟩,⟨(R u49 Z2525 49),Z6430,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3226,(R (R Z7740 u64 64) u94 94),Z3226,Z3226⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4586 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1931 109),Z5777,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2686 49),(R Z6787 u40 40),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1039 84),(R Z4620 u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1985,Z5798,Z1985,Z1985⟩,⟨Z2746,(R Z6871 u40 40),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z195 1),Z3724,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R Z4961 u22 22),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u43 Z2225 43),(R Z5872 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2878,(R (R Z7264 u64 64) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u90 Z488 90),Z3884,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5272,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3073 u64 64),(R Z7506 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z772 u77 77),(R Z4332 u22 22),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u43 Z1801 43),(R Z5489 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2577 49),Z6524,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3315 u127 127),(R Z7787 u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3598,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1122,Z4662,Z1122,Z1122⟩,⟨Z2035,Z5814,Z2035,Z2035⟩,⟨Z2775,(R Z6995 u40 40),Z2775,Z2775⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3774,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1342 90),Z5023,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2242,Z6012,Z2242,Z2242⟩,⟨(R u49 Z2898 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z530 43),Z4085,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1627,Z5289,Z1627,Z1627⟩,⟨(R Z2485 u110 110),Z6304,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3104,(R Z7626 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4359 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1860 u40 40),(R (R Z5505 u22 22) u127 127),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2633,(R Z6608 u40 40),Z2633,Z2633⟩,⟨Z3357,(R (R Z7822 u40 40) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3637,Z87,Z87⟩,⟨(R u87 Z1175 87),Z4696,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2092,(R Z5834 u127 127),Z2092,Z2092⟩,⟨Z2795,(R Z7061 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z342 87),Z3827,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u27 Z1368 27),Z5039,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u107 Z2274 107),Z6076,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2963,(R Z7373 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z590 u16 16),Z4108,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1675 u94 94),(R Z5306 u127 127),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3181 u64 64),(R Z7673 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4566,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1886,Z5765,Z1886,Z1886⟩,⟨Z2665,(R Z6732 u16 16),Z2665,Z2665⟩,⟨Z3418,(R Z7851 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3679,Z139,Z139⟩,⟨(R u87 Z1191 87),(R Z4922 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2176,(R Z5856 u127 127),Z2176,Z2176⟩,⟨Z2844,(R (R Z7162 u40 40) u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5055 u127 127),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2312 45),(R Z6148 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2991 90),(R (R Z7394 u16 16) u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u45 Z633 45),Z4224,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1755,(R Z5473 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6440,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3236 u64 64),(R Z7753 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u84 Z1023 84),Z4594,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1950,Z5781,Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R Z6812 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4632,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R Z1993 u110 110),Z5802,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2757 u22 22),(R Z6880 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1240 84),(R (R Z4965 u22 22) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u107 Z2229 107),Z5964,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2882,(R Z7289 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3966,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5276 u127 127),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6264 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3078 u64 64),Z7548,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4342 u22 22),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u107 Z1818 107),(R (R Z5493 u22 22) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R Z6566 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3320,(R (R Z7793 u64 64) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z4674,Z1128,Z1128⟩,⟨Z2046,(R Z5822 u127 127),Z2046,Z2046⟩,⟨Z2780,(R Z7016 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z291 78),Z3799,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1349 90),Z5027,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2246 43),(R Z6026 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2924 113),(R Z7338 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4090,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5294,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R Z6326 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 Z3113 45),(R Z7642 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4365 u22 22) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,Z5753,Z1867,Z1867⟩,⟨Z2640,Z6648,Z2640,Z2640⟩,⟨Z3380,(R Z7832 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1179 87),Z4704,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2100 u72 72),Z5840,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2812 u23 23),(R (R Z7067 u16 16) u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),Z3831,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1381 27),Z5043,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2278 107),Z6096,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2973,(R Z7379 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z597,Z4116,Z597,Z597⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5310,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),Z6406,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3186,(R (R Z7677 u40 40) u64 64),Z3186,Z3186⟩⟩,⟨⟨Z936,Z4573,Z936,Z936⟩,⟨Z1890,Z5769,Z1890,Z1890⟩,⟨(R u84 Z2670 84),(R Z6767 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3434⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3684,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1195 87),Z4930,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2201,Z5860,Z2201,Z2201⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7172 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5214 u22 22),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u109 Z2325 109),(R Z6168 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3005 43),(R Z7433 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z4236,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1771,(R Z5477 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z6448 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3303,(R Z7762 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R u84 Z1027 84),Z4602,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1965 u40 40),(R Z5785 u127 127),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2713 113),(R Z6842 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1032 84),Z4611,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1970,Z5790,Z1970,Z1970⟩,⟨(R u113 Z2726 113),Z6856,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3712,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1200 87),Z4935,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2212 43),(R Z5865 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2869,(R Z7209 u40 40),Z2869,Z2869⟩⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,⟨(R u93 Z1505 93),(R Z5219 u22 22),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2334 45),(R Z6212 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3028 107),(R Z7467 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4246,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,(R Z5482 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2554 113),(R Z6472 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3308,(R Z7772 u94 94),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4640,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R Z2018 u40 40),Z5807,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2764,(R (R Z6931 u16 16) u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5016,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2235 107),(R Z5996 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2887,(R (R Z7306 u16 16) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z503 78),(R Z4061 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u27 Z1591 27),Z5281,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2478,(R (R Z6289 u16 16) u64 64),Z2478,Z2478⟩,⟨Z3091,(R Z7577 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z810,(R Z4350 u22 22),Z810,Z810⟩,⟨Z1840,(R (R Z5498 u22 22) u127 127),Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R Z6588 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3325,(R Z7804 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z4686,Z1140,Z1140⟩,⟨Z2078,(R Z5827 u127 127),Z2078,Z2078⟩,⟨Z2785,(R Z7035 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z304 8),Z3816,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5032,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2251 43),Z6048,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2946,(R Z7360 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z568,Z4098,Z568,Z568⟩,⟨Z1668,Z5299,Z1668,Z1668⟩,⟨(R u113 Z2506 113),(R Z6348 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7656 u94 94),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4554,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1878,Z5758,Z1878,Z1878⟩,⟨(R Z2652 u20 20),Z6684,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3395,(R (R Z7839 u40 40) u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1184 87),(R Z4720 u127 127),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5847,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2820 87),(R Z7141 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z365 8),Z3843,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u27 Z1386 27),Z5048,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2303 45),Z6116,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2984,(R (R Z7385 u16 16) u40 40),Z2984,Z2984⟩⟩,⟨⟨Z612,(R Z4195 u22 22),Z612,Z612⟩,⟨Z1731,(R Z5466 u22 22),Z1731,Z1731⟩,⟨Z2522,Z6424,Z2522,Z2522⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7704 u64 64) u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1016 84),Z4582,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u109 Z1924 109),Z5774,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2675,(R Z6776 u16 16),Z2675,Z2675⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1036 84),(R Z4617 u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1979,(R Z5795 u127 127),Z1979,Z1979⟩,⟨Z2737,(R Z6868 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u84 Z187 84),Z3719,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z4958 u22 22),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R u43 Z2222 43),Z5869,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2874,(R Z7251 u40 40),Z2874,Z2874⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3881,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),Z5269,(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3056,(R (R Z7478 u40 40) u64 64),Z3056,Z3056⟩⟩,⟨⟨Z755,(R Z4329 u22 22),Z755,Z755⟩,⟨(R u43 Z1789 43),(R Z5486 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z6490 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3312 u127 127),(R (R Z7781 u64 64) u94 94),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z4652,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2025,Z5811,Z2025,Z2025⟩,⟨Z2772,(R Z6970 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨(R u90 Z1336 90),(R Z5020 u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2239 107),(R Z6006 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2891,(R Z7320 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u43 Z519 43),Z4081,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5286,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R Z2482 u110 110),Z6296,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3101,(R Z7617 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z819 78),(R Z4356 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1853,(R (R Z5502 u22 22) u127 127),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3333,(R Z7814 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u94 94),Z4693,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2086,(R Z5831 u127 127),Z2086,Z2086⟩,⟨Z2790,(R Z7057 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R Z326 u23 23),Z3823,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u27 Z1363 27),Z5036,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u107 Z2271 107),(R Z6068 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2957,(R (R Z7367 u16 16) u94 94),Z2957,Z2957⟩⟩,⟨⟨(R Z587 u16 16),Z4103,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1672 u94 94),Z5303,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2510 113),(R Z6380 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3176,(R Z7666 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4560,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1882,Z5762,Z1882,Z1882⟩,⟨Z2662,(R Z6708 u64 64),Z2662,Z2662⟩,⟨Z3413,(R Z7847 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1188 87),(R Z4728 u127 127),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2155,(R Z5852 u127 127),Z2155,Z2155⟩,⟨(R Z2834 u127 127),(R Z7159 u40 40),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3854,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u27 Z1423 27),Z5052,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u45 Z2309 45),Z6132,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2988 90),(R (R Z7391 u16 16) u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z616,Z4215,Z616,Z616⟩,⟨Z1748,(R Z5470 u22 22),Z1748,Z1748⟩,⟨(R u49 Z2526 49),Z6432,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3232 u64 64),(R Z7747 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4587 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1939,(R Z5778 u127 127),Z1939,Z1939⟩,⟨(R u49 Z2687 49),(R Z6792 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1040 84),Z4626,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1988,Z5799,Z1988,Z1988⟩,⟨Z2748,(R Z6872 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z199 1),Z3733,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z4962 u22 22),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u107 Z2226 107),Z5903,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2879,(R Z7266 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3885,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z5273,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6256 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3074 u64 64),(R Z7511 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z773 u77 77),(R Z4334 u22 22),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u43 Z1802 43),(R Z5490 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2578 49),(R Z6546 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3316,(R (R Z7790 u64 64) u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3599,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,Z4664,Z1124,Z1124⟩,⟨Z2038,(R Z5815 u127 127),Z2038,Z2038⟩,⟨Z2776,(R (R Z7003 u40 40) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z281 78),Z3793,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1343 90),Z5024,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2243 43),Z6020,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2902 49),(R Z7332 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4086,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1630,Z5290,Z1630,Z1630⟩,⟨Z2486,Z6312,Z2486,Z2486⟩,⟨Z3105,(R Z7629 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4360 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1862 u40 40),(R Z5506 u22 22),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2634,Z6620,Z2634,Z2634⟩,⟨Z3372,(R Z7826 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R u87 Z1176 87),Z4698,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2097 u72 72),Z5835,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2809 u23 23),(R (R Z7062 u16 16) u40 40),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),Z3828,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1369 27),Z5040,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u107 Z2275 107),(R Z6080 u40 40),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2968 u26 26),(R (R Z7376 u16 16) u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z591 u16 16),Z4110,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1677 u94 94),Z5307,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2514 113),(R Z6400 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3182 u64 64),(R Z7674 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4568,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1887,Z5766,Z1887,Z1887⟩,⟨(R u84 Z2667 84),(R Z6742 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3420,(R Z7852 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R u87 Z1192 87),Z4927,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2177,Z5857,Z2177,Z2177⟩,⟨Z2847,Z7165,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1451 90),(R Z5056 u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2320 109),Z6152,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2992 90),(R (R Z7396 u16 16) u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),Z4228,(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1756,(R Z5474 u22 22),Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6442,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3237,(R Z7755 u40 40),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1024 84),Z4595,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1960,(R Z5782 u127 127),Z1960,Z1960⟩,⟨(R u49 Z2700 49),(R Z6823 u40 40),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4636,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R Z1994 u110 110),Z5803,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2759 u22 22),(R Z6883 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3759,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1242,Z5012,Z1242,Z1242⟩,⟨(R u107 Z2230 107),(R Z5966 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2883,(R Z7291 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z498 78),Z4053,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1572,Z5277,Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6272 u16 16) u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3079,(R Z7551 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u78 Z804 78),(R Z4344 u22 22),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u107 Z1819 107),(R Z5494 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2590 49),(R Z6568 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3321,(R (R Z7795 u64 64) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3604,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z4676,Z1131,Z1131⟩,⟨Z2047,Z5823,Z2047,Z2047⟩,⟨Z2781,(R Z7023 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R u78 Z293 78),Z3800,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1353 90),(R Z5028 u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2247 43),Z6032,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2928 113),(R Z7339 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4092,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5295,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6328 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3117 45),(R Z7646 u40 40),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4366 u22 22) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,Z5754,Z1870,Z1870⟩,⟨Z2642,(R Z6650 u64 64),Z2642,Z2642⟩,⟨Z3388,(R Z7833 u40 40),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1180 87),(R Z4706 u127 127),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2101 u72 72),Z5841,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2813 u23 23),(R Z7081 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z348 u72 72),Z3832,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1382 27),Z5044,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨Z2294,(R Z6100 u64 64),Z2294,Z2294⟩,⟨(R u90 Z2976 90),(R Z7380 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z602,(R Z4118 u127 127),Z602,Z602⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5311 u127 127),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),Z6410,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3189,(R Z7681 u64 64),Z3189,Z3189⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4575,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u45 Z1892 45),Z5770,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,(R (R Z6770 u16 16) u94 94),Z2671,Z2671⟩,Z3436⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3688,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1196 87),Z4931,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2202 u110 110),(R Z5861 u127 127),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7176 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1455 90),(R Z5215 u22 22),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6182,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7451,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z4238,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1772,(R Z5478 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2550 113),Z6464,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3304,(R Z7765 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u84 Z1028 84),Z4604,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1966 u40 40),Z5786,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2714 113),(R Z6847 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1033 84),Z4612,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1973,Z5791,Z1973,Z1973⟩,⟨Z2731,(R Z6857 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z181 84),Z3713,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1201,(R Z4936 u127 127),Z1201,Z1201⟩,⟨(R u43 Z2213 43),Z5866,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2870,(R Z7221 u40 40),Z2870,Z2870⟩⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,⟨(R u93 Z1507 93),(R Z5220 u22 22),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2335 45),Z6216,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3033 107),(R Z7468 u40 40),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4248,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,(R Z5483 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2555 113),Z6480,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3309,(R (R Z7775 u64 64) u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1071 87),Z4644,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2020 u40 40),Z5808,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2768,(R Z6940 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5017,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2236 107),Z6000,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2888,(R (R Z7314 u16 16) u40 40),Z2888,Z2888⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4062 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5282,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨Z2479,(R (R Z6290 u16 16) u64 64),Z2479,Z2479⟩,⟨Z3096,(R Z7601 u94 94),Z3096,Z3096⟩⟩,⟨⟨Z813,(R Z4351 u22 22),Z813,Z813⟩,⟨Z1841,(R Z5499 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2612 113),(R Z6592 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3326,(R Z7806 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u94 94),Z4688,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2080,Z5828,Z2080,Z2080⟩,⟨Z2786,(R Z7036 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z305 8),Z3817,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5033,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2252 43),Z6050,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2947,(R (R Z7361 u16 16) u64 64),Z2947,Z2947⟩⟩,⟨⟨Z573,Z4100,Z573,Z573⟩,⟨Z1669,Z5300,Z1669,Z1669⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7659 u64 64) u94 94),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4555,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1879,Z5759,Z1879,Z1879⟩,⟨(R Z2653 u20 20),(R Z6698 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3397,(R (R Z7841 u40 40) u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3660,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1185 87),Z4722,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5849 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2823 87),(R (R Z7144 u64 64) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3847,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1413,Z5049,Z1413,Z1413⟩,⟨(R u45 Z2306 45),Z6118,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2985 90),(R (R Z7386 u16 16) u40 40),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z613,(R Z4196 u22 22),Z613,Z613⟩,⟨Z1742,(R Z5467 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z6426 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7737 u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1017 84),Z4584,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 Z1925 109),Z5775,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z6777 u16 16),Z2681,Z2681⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1037 84),(R Z4618 u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1981,Z5796,Z1981,Z1981⟩,⟨Z2742,(R Z6869 u40 40),Z2742,Z2742⟩⟩,⟨⟨(R Z189 u72 72),Z3721,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1229 87),(R Z4959 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2223 43),(R Z5870 u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2876,(R (R Z7259 u40 40) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3882,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),Z5270,(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3061,(R Z7485 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z756,(R Z4330 u22 22),Z756,Z756⟩,⟨(R u43 Z1792 43),(R (R Z5487 u22 22) u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2575,(R Z6492 u64 64),Z2575,Z2575⟩,⟨(R Z3313 u127 127),(R (R Z7783 u40 40) u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4656,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2029,Z5812,Z2029,Z2029⟩,⟨Z2773,(R Z6976 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z251 8),Z3771,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1337 90),Z5021,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2240 107),(R Z6007 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2892,(R (R Z7326 u16 16) u40 40),Z2892,Z2892⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4083,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1625,Z5287,Z1625,Z1625⟩,⟨(R Z2483 u110 110),Z6298,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3102,(R Z7619 u40 40),Z3102,Z3102⟩⟩,⟨⟨Z822,(R Z4357 u22 22),Z822,Z822⟩,⟨(R Z1858 u40 40),(R Z5503 u22 22),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2626,(R (R Z6600 u64 64) u94 94),Z2626,Z2626⟩,⟨Z3339,(R Z7816 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1146 u94 94),Z4694,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2087,Z5832,Z2087,Z2087⟩,⟨Z2792,(R Z7058 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u87 Z340 87),Z3825,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1365 27),Z5037,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2272 107),Z6070,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2958,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R Z588 u16 16),Z4104,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1673 u94 94),Z5304,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3179 u64 64),(R Z7667 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4562,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1884,Z5763,Z1884,Z1884⟩,⟨(R u84 Z2663 84),(R Z6725 u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3415,(R Z7848 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1189 87),(R Z4730 u127 127),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2169,Z5853,Z2169,Z2169⟩,⟨Z2840,(R Z7160 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3858,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1432,(R Z5053 u127 127),Z1432,Z1432⟩,⟨(R u45 Z2310 45),(R Z6136 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,(R Z7392 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z617,Z4216,Z617,Z617⟩,⟨Z1749,(R Z5471 u22 22),Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6434,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3234 u64 64),(R Z7748 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4588 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1943,Z5779,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6799,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1041 84),Z4628,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1990 u110 110),Z5800,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2751,(R (R Z6873 u40 40) u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1236 87),(R Z4963 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2227 107),Z5956,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2880,(R Z7272 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z492 78),Z3886,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z5274,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6258 u16 16) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3075 u64 64),(R Z7535 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z774 u77 77),(R Z4336 u22 22),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1807,(R Z5491 u22 22),Z1807,Z1807⟩,⟨(R u49 Z2579 49),(R Z6548 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3317,(R Z7791 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3601,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,Z4668,Z1125,Z1125⟩,⟨Z2043,(R Z5816 u127 127),Z2043,Z2043⟩,⟨Z2777,(R Z7005 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z282 78),Z3794,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1347 90),Z5025,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2244 43),Z6024,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2916,(R Z7336 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z542 107),Z4087,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1636,(R Z5291 u127 127),Z1636,Z1636⟩,⟨(R u49 Z2490 49),(R Z6316 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3108 45),(R Z7632 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4362 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1863 u40 40),(R (R Z5507 u22 22) u127 127),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2636,(R Z6628 u64 64),Z2636,Z2636⟩,⟨Z3375,(R Z7829 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1177 87),Z4700,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2098 u72 72),(R Z5836 u127 127),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2810 u23 23),(R Z7065 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z344,Z3829,Z344,Z344⟩,⟨(R u27 Z1371 27),(R Z5041 u127 127),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2276 107),Z6084,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2971 u26 26),(R (R Z7377 u16 16) u40 40),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z592,Z4112,Z592,Z592⟩,⟨Z1678,Z5308,Z1678,Z1678⟩,⟨(R u113 Z2515 113),Z6402,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3184 u64 64),(R Z7675 u40 40),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),Z4570,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1888,(R Z5767 u127 127),Z1888,Z1888⟩,⟨Z2668,(R Z6747 u64 64),Z2668,Z2668⟩,Z3432⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3682,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1193 87),Z4928,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2178,Z5858,Z2178,Z2178⟩,⟨Z2853,(R Z7169 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1452 90),(R Z5212 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,(R (R Z7397 u16 16) u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u78 Z708 78),Z4232,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1768,(R Z5475 u22 22),Z1768,Z1768⟩,⟨(R u49 Z2531 49),Z6444,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3301,(R Z7757 u40 40),Z3301,Z3301⟩⟩,⟨⟨(R u84 Z1025 84),Z4598,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1962,Z5783,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6828 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4637,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z1995 u110 110),Z5804,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2760 u22 22),(R Z6895 u40 40),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1245 84),Z5013,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u107 Z2232 107),Z5978,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2884,(R Z7295 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u90 Z499 90),Z4054,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u27 Z1578 27),Z5278,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6278 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3083,(R (R Z7556 u40 40) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z806 78),(R Z4346 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1827 107),(R Z5495 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),(R (R Z6578 u40 40) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3322,(R (R Z7796 u64 64) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z4680,Z1133,Z1133⟩,⟨Z2048,Z5824,Z2048,Z2048⟩,⟨Z2782,(R (R Z7026 u40 40) u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z296 u72 72),Z3810,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5029,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2248 43),Z6036,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2934 113),(R Z7341 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4093,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1657,Z5296,Z1657,Z1657⟩,⟨(R u49 Z2496 49),Z6336,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3119 45),(R Z7651 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4367 u22 22) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1874,Z5755,Z1874,Z1874⟩,⟨Z2645,(R Z6652 u64 64),Z2645,Z2645⟩,⟨Z3392,(R Z7834 u40 40),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1181 87),(R Z4708 u127 127),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2102,(R Z5842 u127 127),Z2102,Z2102⟩,⟨Z2816,(R Z7112 u40 40),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z354 8),Z3835,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u27 Z1383 27),Z5045,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2299 45),(R Z6105 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2979 90),(R (R Z7382 u16 16) u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z604,(R Z4120 u127 127),Z604,Z604⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5312 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6414 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3195,(R Z7684 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z4576,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u45 Z1898 45),Z5771,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u84 Z2672 84),(R Z6772 u16 16),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3437⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3707,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1197 87),Z4932,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2203 u110 110),(R Z5862 u127 127),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7182 u16 16) u40 40),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1457 84),(R Z5216 u22 22),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2330 45),Z6184,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R Z7452 u64 64),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4240,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1774,(R Z5479 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z6466,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3305,(R Z7767 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u84 Z1029 84),Z4608,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1967 u40 40),(R Z5787 u127 127),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2718 113),(R (R Z6850 u40 40) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1034 84),Z4614,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1975,Z5793,Z1975,Z1975⟩,⟨Z2734,(R Z6863 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z182,Z3715,Z182,Z182⟩,⟨(R u8 Z1221 8),(R Z4956 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2214 43),(R Z5867 u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2871,(R Z7232 u40 40),Z2871,Z2871⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3878,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u93 Z1510 93),(R (R Z5221 u22 22) u127 127),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2337 45),(R Z6234 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3047 u91 91) u127 127),(R Z7473 u64 64),(R (R Z3047 u91 91) u127 127),(R (R Z3047 u91 91) u127 127)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4250 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,(R Z5484 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z6484,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3310,(R (R Z7776 u40 40) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨(R u87 Z1072 87),(R Z4646 u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2021 u40 40),Z5809,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2769,(R Z6945 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1290 90),Z5018,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2237 107),Z6002,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2889,(R Z7316 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u90 Z505 90),(R Z4063 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1601 93),Z5283,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2480,(R (R Z6291 u16 16) u64 64),Z2480,Z2480⟩,⟨Z3099,(R (R Z7604 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u78 Z815 78),(R Z4352 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1847,(R Z5500 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3327,(R (R Z7807 u40 40) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u94 94),(R Z4690 u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2081,Z5829,Z2081,Z2081⟩,⟨Z2787,(R Z7047 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z307 8),Z3818,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u27 Z1361 27),Z5034,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2269 107),Z6056,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2949,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z579,Z4101,Z579,Z579⟩,⟨Z1670,Z5301,Z1670,Z1670⟩,⟨(R u113 Z2508 113),Z6352,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7661 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4556,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1880,(R Z5760 u127 127),Z1880,Z1880⟩,⟨(R Z2654 u20 20),(R Z6700 u64 64),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3399,(R (R Z7842 u40 40) u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),Z4724,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5850,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2829 87),Z7149,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3848,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u27 Z1419 27),(R Z5050 u127 127),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2307 45),Z6120,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2986,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2986,Z2986⟩⟩,⟨⟨Z614,Z4213,Z614,Z614⟩,⟨Z1745,(R Z5468 u22 22),Z1745,Z1745⟩,⟨(R u49 Z2524 49),(R Z6428 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7739 u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4585 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1930 109),Z5776,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1038 84),(R Z4619 u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1982,Z5797,Z1982,Z1982⟩,⟨Z2745,(R Z6870 u40 40),Z2745,Z2745⟩⟩,⟨⟨Z194,Z3722,Z194,Z194⟩,⟨(R u87 Z1231 87),(R Z4960 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2224 43),(R Z5871 u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2877,(R Z7261 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z486 78),Z3883,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),Z5271,(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3067,(R Z7488 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z758,(R Z4331 u22 22),Z758,Z758⟩,⟨(R u43 Z1793 43),(R Z5488 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2576 49),Z6508,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3314 u127 127),(R (R (R Z7786 u40 40) u64 64) u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3586,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4660,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2032,(R Z5813 u127 127),Z2032,Z2032⟩,⟨Z2774,(R Z6981 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z260 8),Z3773,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1341 90),Z5022,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2241 107),(R Z6008 u40 40),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2893,(R Z7328 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z525 43),Z4084,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1626,Z5288,Z1626,Z1626⟩,⟨(R Z2484 u110 110),Z6300,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3103,(R (R Z7622 u40 40) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z828 u72 72),(R Z4358 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1859 u40 40),(R Z5504 u22 22),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2628,(R Z6606 u40 40),Z2628,Z2628⟩,⟨Z3341,(R Z7819 u40 40),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u94 94),Z4695,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2089,Z5833,Z2089,Z2089⟩,⟨Z2793,(R Z7060 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z341,Z3826,Z341,Z341⟩,⟨(R u27 Z1366 27),Z5038,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2273 107),Z6072,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2960,(R (R Z7371 u16 16) u40 40),Z2960,Z2960⟩⟩,⟨⟨Z589,Z4106,Z589,Z589⟩,⟨(R Z1674 u94 94),Z5305,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2512 113),Z6388,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3180 u64 64),(R Z7672 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4564,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1885,Z5764,Z1885,Z1885⟩,⟨(R u84 Z2664 84),(R Z6730 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3417,(R Z7850 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1190 87),(R Z4732 u127 127),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2175,Z5854,Z2175,Z2175⟩,⟨Z2841,(R Z7161 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R (R Z1439 u20 20) u26 26),Z5054,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u45 Z2311 45),Z6140,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2990 90),(R Z7393 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u45 Z631 45),Z4220,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1754,(R (R Z5472 u22 22) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6438,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3235 u64 64),Z7752,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4592,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1949,Z5780,Z1949,Z1949⟩,⟨(R u49 Z2692 49),(R Z6800 u40 40),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3548,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z4630,Z1042,Z1042⟩,⟨(R Z1991 u110 110),(R Z5801 u127 127),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R Z2756 u22 22),(R Z6877 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1238 84),(R Z4964 u22 22),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u107 Z2228 107),Z5960,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2881,(R (R Z7282 u40 40) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z496 78),Z3946,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z5275,(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨Z2435,(R (R Z6260 u16 16) u94 94),Z2435,Z2435⟩,⟨(R Z3077 u64 64),(R (R Z7538 u64 64) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z775,(R Z4340 u22 22),Z775,Z775⟩,⟨(R u107 Z1815 107),(R Z5492 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2587 49),Z6560,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3318,(R Z7792 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z4672 u127 127),Z1127,Z1127⟩,⟨Z2044,Z5817,Z2044,Z2044⟩,⟨Z2778,(R (R Z7008 u64 64) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z290 78),Z3795,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1348 90),Z5026,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2245 43),(R Z6025 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2921 113),(R (R Z7337 u16 16) u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4088,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5293,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z6320,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3111 45),(R Z7637 u40 40),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4364 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,(R (R Z5508 u22 22) u127 127),Z1864,Z1864⟩,⟨Z2639,(R Z6630 u40 40),Z2639,Z2639⟩,⟨Z3378,(R Z7831 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1178 87),Z4702,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2099 u72 72),(R Z5837 u127 127),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2811 u23 23),(R Z7066 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),Z3830,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1377 27),Z5042,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u107 Z2277 107),Z6092,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2972 u26 26),(R Z7378 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z596,Z4114,Z596,Z596⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5309 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z6404,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3185,(R Z7676 u40 40),Z3185,Z3185⟩⟩,⟨⟨(R u90 Z927 90),Z4572,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1889,Z5768,Z1889,Z1889⟩,⟨(R u84 Z2669 84),(R Z6758 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3433⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3683,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1194 87),Z4929,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2195,(R Z5859 u127 127),Z2195,Z2195⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7171 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z417 1),Z3863,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5213 u22 22),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 Z2323 109),Z6160,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z7428 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z4234,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1769,(R Z5476 u22 22),Z1769,Z1769⟩,⟨(R u49 Z2532 49),(R Z6446 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3302,(R (R Z7758 u40 40) u64 64),Z3302,Z3302⟩⟩,⟨⟨(R u84 Z1026 84),Z4600,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1964 u40 40),Z5784,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2712 113),(R Z6833 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1067 u22 22) u29 29),Z4638,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1996,Z5805,Z1996,Z1996⟩,⟨Z2762,(R Z6900 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5014,Z1254,Z1254⟩,⟨(R u107 Z2233 107),Z5980,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2885,(R (R Z7301 u16 16) u40 40),Z2885,Z2885⟩⟩,⟨⟨(R u90 Z501 90),Z4055,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u27 Z1579 27),Z5279,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6284 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3089,(R Z7563 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z807 78),(R Z4348 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1828 107),(R Z5496 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R (R Z6580 u40 40) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3323,(R Z7797 u40 40),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,Z4682,Z1134,Z1134⟩,⟨Z2076,Z5825,Z2076,Z2076⟩,⟨Z2783,(R Z7030 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨(R (R u90 Z1355 90) u94 94),Z5030,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2249 43),(R Z6040 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2937 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z559 u91 91),Z4095,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1660,(R Z5297 u127 127),Z1660,Z1660⟩,⟨(R u49 Z2499 49),Z6340,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3137 109),(R Z7652 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4368 u22 22) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,Z5756,Z1875,Z1875⟩,⟨(R Z2650 u20 20),(R (R Z6672 u40 40) u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3393,(R (R Z7836 u40 40) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3654,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1182 87),Z4712,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5843,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2817 87),(R Z7117 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z356 8),Z3840,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1384 27),(R Z5046 u127 127),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2300 45),(R Z6108 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2982 90),(R (R Z7383 u16 16) u40 40),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z608,(R Z4193 u22 22),Z608,Z608⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5464 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),Z6418,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3205 u110 110),(R Z7686 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z4578,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u45 Z1899 45),Z5772,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2673 84),(R (R Z6773 u16 16) u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3439⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3708,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1198 87),Z4933,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2204 u110 110),Z5863,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2867,(R Z7196 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R Z455 u77 77),Z3873,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u84 Z1459 84),(R Z5217 u22 22),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 Z2331 45),Z6188,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7457 u94 94),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4242,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1778,(R (R Z5480 u22 22) u127 127),Z1778,Z1778⟩,⟨(R u113 Z2552 113),Z6468,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3306,(R Z7768 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u84 Z1030 84),Z4609,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1968,(R Z5788 u127 127),Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R Z6852 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44322 ok44322)
