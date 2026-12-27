import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s29866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 1378164161762451490) (lf 8855365002464456196160) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 1777863) (lf 96767761154096) (lf 1777863) (lf 1777863)) (lf 16443662515)) (node (node (lf 11476770955) (lf 1080969474624847936) (lf 11476770955) (lf 11476770955)) (node (lf 12953526425) (lf 950352988990685192) (lf 12953526425) (lf 12953526425)) (node (lf 141302345441489) (lf 114361020940336) (lf 141302345441489) (lf 141302345441489)) (lf 16980599027)) (node (node (lf 31337759301653) (lf 7600923333064909127704) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412634141899923931268) (lf 140752455139384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1153055660864077932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227925)) (node (node (lf 12416508069) (lf 954876382243618894) (lf 12416508069) (lf 12416508069)) (node (lf 936861435992506508) (lf 140746884087820) (lf 936861435992506508) (lf 936861435992506508)) (lf 139104127393965) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 918841536568459288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491669) (lf 8855355999663247949896) (lf 12416491669) (lf 12416491669)) (node (lf 5973385241) (lf 129753110380604) (lf 5973385241) (lf 5973385241)) (lf 139104933028069)) (node (node (lf 9597698182) (lf 1008918477656555596) (lf 9597698182) (lf 9597698182)) (node (lf 137451705614506) (lf 122607895691320) (lf 137451705614506) (lf 137451705614506)) (node (lf 1990885) (lf 140751448457266) (lf 1990885) (lf 1990885)) (lf 140754468946164)) (node (node (lf 7969714099905612644488) (lf 8855355973274968883224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 40136939708425) (lf 140753461993582) (lf 40136939708425) (lf 40136939708425)) (lf 15638257865) (lf 3260709)) (node (node (lf 15637815433) (lf 7527136373262611120182) (lf 15637815433) (lf 15637815433)) (node (lf 131405532717199) (lf 17181180046) (lf 131405532717199) (lf 131405532717199)) (lf 132507192090831) (lf 3408225))) (node (node (node (lf 10000375941) (lf 105564659540032) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957927) (lf 9298239987019668127816) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711884953) (lf 140753327358060) (lf 16711884953) (lf 16711884953)) (lf 16712130803)) (node (node (lf 1220629) (lf 1135023667417153620) (lf 1220629) (lf 1220629)) (node (lf 141300197744817) (lf 14161526944) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 129756331606076) (lf 7047258181) (lf 7047258181)) (lf 141303956250817)) (node (node (lf 2342934) (lf 9298239960631389061144) (lf 2342934) (lf 2342934)) (node (lf 7969930299079227113608) (lf 140748226887688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846266603) (lf 3227961)) (node (node (lf 130304007577771) (lf 9150503894947532996662) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353737) (lf 140749837549624) (lf 132506252353737) (lf 132506252353737)) (lf 1657386792662138928) (lf 3342697))) (node (node (node (lf 1122313) (lf 954863187500105782) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 9150539936938691559502) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 1153055656032239652) (lf 2056395) (lf 2056395)) (lf 13872496542763149099064)) (node (node (lf 14295408773) (lf 954857689203769368) (lf 14295408773) (lf 14295408773)) (node (lf 46734412161093) (lf 950360687853895722) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1062963874422947908) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 160535408844834) (lf 1080969475228827712) (lf 160535408844834) (lf 160535408844834)) (node (lf 59928551661581) (lf 1071971069651173384) (lf 59928551661581) (lf 59928551661581)) (lf 13429788191944845590604) (lf 3293509)) (node (node (lf 7449485351) (lf 9298276005921082507318) (lf 7449485351) (lf 7449485351)) (node (lf 102762974726248130400632852) (lf 140753058775144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419347121) (lf 3342709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 8855392024062220468288) (lf 16308953267) (lf 16308953267)) (node (lf 2023635) (lf 1044931881311469616) (lf 2023635) (lf 2023635)) (lf 2007157)) (node (node (lf 13624500363) (lf 918844288233209928) (lf 13624500363) (lf 13624500363)) (node (lf 16711622809) (lf 140751649439752) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564909264) (lf 140750240481328) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 2056427)) (node (node (lf 10330573011789929414664) (lf 9150449835259330035736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302198343) (lf 17181696060) (lf 5302198343) (lf 5302198343)) (lf 66527500738633) (lf 3424537)) (node (node (lf 11879637129) (lf 1135020367338766414) (lf 11879637129) (lf 11879637129)) (node (lf 1695823) (lf 140751448145932) (lf 1695823) (lf 1695823)) (lf 9298240007368015970476) (lf 3391829))) (node (node (node (lf 2483101701) (lf 1008895936929988632) (lf 2483101701) (lf 2483101701)) (node (lf 134152768077988) (lf 8265069196502723313736) (lf 134152768077988) (lf 134152768077988)) (node (lf 8120901705) (lf 1044942876427747396) (lf 8120901705) (lf 8120901705)) (lf 16712114389)) (node (node (lf 13825597574) (lf 1135019269370642508) (lf 13825597574) (lf 13825597574)) (node (lf 173731159212093) (lf 14966980750) (lf 173731159212093) (lf 173731159212093)) (node (lf 1990887) (lf 140749836877880) (lf 1990887) (lf 1990887)) (lf 210014909153390)) (node (node (lf 7969822190145161560200) (lf 8265069170114444247064) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12101532535098123534404) (lf 87970460794888) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 136904835899593) (lf 3211559)) (node (node (lf 1044931881714614408) (lf 8855301946572114755638) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8781650092566125297806) (lf 140748629590054) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1080995317913796814) (lf 3514795))) (node (node (node (lf 13221798021) (lf 116561320181844) (lf 13221798021) (lf 13221798021)) (node (lf 135802505339063) (lf 9298086866831360507980) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 936845490522554404) (lf 761883) (lf 761883)) (lf 16577781943)) (node (node (lf 1243039678052057092) (lf 1117015865977405536) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 141300197695649) (lf 130856850292846) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315693605) (lf 140753326932028) (lf 7315693605) (lf 7315693605)) (lf 1157563659344281792)) (node (node (lf 123708011454617) (lf 918834391085056054) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262142083443753096) (lf 1153014972222357512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943819) (lf 3195197)) (node (node (lf 97318390243469) (lf 8855364996966898057270) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670280) (lf 17181032508) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192107217) (lf 3342701))) (node (node (node (lf 9740205143286557491204) (lf 1008906378532118582) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1405189058732695606) (lf 9298239990318203011150) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8389402717) (lf 1153029267886997542) (lf 8389402717) (lf 8389402717)) (lf 141303956185273)) (node (node (lf 204823) (lf 1135001674298916888) (lf 204823) (lf 204823)) (node (lf 97926681079912863791333380) (lf 116012436766762) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1153055658179723332) (lf 7047274567) (lf 7047274567)) (lf 3383707)) (node (node (lf 1351813) (lf 927851485944463432) (lf 1351813) (lf 1351813)) (node (lf 12249124504285601153036) (lf 1153051256106614792) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104127639757) (lf 3408201)) (node (node (lf 1450033) (lf 8265042170506912530496) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 140753461428334) (lf 972894631594852500) (lf 972894631594852500)) (lf 132506789224625) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 107213927677976) (lf 1597573) (lf 1597573)) (node (lf 16308953267) (lf 9150593972437638709312) (lf 16308953267) (lf 16308953267)) (node (lf 1826967) (lf 114361155977266) (lf 1826967) (lf 1826967)) (lf 68727329300565)) (node (node (lf 5167489029) (lf 1008916280780783688) (lf 5167489029) (lf 5167489029)) (node (lf 12819259563) (lf 116012436520972) (lf 12819259563) (lf 12819259563)) (node (lf 9445746397715736690848) (lf 1062963873080770608) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 14020088513050675347548)) (node (node (lf 88520954929301) (lf 7822320290746845429784) (lf 88520954929301) (lf 88520954929301)) (node (lf 13893181639) (lf 116012436979780) (lf 13893181639) (lf 13893181639)) (lf 13282196222757368004680) (lf 3359007)) (node (node (lf 12416589989) (lf 1135023665873649748) (lf 12416589989) (lf 12416589989)) (node (lf 183625824460870) (lf 101165808336952) (lf 183625824460870) (lf 183625824460870)) (lf 7584211051) (lf 3539285))) (node (node (node (lf 4630618117) (lf 1116999920173121560) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 8265096218100487585864) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 130855843659886) (lf 14564368585) (lf 14564368585)) (lf 16443547861)) (node (node (lf 149536802701320) (lf 1117005970372755534) (lf 149536802701320) (lf 149536802701320)) (node (lf 35738222010417) (lf 17181696142) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 140751448506424) (lf 1925315) (lf 1925315)) (lf 210014909153390)) (node (node (lf 10738630796) (lf 8265096191712208519192) (lf 10738630796) (lf 10738630796)) (node (lf 114912455614661) (lf 936830095480487944) (lf 114912455614661) (lf 114912455614661)) (lf 16175145161) (lf 3457327)) (node (node (lf 1400875) (lf 7822320307239519846454) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 96766553194544) (lf 123709085573325) (lf 123709085573325)) (lf 1974385) (lf 3228003))) (node (node (node (lf 10134560903) (lf 131954482970736) (lf 10134560903) (lf 10134560903)) (node (lf 105015642742935) (lf 9298113888429124780108) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007691) (lf 114361961316388) (lf 1007691) (lf 1007691)) (lf 66528440393785)) (node (node (lf 117108257235091) (lf 1135039060579942512) (lf 117108257235091) (lf 117108257235091)) (node (lf 1153027620231119008) (lf 950360687451242532) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 140750643249220) (lf 16443580645) (lf 16443580645)) (lf 9482761497348356702400)) (node (node (lf 352291) (lf 1080963977670688822) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 114358336585736) (lf 15772262603) (lf 15772262603)) (lf 9224444023324234301610) (lf 3375425)) (node (node (lf 792728653582860428) (lf 8855392018564662329398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745107) (lf 114362363789380) (lf 1745107) (lf 1745107)) (lf 132507192074417) (lf 3441009))) (node (node (node (lf 10268778629) (lf 1135014320695902262) (lf 10268778629) (lf 10268778629)) (node (lf 16711622839) (lf 9298167936022699835476) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 1153029268155433002) (lf 1843423) (lf 1843423)) (lf 9445854497302812229816)) (node (node (lf 450583) (lf 7600878297068635340824) (lf 450583) (lf 450583)) (node (lf 125907840344261) (lf 1098994318964588586) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 1071986467645800556) (lf 16040927463) (lf 16040927463)) (lf 3244301)) (node (node (lf 1368103) (lf 1117002670294368328) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 114358739894284) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823949) (lf 3375437)) (node (node (lf 7583834161) (lf 7600977398250670227520) (lf 7583834161) (lf 7583834161)) (node (lf 974937) (lf 140747420958740) (lf 974937) (lf 974937)) (lf 9445818464107209818288) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 878307490654584856) (lf 1204363) (lf 1204363)) (node (lf 16443187379) (lf 9298276011418640646208) (lf 16443187379) (lf 16443187379)) (node (lf 9076798002143725928598) (lf 1098979474886524984) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104933028083)) (node (node (lf 11610988677) (lf 1117002671837872200) (lf 11610988677) (lf 11610988677)) (node (lf 12752142506) (lf 122606687731750) (lf 12752142506) (lf 12752142506)) (node (lf 942187) (lf 1153051258790969392) (lf 942187) (lf 942187)) (lf 141304224768237)) (node (node (lf 119307817394325) (lf 9298059816646293913624) (lf 119307817394325) (lf 119307817394325)) (node (lf 13893165191) (lf 17181597904) (lf 13893165191) (lf 13893165191)) (lf 132506789404873) (lf 3490079)) (node (node (lf 15637880997) (lf 1117024660526923888) (lf 15637880997) (lf 15637880997)) (node (lf 114912858267791) (lf 127554087403624) (lf 114912858267791) (lf 114912858267791)) (lf 925807) (lf 3490135))) (node (node (node (lf 9463472261) (lf 100067101401142) (lf 9463472261) (lf 9463472261)) (node (lf 11437512781245968695318) (lf 8855446071655795523656) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16711950553) (lf 1099005863165591656) (lf 16711950553) (lf 16711950553)) (lf 8121147447)) (node (node (lf 1204243) (lf 1080980469741125716) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 116010289201200) (lf 106115691389105) (lf 106115691389105)) (node (lf 8929278100447367282850) (lf 17181425724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304224686305)) (node (node (lf 1212556) (lf 8855446045267516456984) (lf 1212556) (lf 1212556)) (node (lf 114912455598217) (lf 114359947821064) (lf 114912455598217) (lf 114912455598217)) (lf 7449976939) (lf 3359031)) (node (node (lf 15771984011) (lf 9298059833138968330294) (lf 15771984011) (lf 15771984011)) (node (lf 132506252353743) (lf 140749300678704) (lf 132506252353743) (lf 132506252353743)) (lf 62129722695729) (lf 3211625))) (node (node (node (lf 11208351879) (lf 136352529481848) (lf 11208351879) (lf 11208351879)) (node (lf 9076626847213796245654) (lf 9150666036628746534988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 140751448342564) (lf 1827019) (lf 1827019)) (lf 13872496543863466164312)) (node (node (lf 1253525) (lf 864785696656195608) (lf 1253525) (lf 1253525)) (node (lf 1614019) (lf 122608298541094) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 140753059168360) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 1400995) (lf 918839888643194944) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 936856483759947784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930637) (lf 3547567)) (node (node (lf 1062944631225090188) (lf 9150593966940080570422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 130855843512430) (lf 1744981) (lf 1744981)) (lf 141303419347177) (lf 3539313))) (node (node (node (lf 900803497552822404) (lf 927848738507571264) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416639129) (lf 9150666047623862812768) (lf 12416639129) (lf 12416639129)) (node (lf 193520556802136) (lf 855785096081768496) (lf 193520556802136) (lf 193520556802136)) (lf 2056315)) (node (node (lf 12282159251) (lf 9150404799263056248856) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 140751649767472) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 1153051262549065832) (lf 16577847527) (lf 16577847527)) (lf 3457297)) (node (node (lf 15503515783) (lf 1008918478260535372) (lf 15503515783) (lf 15503515783)) (node (lf 114912724033677) (lf 936845488911941644) (lf 114912724033677) (lf 114912724033677)) (lf 132507057627309) (lf 3539277)) (node (node (lf 16174817457) (lf 9150503900445091135552) (lf 16174817457) (lf 16174817457)) (node (lf 974871) (lf 140748495519780) (lf 974871) (lf 974871)) (lf 8255348851) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 11289920813158002606098) (lf 9150512907644345892928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023641) (lf 104465417109552) (lf 2023641) (lf 2023641)) (lf 16577880243)) (node (node (lf 13624254603) (lf 1080971125838446656) (lf 13624254603) (lf 13624254603)) (node (lf 16711688377) (lf 114358336774152) (lf 16711688377) (lf 16711688377)) (node (lf 123709622460577) (lf 1062946276330930224) (lf 123709622460577) (lf 123709622460577)) (lf 16980599019)) (node (node (lf 31337759285257) (lf 7822284261949826400280) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670170696942895236) (lf 14966833212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1153055660998295662) (lf 1908841) (lf 1908841)) (lf 3277077)) (node (node (lf 11208532105) (lf 1008919577772163150) (lf 11208532105) (lf 11208532105)) (node (lf 1062963875027697804) (lf 114361961119756) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9298240007368016167116) (lf 3490127))) (node (node (node (lf 1089541) (lf 927831143637172248) (lf 1089541) (lf 1089541)) (node (lf 16443187349) (lf 9150503904843137646664) (lf 16443187349) (lf 16443187349)) (node (lf 6510288969) (lf 17181179964) (lf 6510288969) (lf 6510288969)) (lf 139104933028053)) (node (node (lf 113259295359110) (lf 1008918479804039244) (lf 113259295359110) (lf 113259295359110)) (node (lf 21206925373) (lf 14966439996) (lf 21206925373) (lf 21206925373)) (node (lf 1876163) (lf 104465953161272) (lf 1876163) (lf 1876163)) (lf 140754468946156)) (node (node (lf 7969822190145161576596) (lf 9150503878454858579992) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729259986953) (lf 140753462091886) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803301) (lf 3309861)) (node (node (lf 15637880969) (lf 7600923349557583544374) (lf 15637880969) (lf 15637880969)) (node (lf 131405532684431) (lf 114360216305700) (lf 131405532684431) (lf 131405532684431)) (lf 132507192058063) (lf 3440993))) (node (node (node (lf 11074117765) (lf 107215270019136) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669491) (lf 9298276015816687157320) (lf 135802102669491) (lf 135802102669491)) (node (lf 9150593986187708924056) (lf 1099009161700474990) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 16712130791)) (node (node (lf 46730922074131) (lf 1080987066810892384) (lf 46730922074131) (lf 46730922074131)) (node (lf 141300197744801) (lf 14966833312) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047258149) (lf 17181573180) (lf 7047258149) (lf 7047258149)) (lf 141303956119745)) (node (node (lf 12953329817) (lf 9298275989428408090648) (lf 12953329817) (lf 12953329817)) (node (lf 8560226109437932765320) (lf 936838891573641224) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726091) (lf 3277113)) (node (node (lf 95119232770189) (lf 9298077847537477845046) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322191048) (lf 13959807036) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1657386792527921200) (lf 3195245))) (node (node (node (lf 1677795335) (lf 954870335600754742) (lf 1677795335) (lf 1677795335)) (node (lf 66524279136281) (lf 9298113889528636407886) (lf 66524279136281) (lf 66524279136281)) (node (lf 137453853360330) (lf 936845490656772134) (lf 137453853360330) (lf 137453853360330)) (lf 141303956300021)) (node (node (lf 1745045) (lf 1008900884732313624) (lf 1745045) (lf 1745045)) (node (lf 46734143692805) (lf 116009885728810) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003074085041038983332) (lf 140751448604740) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3449251)) (node (node (lf 1315106069256880132) (lf 1116998272247857216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249124504285601153092) (lf 1098992667415445512) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104396091627) (lf 3342661)) (node (node (lf 7449436199) (lf 7527172407557188288576) (lf 7449436199) (lf 7449436199)) (node (lf 102762974708232082422267924) (lf 1071986463216615532) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 132507057660081) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 1466515) (lf 9150539929242110165056) (lf 1466515) (lf 1466515)) (node (lf 1728663) (lf 1062946279820984368) (lf 1728663) (lf 1728663)) (lf 68727329415253)) (node (node (lf 909820592747806859) (lf 954873083104755784) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953526425) (lf 122605077102604) (lf 12953526425) (lf 12953526425)) (node (lf 1013431976446263456) (lf 936856486444302384) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 2072701)) (node (node (lf 10330573028832560988180) (lf 9298023787849274884120) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 6912811079) (lf 14161674430) (lf 6912811079) (lf 6912811079)) (lf 66528037642313) (lf 3473689)) (node (node (lf 15637815463) (lf 1008922876307046484) (lf 15637815463) (lf 15637815463)) (node (lf 1504262753983479878) (lf 1153055654421626892) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 9298226494919463764140) (lf 3424597))) (node (node (node (lf 4630585349) (lf 1008913529116033048) (lf 4630585349) (lf 4630585349)) (node (lf 134152768077972) (lf 8855365006862502707272) (lf 134152768077972) (lf 134152768077972)) (node (lf 5973286937) (lf 140750643003460) (lf 5973286937) (lf 5973286937)) (lf 139104664461525)) (node (node (lf 113259295359110) (lf 954876383787122766) (lf 113259295359110) (lf 113259295359110)) (node (lf 12953575607) (lf 129757338517612) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 140750240546872) (lf 1892547) (lf 1892547)) (lf 25636585590)) (node (node (lf 221203) (lf 8855364980474223640600) (lf 221203) (lf 221203)) (node (lf 12101460469257547055112) (lf 78074452869128) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16712016101) (lf 3162411)) (node (node (lf 1044936279761125512) (lf 9298023804341949300790) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8781650092566125265038) (lf 114360618958890) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 131957436268750) (lf 3539297))) (node (node (node (lf 1105927) (lf 123156846370912) (lf 1105927) (lf 1105927)) (node (lf 105015642841255) (lf 8265096220299510841420) (lf 105015642841255) (lf 105015642841255)) (node (lf 680011) (lf 8560118002699601379364) (lf 680011) (lf 680011)) (lf 1117028513516142774)) (node (node (lf 1243039678253408260) (lf 1135030262339436640) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 141300197630113) (lf 17181597856) (lf 141300197630113) (lf 141300197630113)) (node (lf 7852564517) (lf 140753461166140) (lf 7852564517) (lf 7852564517)) (lf 1157563659344150720)) (node (node (lf 123158188531864) (lf 927841590339813430) (lf 123158188531864) (lf 123158188531864)) (node (lf 1663051) (lf 936845488643506184) (lf 1663051) (lf 1663051)) (lf 16040943787) (lf 3244349)) (node (node (lf 130304007577765) (lf 9150512902146787754038) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898653896) (lf 13960200334) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507192107185) (lf 3285391))) (node (node (node (lf 10268778631) (lf 1008913531129298998) (lf 10268778631) (lf 10268778631)) (node (lf 12953526455) (lf 9298276019115222040654) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 140751448358950) (lf 6241820749) (lf 6241820749)) (lf 141303956054201)) (node (node (lf 3691192343) (lf 7084369463003828371480) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115941660810297348) (lf 1044951123436044330) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1062977069367787624) (lf 7047274535) (lf 7047274535)) (lf 3178761)) (node (node (lf 1876133) (lf 954873083708735560) (lf 1876133) (lf 1876133)) (node (lf 12249124504285601103884) (lf 1153055654153191432) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 139104127639725) (lf 3424585)) (node (node (lf 532529) (lf 8855337980866691924032) (lf 532529) (lf 532529)) (node (lf 1098997070630109332) (lf 140753864081524) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 141303419117745) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 819744752580083736) (lf 1138823) (lf 1138823)) (node (lf 16308920467) (lf 9298167925027583557696) (lf 16308920467) (lf 16308920467)) (node (lf 2023623) (lf 101165807665208) (lf 2023623) (lf 2023623)) (lf 13724936103172250681444)) (node (node (lf 1207006482449645572) (lf 1080973872671359048) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16845889715) (lf 140751649472524) (lf 16845889715) (lf 16845889715)) (node (lf 843877) (lf 1071971072335527984) (lf 843877) (lf 843877)) (lf 14020088513050675216444)) (node (node (lf 88520954929289) (lf 8265042148516679974936) (lf 88520954929289) (lf 88520954929289)) (node (lf 15503794375) (lf 140751649931332) (lf 15503794375) (lf 15503794375)) (lf 13282196226605860044872) (lf 3408159)) (node (node (lf 11879620745) (lf 1080987067414872160) (lf 11879620745) (lf 11879620745)) (node (lf 1504262753983479878) (lf 10738581564) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 62129856929871) (lf 3359063))) (node (node (node (lf 2483200005) (lf 1135014318682636312) (lf 2483200005) (lf 2483200005)) (node (lf 31339772796967) (lf 8855392028460266979400) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885013) (lf 134154378543220) (lf 16711885013) (lf 16711885013)) (lf 9298276040563618513108)) (node (node (lf 18254004236) (lf 1135020368882270286) (lf 18254004236) (lf 18254004236)) (node (lf 175926223011896) (lf 950352989795991572) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925283) (lf 1153051259327840312) (lf 1925283) (lf 1925283)) (lf 141304224751857)) (node (node (lf 10738630796) (lf 8855392002071987912728) (lf 10738630796) (lf 10738630796)) (node (lf 114912455614601) (lf 792721504474628104) (lf 114912455614601) (lf 114912455614601)) (lf 16712016073) (lf 3162419)) (node (node (lf 1342130965958639626) (lf 8265042165009354391606) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132505178595533) (lf 104465416962096) (lf 132505178595533) (lf 132505178595533)) (lf 62129856946281) (lf 3260771))) (node (node (node (lf 11208302727) (lf 136350985551907) (lf 11208302727) (lf 11208302727)) (node (lf 7010591510958326464662) (lf 8855446073854818779212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 140750240383012) (lf 614427) (lf 614427)) (lf 66528440295481)) (node (node (lf 1220755) (lf 1135043456478969976) (lf 1220755) (lf 1220755)) (node (lf 1153027619828400288) (lf 140751649669156) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15638241477) (lf 127557309022312) (lf 15638241477) (lf 15638241477)) (lf 3187075)) (node (node (lf 417827) (lf 1116992774689718326) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 1062924286098374664) (lf 13758980235) (lf 13758980235)) (lf 1941613) (lf 3440961)) (node (node (lf 1062946280693907620) (lf 9150539923744552026166) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728707) (lf 140750642856004) (lf 1728707) (lf 1728707)) (lf 141303419363537) (lf 3457393))) (node (node (node (lf 110511187370117) (lf 900827140743299136) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953526455) (lf 9150666041026793046100) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 140751448391722) (lf 1827023) (lf 1827023)) (lf 9187586568371679461560)) (node (node (lf 10268893331) (lf 7822239225953552613400) (lf 10268893331) (lf 10268893331)) (node (lf 112713432342661) (lf 140751649718314) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 140753327751276) (lf 16577798375) (lf 16577798375)) (lf 3293453)) (node (node (lf 10847144912192639614982) (lf 1135017068803883080) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 140747018960908) (lf 112713566560397) (lf 112713566560397)) (lf 132507057823917) (lf 3391821)) (node (node (lf 12953460909) (lf 7822338327135587500096) (lf 12953460909) (lf 12953460909)) (node (lf 729111) (lf 792723705108496420) (lf 729111) (lf 729111)) (lf 9445818464106941382832) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 900809545872900120) (lf 1335435) (lf 1335435)) (node (lf 12013838485) (lf 7600977402648716738632) (lf 12013838485) (lf 12013838485)) (node (lf 6510288981) (lf 140749837697080) (lf 6510288981) (lf 6510288981)) (lf 16712114419)) (node (node (lf 13758472325) (lf 1135017070347386952) (lf 13758472325) (lf 13758472325)) (node (lf 16778772658) (lf 116009886400554) (lf 16778772658) (lf 16778772658)) (node (lf 106994141370981130044981282) (lf 1153052358302613552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139105067245805)) (node (node (lf 101715631349897) (lf 7600977376260437671960) (lf 101715631349897) (lf 101715631349897)) (node (lf 15503777927) (lf 17181696208) (lf 15503777927) (lf 15503777927)) (lf 16175145191) (lf 3522847)) (node (node (lf 15637717129) (lf 1135039059036438640) (lf 15637717129) (lf 15637717129)) (node (lf 131405666967695) (lf 129753110659180) (lf 131405666967695) (lf 131405666967695)) (lf 7584211023) (lf 3391835))) (node (node (node (lf 10000343173) (lf 107214598930486) (lf 10000343173) (lf 10000343173)) (node (lf 93696104703966975552176150) (lf 9150593976835685220424) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272217) (lf 140753058922600) (lf 15101272217) (lf 15101272217)) (lf 974963)) (node (node (lf 3422724115) (lf 1080980471888609364) (lf 3422724115) (lf 3422724115)) (node (lf 106115691389089) (lf 122607358967856) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 114362363183164) (lf 1876069) (lf 1876069)) (lf 141304224686273)) (node (node (lf 19193348118) (lf 9150593950447406153752) (lf 19193348118) (lf 19193348118)) (node (lf 128106595131529) (lf 1044923083607834632) (lf 128106595131529) (lf 128106595131529)) (lf 7315742763) (lf 3424567)) (node (node (lf 1053936882281627786) (lf 7822338321638029361206) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085556937) (lf 114361155829810) (lf 123709085556937) (lf 123709085556937)) (lf 1657386792662171752) (lf 3228009))) (node (node (node (lf 13355835527) (lf 138550009159804) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 9298239989218691383372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1153049058962374692) (lf 2056415) (lf 2056415)) (lf 13872496543863466033208)) (node (node (lf 14295441557) (lf 900814493675225112) (lf 14295441557) (lf 14295441557)) (node (lf 1630403) (lf 140751649685542) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 140753327603820) (lf 15906676901) (lf 15906676901)) (lf 3260675)) (node (node (lf 1466531) (lf 927847087897952320) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 1153029265873731592) (lf 1679437) (lf 1679437)) (lf 110016824881924623630630988) (lf 3195205)) (node (node (lf 1062946280693858444) (lf 9298167919530025418806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327135043605) (lf 134154378395764) (lf 64327135043605) (lf 64327135043605)) (lf 132507057856721) (lf 3178869))) (node (node (node (lf 1138699) (lf 954870336271843392) (lf 1138699) (lf 1138699)) (node (lf 16711622839) (lf 9298240000213807661152) (lf 16711622839) (lf 16711622839)) (node (lf 193520556802136) (lf 936849889374437424) (lf 193520556802136) (lf 193520556802136)) (lf 1024123)) (node (node (lf 12282159239) (lf 9297978751853001097240) (lf 12282159239) (lf 12282159239)) (node (lf 117111747289221) (lf 140752455073840) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1153052362060709992) (lf 16040911015) (lf 16040911015)) (lf 3522833)) (node (node (lf 127005875298439) (lf 1080976072298594380) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306155323533) (lf 1153018271025725452) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590605) (lf 3359055)) (node (node (lf 131954281685164) (lf 9298077853035035983936) (lf 131954281685164) (lf 131954281685164)) (node (lf 12618104419557378146326) (lf 114360350670886) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 7852679219) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 1499315) (lf 9298086860234290741312) (lf 1499315) (lf 1499315)) (node (lf 1777815) (lf 882802294725836848) (lf 1777815) (lf 1777815)) (lf 16846315699)) (node (node (lf 11476787339) (lf 1116999922857476160) (lf 11476787339) (lf 11476787339)) (node (lf 1515673) (lf 116012436488200) (lf 1515673) (lf 1515673)) (node (lf 141302345441441) (lf 140749300006960) (lf 141302345441441) (lf 141302345441441)) (lf 2072827)) (node (node (lf 48932092846089) (lf 8265006119719660945432) (lf 48932092846089) (lf 48932092846089)) (node (lf 8412670172895966150788) (lf 17180549180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642343) (lf 3375385)) (node (node (lf 15637733541) (lf 1080977171810222158) (lf 15637733541) (lf 15637733541)) (node (lf 1062962225558880396) (lf 936856484028383244) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9298240007368016167084) (lf 3539279))) (node (node (node (lf 872488965) (lf 927848735823216664) (lf 872488965) (lf 872488965)) (node (lf 16443023509) (lf 9298077857433082495048) (lf 16443023509) (lf 16443023509)) (node (lf 8120967257) (lf 13960200352) (lf 8120967257) (lf 8120967257)) (lf 16980582645)) (node (node (lf 113259295359110) (lf 1080976073842098252) (lf 113259295359110) (lf 113259295359110)) (node (lf 173731159212093) (lf 14966833294) (lf 173731159212093) (lf 173731159212093)) (node (lf 1876131) (lf 882806686598266936) (lf 1876131) (lf 1876131)) (lf 139105000128748)) (node (node (lf 7969822186296669536392) (lf 9298077831044803428376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57730333745221) (lf 936825697433911304) (lf 57730333745221) (lf 57730333745221)) (lf 132506789388489) (lf 3326245)) (node (node (lf 828759099600830600) (lf 7822284278442500816950) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8781650092566125297862) (lf 140748495372324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1080995317913796814) (lf 3473761))) (node (node (node (lf 13221601413) (lf 112163273670732) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 7822347340931912024140) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 140753461575790) (lf 761931) (lf 761931)) (lf 16712130743)) (node (node (lf 46730922074117) (lf 1080987068958376032) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115288670369) (lf 14161674400) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852630117) (lf 140753058463804) (lf 7852630117) (lf 7852630117)) (lf 141303419248833)) (node (node (lf 15100813465) (lf 864791195556511798) (lf 15100813465) (lf 15100813465)) (node (lf 8560262138234951729288) (lf 936839991085285384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726059) (lf 3326265)) (node (node (lf 130303739125925) (lf 7822347328837284118582) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118984) (lf 129751902421052) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107241) (lf 3244397))) (node (node (node (lf 1677795333) (lf 1008906378532012067) (lf 1677795333) (lf 1677795333)) (node (lf 66524816023577) (lf 9298167932724164952142) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321749) (lf 1062940778772791334) (lf 6510321749) (lf 6510321749)) (lf 141303956283625)) (node (node (lf 14295408773) (lf 1080958478770372632) (lf 14295408773) (lf 14295408773)) (node (lf 55531042086981) (lf 116011228807210) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 9003056050843736145988) (lf 7449944167) (lf 7449944167)) (lf 3514795)) (node (node (lf 1315106069256880132) (lf 1135012670757371968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249052438445024641036) (lf 140751448113160) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 132507057873101) (lf 3211591)) (node (node (lf 166033638162474) (lf 7600959383852160712768) (lf 166033638162474) (lf 166033638162474)) (node (lf 134704470204565) (lf 140753327210604) (lf 134704470204565) (lf 134704470204565)) (lf 141303419314385) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 1990835) (lf 9298113881832055013440) (lf 1990835) (lf 1990835)) (node (lf 1827015) (lf 1071953479075741744) (lf 1827015) (lf 1827015)) (lf 68727597867093)) (node (node (lf 1155085) (lf 954873085252239432) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 1004393985764278284) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564909216) (lf 1153029268558086192) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 68727732084845)) (node (node (lf 10330573028832560988168) (lf 7527172385566955733016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 6912860231) (lf 17181597886) (lf 6912860231) (lf 6912860231)) (lf 13282196226605860044900) (lf 3490073)) (node (node (lf 15637880999) (lf 1080980470345105492) (lf 15637880999) (lf 15637880999)) (node (lf 183623744045126) (lf 90170692059172) (lf 183623744045126) (lf 183623744045126)) (lf 9298240007367613317292) (lf 3473749))) (node (node (node (lf 1409392645) (lf 1080953530968047640) (lf 1409392645) (lf 1409392645)) (node (lf 134152365310100) (lf 9150512912042392404040) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901657) (lf 127557308776552) (lf 8120901657) (lf 8120901657)) (lf 16980549861)) (node (node (lf 3288440841) (lf 1008919579315667022) (lf 3288440841) (lf 3288440841)) (node (lf 12886466742) (lf 130856850145390) (lf 12886466742) (lf 12886466742)) (node (lf 1892515) (lf 936856486981173304) (lf 1892515) (lf 1892515)) (lf 25636585582)) (node (node (lf 221195) (lf 9150512885654113337368) (lf 221195) (lf 221195)) (node (lf 12101532535098123534344) (lf 114358739861512) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 136905372803273) (lf 3244331)) (node (node (lf 1044936280432230536) (lf 7527172402059630149686) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8781650092016033906830) (lf 140748898025514) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 131957436235982) (lf 3162467))) (node (node (node (lf 2617319431) (lf 123158389948512) (lf 2617319431) (lf 2617319431)) (node (lf 105015642841239) (lf 8855392030659290234956) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007699) (lf 1062939679261163556) (lf 1007699) (lf 1007699)) (lf 2039929)) (node (node (lf 10268876947) (lf 1135030264486920288) (lf 10268876947) (lf 10268876947)) (node (lf 869299194036617376) (lf 17181696160) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778560549) (lf 140753863868476) (lf 6778560549) (lf 6778560549)) (lf 1157563658807279808)) (node (node (lf 303139) (lf 954863188104085558) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 936846588155150344) (lf 5302231115) (lf 5302231115)) (lf 16846250155) (lf 3277117)) (node (node (lf 130304007577741) (lf 9298086854736732602422) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 130854635552878) (lf 1728595) (lf 1728595)) (lf 141303419363561) (lf 3375473))) (node (node (node (lf 110511187370119) (lf 1080963977066709046) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515703) (lf 8855446078252865290324) (lf 1515703) (lf 1515703)) (node (lf 8389369941) (lf 936845490925207594) (lf 8389369941) (lf 8389369941)) (lf 9445854497302812360920)) (node (node (lf 188435) (lf 7379517368183718068248) (lf 188435) (lf 188435)) (node (lf 97926681115943859833552900) (lf 1062965521945559082) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 1071984268622545000) (lf 7449927751) (lf 7449927751)) (lf 3293449)) (node (node (lf 11611185285) (lf 1008916279237279816) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323595) (lf 87970460827660) (lf 130306155323595) (lf 130306155323595)) (lf 130307900154029) (lf 3457353)) (node (node (lf 7583834161) (lf 9150485886046581620800) (lf 7583834161) (lf 7583834161)) (node (lf 1098995421161226388) (lf 114359947919380) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445818464107210014896) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 878301993096364056) (lf 1335431) (lf 1335431)) (node (lf 12416606373) (lf 9150666030031676768320) (lf 12416606373) (lf 12416606373)) (node (lf 1630359) (lf 114361558630456) (lf 1630359) (lf 1630359)) (lf 13724936101522781798484)) (node (node (lf 11610988683) (lf 1080973874818842696) (lf 11610988683) (lf 11610988683)) (node (lf 16845889707) (lf 14966587534) (lf 16845889707) (lf 16845889707)) (node (lf 876647) (lf 140751448440880) (lf 876647) (lf 876647)) (lf 14020088513050138345532)) (node (node (lf 88520954912905) (lf 8855337958876459368472) (lf 88520954912905) (lf 88520954912905)) (node (lf 13490512007) (lf 140752455237700) (lf 13490512007) (lf 13490512007)) (lf 13282196226605860028488) (lf 3440927)) (node (node (lf 15637815461) (lf 1117015864433901664) (lf 15637815461) (lf 15637815461)) (node (lf 114912858300615) (lf 12751995022) (lf 114912858300615) (lf 114912858300615)) (lf 7584211047) (lf 3408215))) (node (node (node (lf 4630683653) (lf 100067101294627) (lf 4630683653) (lf 4630683653)) (node (lf 31339772698647) (lf 9150539933640156676168) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368537) (lf 17181573280) (lf 14564368537) (lf 14564368537)) (lf 2023543)) (node (node (lf 18254004232) (lf 1008922875703066708) (lf 18254004232) (lf 18254004232)) (node (lf 175926223011888) (lf 140751649538068) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990851) (lf 13960200252) (lf 1990851) (lf 1990851)) (lf 141304224751841)) (node (node (lf 1310868) (lf 9150539907251877609496) (lf 1310868) (lf 1310868)) (node (lf 119311039013061) (lf 87970057519112) (lf 119311039013061) (lf 119311039013061)) (lf 9150666052579048063176) (lf 3195187)) (node (node (lf 11611234443) (lf 8855337975369133785142) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573321) (lf 114361021612080) (lf 123709085573321) (lf 123709085573321)) (lf 62129856946225) (lf 3309923))) (node (node (node (lf 13355786375) (lf 136350985904248) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925158) (lf 9150593979034708475980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007643) (lf 936856485638996004) (lf 1007643) (lf 1007643)) (lf 66528306077753)) (node (node (lf 14295408787) (lf 1135043458626453624) (lf 14295408787) (lf 14295408787)) (node (lf 565315) (lf 950352991003951142) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 129756332277868) (lf 15638241445) (lf 15638241445)) (lf 3219847)) (node (node (lf 1351843) (lf 1135007173199233078) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 140746615652360) (lf 15772278987) (lf 15772278987)) (lf 68727060930661) (lf 3506497)) (node (node (lf 8707655931444491223180) (lf 9298113876334496874550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1990867) (lf 127557308629096) (lf 1990867) (lf 1990867)) (lf 141303419363505) (lf 3482023))) (node (node (node (lf 13490004101) (lf 918839888039215168) (lf 13490004101) (lf 13490004101)) (node (lf 106115288719513) (lf 9298239993616737894484) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 1153049059365027882) (lf 1843297) (lf 1843297)) (lf 9445854497302006923448)) (node (node (lf 10268893319) (lf 8264961083723387158552) (lf 10268893319) (lf 10268893319)) (node (lf 125908377215173) (lf 122608298623024) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 140753461969006) (lf 15638257863) (lf 15638257863)) (lf 3375377)) (node (node (lf 12282290311) (lf 927853684967718988) (lf 12282290311) (lf 12282290311)) (node (lf 130305886871693) (lf 114359947853836) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091597) (lf 3440973)) (node (node (lf 16174686381) (lf 8265060184905422045248) (lf 16174686381) (lf 16174686381)) (node (lf 974919) (lf 114360216453156) (lf 974919) (lf 974919)) (lf 9445818463007429755056) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 900827138058944536) (lf 1597579) (lf 1597579)) (node (lf 16443138213) (lf 7822338331533634011208) (lf 16443138213) (lf 16443138213)) (node (lf 5973385289) (lf 12751994940) (lf 5973385289) (lf 5973385289)) (lf 16980549875)) (node (node (lf 13758734477) (lf 954875282128011340) (lf 13758734477) (lf 13758734477)) (node (lf 16778772650) (lf 122606956167210) (lf 16778772650) (lf 16778772650)) (node (lf 1892581) (lf 1153055656837546032) (lf 1892581) (lf 1892581)) (lf 141304224719085)) (node (node (lf 119307817394313) (lf 7822338305145354944536) (lf 119307817394313) (lf 119307817394313)) (node (lf 1646665) (lf 140753327775852) (lf 1646665) (lf 1646665)) (lf 136904835915977) (lf 3178789)) (node (node (lf 12416589961) (lf 1135043457082949752) (lf 12416589961) (lf 12416589961)) (node (lf 131405532717255) (lf 130852622286958) (lf 131405532717255) (lf 131405532717255)) (lf 909419) (lf 3318163))) (node (node (node (lf 11074084997) (lf 105564659515427) (lf 11074084997) (lf 11074084997)) (node (lf 11437512781245968597014) (lf 9298167929425630068808) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16711885001) (lf 1071986464424575084) (lf 16711885001) (lf 16711885001)) (lf 974951)) (node (node (lf 12013707411) (lf 1117009268907638868) (lf 12013707411) (lf 12013707411)) (node (lf 141300197744825) (lf 122607895838776) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 1062957271447273532) (lf 7315726437) (lf 7315726437)) (lf 141304224555201)) (node (node (lf 19193348118) (lf 9298167903037351002136) (lf 19193348118) (lf 19193348118)) (node (lf 128107132035209) (lf 1062937482117349384) (lf 128107132035209) (lf 128107132035209)) (lf 7449960491) (lf 3506487)) (node (node (lf 97318390292645) (lf 8265060179407863906358) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579145) (lf 140749434896434) (lf 132505178579145) (lf 132505178579145)) (lf 13577312605488510992432) (lf 3260777))) (node (node (node (lf 11208417415) (lf 138551552737404) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 9298276018015710412876) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1153051257985663012) (lf 1728715) (lf 1728715)) (lf 113643491687329514818043960)) (node (node (lf 117108257235077) (lf 918828892184739864) (lf 117108257235077) (lf 117108257235077)) (node (lf 1663171) (lf 950356289807319082) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 140753461821550) (lf 16443547845) (lf 16443547845)) (lf 3285391)) (node (node (lf 1351717) (lf 954868685662224448) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 1044949471886901256) (lf 59928551710789) (lf 59928551710789)) (lf 13429788193594314408036) (lf 3227973)) (node (node (lf 3288686631) (lf 9150666024534118629430) (lf 3288686631) (lf 3288686631)) (node (lf 102762974726248130400632900) (lf 17181573262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507057856689) (lf 3195253))) (node (node (node (lf 2885787659) (lf 1008911880586788928) (lf 2885787659) (lf 2885787659)) (node (lf 136901614297241) (lf 9298276029010826690656) (lf 136901614297241) (lf 136901614297241)) (node (lf 23623114844) (lf 8781478938181588418608) (lf 23623114844) (lf 23623114844)) (lf 8389615731)) (node (node (lf 819738705199775878) (lf 7379562404179991855128) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8412670172896167502018) (lf 122608298688568) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 1153055660595642472) (lf 16577781927) (lf 16577781927)) (lf 3178773)) (node (node (lf 1035927981061849222) (lf 1117004869317623884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 114358605021196) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573) (lf 3408207)) (node (node (lf 1466419) (lf 7822347334334842257472) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 114360619106346) (lf 1777875) (lf 1777875)) (lf 16577896691) (lf 3441021))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 12282388627) (lf 8265096213702441074752) (lf 12282388627) (lf 12282388627)) (node (lf 1728711) (lf 114361021759536) (lf 1728711) (lf 1728711)) (lf 9224480056519836713138)) (node (node (lf 13624270987) (lf 1135014321366990912) (lf 13624270987) (lf 13624270987)) (node (lf 2039993) (lf 122609506254856) (lf 2039993) (lf 2039993)) (node (lf 141302345375905) (lf 114361961414704) (lf 141302345375905) (lf 141302345375905)) (lf 2056435)) (node (node (lf 10330428896601853558792) (lf 8855301930079440338968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630279) (lf 17181597756) (lf 1630279) (lf 1630279)) (lf 62129454227529) (lf 3408153)) (node (node (lf 12416589991) (lf 1117005968829251662) (lf 12416589991) (lf 12416589991)) (node (lf 1062963875027648652) (lf 1153029266142167052) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8855504637150434525356) (lf 3375445))) (node (node (node (lf 1409359877) (lf 954870333587488792) (lf 1409359877) (lf 1409359877)) (node (lf 101167016476820) (lf 7822347338732888768584) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510288921) (lf 114362363936836) (lf 6510288921) (lf 6510288921)) (lf 16712114405)) (node (node (lf 13825597578) (lf 1117004870861127756) (lf 13825597578) (lf 13825597578)) (node (lf 21207416893) (lf 14161674382) (lf 21207416893) (lf 21207416893)) (node (lf 1925351) (lf 114361557811256) (lf 1925351) (lf 1925351)) (lf 140754468897004)) (node (node (lf 7969822190145161576584) (lf 7822347312344609701912) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57729259970569) (lf 1152998479547695112) (lf 57729259970569) (lf 57729259970569)) (lf 16175145189) (lf 3162407)) (node (node (lf 1044936280432230564) (lf 8265006136212335362102) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8191291231262545068174) (lf 114360350523430) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 131957436268774) (lf 3490145))) (node (node (node (lf 13221666949) (lf 116559776604244) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091735) (lf 9150512914241415659596) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007709) (lf 140753864228980) (lf 1007709) (lf 1007709)) (lf 16577880247)) (node (node (lf 1243006692703223812) (lf 1117015863829921888) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 141300197695665) (lf 14966980768) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693637) (lf 1071986461069115452) (lf 7315693637) (lf 7315693637)) (lf 1157563659344281824)) (node (node (lf 15101075617) (lf 900819992575541302) (lf 15101075617) (lf 15101075617)) (node (lf 8560262142083443769480) (lf 936842190108573704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846282987) (lf 3178813)) (node (node (lf 130303739125901) (lf 8265069186607118663734) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670284) (lf 130851414065212) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 141303419363565) (lf 3309933))) (node (node (node (lf 4899151881) (lf 1008906383028650038) (lf 4899151881) (lf 4899151881)) (node (lf 1405158271937331224) (lf 9150666037728258162766) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510321741) (lf 140748628918310) (lf 6510321741) (lf 6510321741)) (lf 141303956283609)) (node (node (lf 1237015) (lf 1116987275789402136) (lf 1237015) (lf 1237015)) (node (lf 46734412128261) (lf 950367284923760682) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 1153051260133146692) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 1417381) (lf 918844286689706056) (lf 1417381) (lf 1417381)) (node (lf 12249124496039062568972) (lf 1153049057083326472) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132507057873069) (lf 3375433)) (node (node (lf 166033638162470) (lf 7822320312737077985344) (lf 166033638162470) (lf 166033638162470)) (node (lf 1098997070630109380) (lf 1099009160492515438) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 141303419314353) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 94568939978776) (lf 1335429) (lf 1335429)) (node (lf 16308920467) (lf 8855446067257749012544) (lf 16308920467) (lf 16308920467)) (node (lf 2023647) (lf 140749300826160) (lf 2023647) (lf 2023647)) (lf 66528306045013)) (node (node (lf 5167489035) (lf 1008916278633300040) (lf 5167489035) (lf 5167489035)) (node (lf 16711622809) (lf 950352989259120652) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564843680) (lf 1044949474571255856) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 68727329366077)) (node (node (lf 10330573028832560971784) (lf 7600959361861928157208) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 98531217785703672605851654) (lf 17181696190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13282160193960349040712) (lf 3522841)) (node (node (lf 15637733513) (lf 1117009267364134996) (lf 15637733513) (lf 15637733513)) (node (lf 183625824460874) (lf 96767761825840) (lf 183625824460874) (lf 183625824460874)) (lf 1957999) (lf 3490133))) (node (node (node (lf 2483134469) (lf 1080971123154092056) (lf 2483134469) (lf 2483134469)) (node (lf 134152767963284) (lf 9298086864632337252424) (lf 134152767963284) (lf 134152767963284)) (node (lf 15101272277) (lf 129756332032108) (lf 15101272277) (lf 15101272277)) (lf 16980549845)) (node (node (lf 18253709320) (lf 1080977173353726030) (lf 18253709320) (lf 18253709320)) (node (lf 1581121) (lf 17181597838) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1153029269094957112) (lf 1990891) (lf 1990891)) (lf 25636552814)) (node (node (lf 10805747853) (lf 9298086838244058185752) (lf 10805747853) (lf 10805747853)) (node (lf 12101532535098123517960) (lf 140747018928136) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16712081641) (lf 3309867)) (node (node (lf 1044936280432214152) (lf 7600959378354602573878) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912858317001) (lf 828759097989333040) (lf 114912858317001) (lf 114912858317001)) (lf 131407344877774) (lf 3195235))) (node (node (node (lf 9597689991) (lf 131952939393136) (lf 9597689991) (lf 9597689991)) (node (lf 135802505322675) (lf 9150539935839179931724) (lf 135802505322675) (lf 135802505322675)) (node (lf 679963) (lf 140748494700580) (lf 679963) (lf 679963)) (lf 66528440393833)) (node (node (lf 10268876947) (lf 1117024662070427760) (lf 10268876947) (lf 10268876947)) (node (lf 1153027620231119024) (lf 950352990869733412) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 114362364182596) (lf 15906709733) (lf 15906709733)) (lf 1157561459784024256)) (node (node (lf 319523) (lf 1008906383632629814) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 936849886690082824) (lf 13893214411) (lf 13893214411)) (lf 15772246187) (lf 3350935)) (node (node (lf 130303739076749) (lf 8265096208204882935862) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 17181425806) (lf 696403) (lf 696403)) (lf 132507192074449) (lf 3408241))) (node (node (node (lf 13490004103) (lf 1080971125167358006) (lf 13490004103) (lf 13490004103)) (node (lf 12416639129) (lf 9150593983432754987092) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 140748897353770) (lf 8389369933) (lf 8389369933)) (lf 9445854497302812360888)) (node (node (lf 188423) (lf 7527091320773662916632) (lf 188423) (lf 188423)) (node (lf 117111747322053) (lf 1071972721200316458) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 140753059315816) (lf 7449927719) (lf 7449927719)) (lf 3178765)) (node (node (lf 15369347237) (lf 1080973873275338824) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 78074721304588) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091621) (lf 3539273)) (node (node (lf 925745) (lf 9298059838636526469184) (lf 925745) (lf 925745)) (node (lf 729159) (lf 936845489448812564) (lf 729159) (lf 729159)) (lf 8892402629997261095088) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 864780748853870616) (lf 1597575) (lf 1597575)) (node (lf 12416606357) (lf 9298239982621621616704) (lf 12416606357) (lf 12416606357)) (node (lf 2023575) (lf 1062950677867495480) (lf 2023575) (lf 2023575)) (lf 13724936103172250566740)) (node (node (lf 13758472331) (lf 1117002669690388552) (lf 13758472331) (lf 13758472331)) (node (lf 16845791403) (lf 122606553514020) (lf 16845791403) (lf 16845791403)) (node (lf 942183) (lf 1153049059767681072) (lf 942183) (lf 942183)) (lf 14020088509751603462204)) (node (node (lf 101715631349909) (lf 9150485864056349065240) (lf 101715631349909) (lf 101715631349909)) (node (lf 15503843527) (lf 129756533751916) (lf 15503843527) (lf 15503843527)) (lf 136905372803303) (lf 3473695)) (node (node (lf 12416491657) (lf 1135030262943416416) (lf 12416491657) (lf 12416491657)) (node (lf 114912858300559) (lf 13959954574) (lf 114912858300559) (lf 114912858300559)) (lf 7584211023) (lf 3424599))) (node (node (node (lf 4630814725) (lf 100067102187574) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508519) (lf 9298113886230101524552) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272265) (lf 1062977066146562152) (lf 15101272265) (lf 15101272265)) (lf 991351)) (node (node (lf 149536802701320) (lf 1008922877850550356) (lf 149536802701320) (lf 149536802701320)) (node (lf 175926222979120) (lf 116009886548010) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990819) (lf 129755123646524) (lf 1990819) (lf 1990819)) (lf 141304224751809)) (node (node (lf 1310860) (lf 9298113859841822457880) (lf 1310860) (lf 1310860)) (node (lf 128107132035269) (lf 882793497022201864) (lf 128107132035269) (lf 128107132035269)) (lf 1925227) (lf 3227955)) (node (node (lf 15772000427) (lf 9150485880549023481910) (lf 15772000427) (lf 15772000427)) (node (lf 132505178595529) (lf 1071953477867782192) (lf 132505178595529) (lf 132505178595529)) (lf 62129856913457) (lf 3178857))) (node (node (node (lf 10134610055) (lf 136350985551939) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925142) (lf 9298167931624653324364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388744587329562) (lf 1153029267752779812) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 66528305946681)) (node (node (lf 10268876933) (lf 819749700382408728) (lf 10268876933) (lf 10268876933)) (node (lf 581699) (lf 1004396186532397094) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 17181573310) (lf 16443613413) (lf 16443613413)) (lf 3227907)) (node (node (lf 1368227) (lf 900825490133680192) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 114361961086984) (lf 13893197963) (lf 13893197963)) (lf 62129722662989) (lf 3522881)) (node (node (lf 1062946280693907596) (lf 8855446061760190873654) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728659) (lf 129756331884652) (lf 1728659) (lf 1728659)) (lf 132507191877809) (lf 3506545))) (node (node (node (lf 13490135177) (lf 918841539252813888) (lf 13490135177) (lf 13490135177)) (node (lf 136902151184567) (lf 9298276022413756923988) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556802136) (lf 1153055656434892842) (lf 193520556802136) (lf 193520556802136)) (lf 9445854496202495295672)) (node (node (lf 12282175639) (lf 8855256894083166552088) (lf 12282175639) (lf 12282175639)) (node (lf 117111478853765) (lf 116012436815920) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 140753864622196) (lf 15638257831) (lf 15638257831)) (lf 3408145)) (node (node (lf 15503646887) (lf 954875282731991116) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323589) (lf 140748226920460) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091565) (lf 3457357)) (node (node (lf 132504104607917) (lf 8855355995265201438784) (lf 132504104607917) (lf 132504104607917)) (node (lf 581655) (lf 1098968479770247204) (lf 581655) (lf 581655)) (lf 1990771) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 918823944382414872) (lf 1597587) (lf 1597587)) (node (lf 16443138197) (lf 8265060189303468556360) (lf 16443138197) (lf 16443138197)) (node (lf 8120901717) (lf 13959954492) (lf 8120901717) (lf 8120901717)) (lf 16443662549)) (node (node (lf 918828891447050372) (lf 954875284275494988) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16778674346) (lf 122607358820400) (lf 16778674346) (lf 16778674346)) (node (lf 1925349) (lf 140749434224690) (lf 1925349) (lf 1925349)) (lf 1153060609606975724)) (node (node (lf 6789122479188201341064) (lf 8265060162915189489688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 57729259987013) (lf 140753327874156) (lf 57729259987013) (lf 57729259987013)) (lf 16712016103) (lf 3227941)) (node (node (lf 15637881009) (lf 7379562420672666271798) (lf 15637881009) (lf 15637881009)) (node (lf 113813078204559) (lf 134151157170292) (lf 113813078204559) (lf 113813078204559)) (lf 909391) (lf 3375457))) (node (node (node (lf 13221568645) (lf 105564660326464) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091763) (lf 9150666034429723279432) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564270233) (lf 1099008062188847212) (lf 14564270233) (lf 14564270233)) (lf 974903)) (node (node (lf 945853788350218387) (lf 1135023665269669972) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115691323553) (lf 14966587452) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852597349) (lf 140750642249788) (lf 7852597349) (lf 7852597349)) (lf 141303956250849)) (node (node (lf 2342938) (lf 9150666008041444212760) (lf 2342938) (lf 2342938)) (node (lf 8560262142083443769540) (lf 1098966279136378888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040960235) (lf 3211577)) (node (node (lf 97318390292621) (lf 8855355989767643299894) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 114361558483000) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792662171696) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 927848737836482614) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953558553) (lf 8855392031758801862734) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 1153052357497307172) (lf 2056403) (lf 2056403)) (lf 13872496543862660726840)) (node (node (lf 1220741) (lf 927836091439497240) (lf 1220741) (lf 1220741)) (node (lf 1613893) (lf 950357389318963242) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1044949475913433156) (lf 16443547813) (lf 16443547813)) (lf 3293443)) (node (node (lf 160531180961796) (lf 1008911881190768704) (lf 160531180961796) (lf 160531180961796)) (node (lf 59929625468997) (lf 1062963870396416008) (lf 59929625468997) (lf 59929625468997)) (lf 13429734148749317144652) (lf 3260741)) (node (node (lf 7449485355) (lf 9298239977124063477814) (lf 7449485355) (lf 7449485355)) (node (lf 102762089264516544363790356) (lf 1099005861957632104) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347153) (lf 3277173))) (node (node (node (lf 9597722763) (lf 1008913531800387648) (lf 9597722763) (lf 9597722763)) (node (lf 1581241) (lf 9298276037806919712880) (lf 1581241) (lf 1581241)) (node (lf 23623114840) (lf 1153022671488221232) (lf 23623114840) (lf 23623114840)) (lf 8389615723)) (node (node (lf 1253401) (lf 7527136356769936703512) (lf 1253401) (lf 1253401)) (node (lf 7822338331541218279556) (lf 116012436881464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 1153052362329145452) (lf 15503777959) (lf 15503777959)) (lf 3195157)) (node (node (lf 11879637157) (lf 1135019267827138636) (lf 11879637157) (lf 11879637157)) (node (lf 1062963875027697860) (lf 1062926485121630220) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 130307497500845) (lf 3440975)) (node (node (lf 1378131176212152338) (lf 8265069192104676802624) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1827033) (lf 828759099197292592) (lf 1827033) (lf 1827033)) (lf 16846332147) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p29866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x353a374c0c1027108de37e8b4f00022d2c11b82b116a108de11b8b570dd22d140c281670002055439981bb0a8a152c2f7896105561ca45964733830a2d740b38001169605542dc802d16bd1ca602c81bb094e05f2393c4f10b9a169a387c7e30e951bf60c08b450dd300045a5815503c22cb45b080850a96059c0dd46e78d1e0a9a371c2d9060b0df418246dd86e2118a36cc7f30e651b5608686d38dce1c3a309c461070517e616c83048ac31f2c3ef454185620a8a262c6e10f9112663f9872688ef13140d943498b060c962a0854308c50a9629f85a68497353c11ac24b16ad07fe25c802102f612e40108649009303ec12d400182fe0002016c5450375001605d81fe80032d5c0008b63000a2d7c0168b470a762d140a782a5166206445a7821d169a02ec11981ff0e6e1b643968d6f036500b60008b63000a2d14152802d03222d3c0aa8049032a08745ae8b4d046608d411bc085165908d65988b4d0176053c5428a87037612c42a7854b03fe1cd436a87290692012c5968021017e10541d280aa80932d7c0aa800d008601240dd8b2516b20e1c2a583611ace2d82002cb65005a0012000cb45000208d40ca8b5c846b00b45ab8b51046a1a3c5af8b65000b0b04002423583222d3c2758655097e0a9459884990a220c742b086170fb61b4c0c88b4f0caa12fc1528b3109d61264288831d0ac2185c3ef86dd0ebe143411b82350c12184c1af832516b10d7e16c804909c20c02192c2a516620c742b0802d03222d3c32a84bf0c122a0c54282d505be00d4192831f05da0fec3c987970dd21b8c3cf880707da1bf42fc8b5f06be11dc4c88b650d6a262a2fcc7ad0b6213ac25f814f09b6161c29b849b0bf21aaa37ec02d131d184e1528b3106b6184c5ac82d5006a0bb2309cb57054a2a1416c804909c20c0c1f58433085e16c45b282c10d9d15861ec83db16b2156e16c804909c20c0a24cc02d03222d3c32a84bf054a2cc43dc86d50e921f0c3ee86170c260f641ed849916b20b6402484e1060a0d6c2ad856116bd156e5a882a9055e2d94002c5e103f500065a282a5166200b40c88b4f032a2d7425f865509d600041ec83db16b20b6402484e1060a0c0c1ad831d0a222d443dc87bd0daa1b743e1874316ca1d1c2d885e10baa2d7c5b0868f0a72156a000cb45032a2d742758191169e195425f8609054a2cc454286fd16b20b6402484e10002143428885b1063a0c0c1f58433085e0014134873f0daa1f7430b868b16ca2ce416586d0800b16c415786cf16c900060a787b70f721b4c36a87270dfe0d2400080048dfb06545ae84eb03222d3c32a84bf029e0a9459880350dfa16c428687b70f721b4c36a87270dfe0d24002c00501911bf60ca8b5d005a06445a78655097e1d1c39f86d50fba1bf430b4747969e09a415781fa8dfb00b434586fd16be1a3c5a846fd89b61bf2262c7f30e550a9601684c516be136c0bf8195043608945a28b5d169a2d8c25f82a50d162d942f086fd8b0a14fc2a28d4c854b17ec0a98191054a2d3a262c191169e086c1128b51169a2d8c34781530bf61314152c17f032a2d145ae82330caa184c3ed86d30e4e1ccc1a480050405088600981ba805b358c5ac84e103962d7c5a881c9164a06f45a3816d00fa14ec1108b31054a2d3410e8b63098a2d8c3478b31005a01f429d8a850dfa158404987c70de71e7437946fd85b20d6c18083050ddf10c41f542a5805a0b6403e8151017606cc39586d30dde1bf404980c906b60f6418242218a760544110821b044a2d3c5a68b63098a1a3c2fd81b30e561cb436986d90e8e1f6c39b82a50c2609841004d6383922c940de8b4700fa072c5af853b02a20d8401881b31ac61caa6b9c6f10ebb1f8c3ae4d638da6358a6b8c07d012535be0f18b611ade17545b24d6f96ae01f459281c903f60afc59c4d6783c62d1c2a58b610a9e2a1c0dc8d670142016c2cf83a512e935b63e28d6b8fc61c7a6b4c0590141359e5b08a870752167c4ba4d65899200cc0b24d638dde024a3d8c6d90f62126a6b0c54b03751636217848a8b13162424f858c9abf1bd4054c8030e21029e05380130151340e67e8d010b66340a6aec535032a133c0ec4d5b82da037c1174d598112118a6abc60109a218ca6aac14704fe0b4a6a9c3ff07fa021c2314d51856e1fa43f587528edb1f543b64d4f968a2d2c0ee8b469a9b2d1c0f18b609a9707bc4b04d4988e20f4421784189a8f11c421c86bf0919351623883b1069e0e9a694c4731a51350e2a681ba9a83151c2d24d3f853e34f6344868709710d26275817286870d2420083428a930b641f284dd0609151e2a4854708c534ee1aa84630a8e0eb269cc43f024934de3d085158ff61e22289c5150926144a69ac9d70ab2276a699c34d06c934c61ab83ac8f0705540ab81aa8dcb1b943c14d2f87f21aaa696c47306220d3c1d783a69a5711c41da8d2986220eaa693c31108e20ed41d34d2588e20eec2444d238d0a1a922d6c34f06fd16ae2d684a70b5534863558d1f8e321ea44054129837615342a78462823f04a4202811e9a3b14ec2ae457b89a214d22b4c5690af612e268dc56b0afa12e268cc0770689345e21682630cb5345620d8d1388ca11ea688c46708f9343e078813c9a1b119c1b24d0b884e11fa684c4671a0f109c23b40838106118a682c14d02c5) (ReplayFast.packedGroup 6 0x43c1f981069c8b1ae46fe4e438b3217043578e419b161f3271fcdcb0ea51f7e1e88e3e87cf0f441f347d387a21f7a336c7d50fa5145e32185170cd938fe31183ea9c7b1d4415b4db387a236ca71dc6b31b0d38e603083469a530edc69447f990121cc63ea873084ab09543fc4e2b885a38aa38cce130cb51c46388814110061c643cf87a908f6202c22386aa81ab039406a4e37882a104c12b4e35869e118a719c34b08c538c63428d9c9c5f11a433d8df08e231c44400813d1c5b11543554a9f814e2a7a3c4c46d0f1138ae0858e298e3e196a713c375013d09563fd87e684a7094c20b82548f1319ec31b83cf083e18343c44de39bc61962712cd210279048e06d80f7086a048a711c3cf0c1a0f82710c62f07d5387e21d8de181ee09bc6f04e1d827a2a1e54382b69c370e6c0534e198c6e196a70bc20504de08aa3c4c3e10f121e3c3fd87a90fce20143ff8e158cb21aa42d986909c2714543f346ef87a21bba708c3cf05c20f72707c039013d1ce640187389c1b1fa43f587a308fd382e0858e099c061c12703cd8b0fc93816401879307f5380e40187111002380668784551af537fe1e880db086a0faa6fec471078210dc24447578eb21d5a6fdc1eb056d37e640487818faa1e026fbc067021937d631786a09be70a0408f4df18d5636366c6847a9bdf07f413182389bdb1af42464deb8852142c32f4de985560b326f3c3d508c5379604180208d3f145c34f86810d41378e1fa832c9bc303640914ddf8c8a19c26eec67b1af5376e1df84888d3f148c34f84b89bb30fdc0844dd780ce042234fc5630d061a7a6eac67b1b8b37146874da9884611e23d3c7510eaa200c3d487110f4e36a409e4dd39a0e03a43d58dd1827a1c6e3ac871a8e771fac39d4dcf821637363d18dcb8fd61c226e4c5591a01371e32186410971371668f8d7a81ab03540104dc38d0a1a826e0c7510eaa200c3d487110f4e04f46dfc44908f52a0e54188009b7b0f441f543e785de0f9a6ddc4691b731e7c23e4db787a20f9a6dac7a90f4d36ce06d83ea9b6309c43384daf862a10626d6c25f056d36ae14486709b530fcc23d4da78a06369612e86749b47186c31384b89b4307b415b4d9f840a0a626cec2050535366e22081229b3316643564d9788f61e7c401871110022d3a6cac14502692d8e21083cf16c52c9623881451649364e21e852d0ce9349e69387889b2303cc07a80208d8711c421c86c29b1f19ec68a8d7b1b1b1e7c6c5c803100136263428d878aea1a8a6c2c20504e2095a6c1c0c1026936063cf8d149aff036409a4d7d81b604d26bdc63f0d551b0e0a386c29af31e8423d40cd81ae03340104d7788e22c926bac311068d35be3fd87f88d871b0c2464d678f12358e3fd87688f171fac3c54d4f879e106c1f08d371a29353633d87f30d561fe4693c7fb10092d8e1f08b6182162d7e3c487fb0e0d2d3e697813c964b10e45924b47840a095a5a2c6190c4212e2598c7a90e312c9635a848c950f1c44541c8030ea11fce33d86928b1b11c42c64163806e058a3f0c43107d11f7e17783e88fbb0994216810c8f5b0d5c693472b8102358227fc4ff09fa1062394c54b0b4d1c7e3f7870d8f521c32387c4cf0b0d0c160208020846b13dc39442218e1e1c7a0b2c4fb0a9608840be415f8a7e0762011c15b060a2d1c0b28b45165a0164102817d00b2008c38e87f30e5613ec5b0853d00022d0c0a681b300f60282011c001168605340b0874702be13245b1802316bd05960b28001060a2d1c0f18b61046a05c45b2872703551d36050805708311b9e3e5874c846b0c145a38235168a078c5b08a85150e151a11ac4a702b62cb402c823502f91b7638187cb0e41172e3228477887a0ae62998672848302140dd416580022d0c3ef824116be00045a1821916c6132c0a681650e3e1f8c3a586e716a10906120829316ad0906120815b00022d0c5428a8705720d6c36e837516b22c94266803708ee172a3b0c79d0ec1172e0008b43029a024c3d686f088ef01ec03e8b47038200b215cc24100022d0c0a682b9038207345a88b47164a00bc03e84770b9606cc29b853d16c21f845ae87dd0e3e1f8c3a582a70d16160c24e85a68fc3067c12045cb80022d0c017814d0e5a1f8c38f82190fc111de0e08b47039a2c9403e8001168600bc0a685dd0b962d745b087dd0a7a11dc38e42b982b62a1454382b90a8a35640dd47c989321c7215ccb4704820a7415c87c903f51f865b184cb02c91f262e58b6103c61f223efc033042e2cc23eec001046e2d0a3edc71f0fc61d2c153437586ea118a3e4c18716890dce1b984628f7b13cc25c47358b661cd23ddc2d507b60baa3d6c7e30e3e0592120cb4b0f5a09040ad87bb02fa13ec5b081df060a2d1a3ddc05916591eb66a7830585222d5a011c4d700022d0c0118037006600bc5ac8b31164a0b641f283048e8f053426581608e6b14e42ae47338e3e1f8c3a582a28dfb10c420c46e1805e15260a6815e849700bc11bc14d098605920c0c0470a9100060b386fd03022d3c11b800116961ccc5ab824b16a20ac439a46778dc21f82337c66f080619da39bc7e30f751cce37e8237168e00045a581550e651cd60b586fd046e2d1c0008b4b02aa077c5b08b2d09f601640be82ab108634fa399c1df16c22cb427d872980b205f237ec2370002)) (q (ReplayFast.packedGroup 6 0xb7c0468ee68ffb25842368f0f00c219ec32688d9084203a40868f150f0e1e2c6c587fd1bba3c4278ac8d912c211b4787806101d2108408480c5021a0c741ad867b0c9a3c4c4a282690b961cfc30481410eb60f7438982e91ade15543484f139dbe35ea788c9450b9609a4304873f0d261d241514f0f8a66236421083cf01d20d1c183831112b6165c1c8877d0efe14541fd8e7b0c7e09ec4a24e8b88ca20fc4218e8b0d3d3ab62858eac9e1b00e404f801300f13ab6197832d05be0fdc1fa81090cb203047564f0b884e142c197832d07ee0fd408483db0cb13c2631b86aa9cc7182473145478a8e0e841ac4e5984c63962783c311074d3c162188e209e07166c1c74f018d9e1a9a77fc67b0d213afe18383111d7d3bf631a8e2e9df710f420a8417067e19cc26e85f89dc718247714ef986a60e0277bc0eb04c60432745c8d904ba09ec7454ef58c6e38ba779c30907193bc628687950f7139ee21e8d4b068e0b7c2098e7b07b93afe75f895a9ddf0f644ac88d912ae019c1708ee519c23bb601f82fe9bc718342858de29dd7013c0578079011a3ba601f8ee787020e1c1a885850a56135c33947e387b20b7c3f1803f07ba04bc181860909c208ba772c1fb02a62d2a771c2df07b93b861a884628f6703ec3d94edf90162cc40a04edd88721afc2444edb88721ad42444ed988ca183476bcd151a6e0f726bcc3df0a2a35e2736c46b05c239b41ef4ed5871616ec3ebc6e50fad3b4e07186329da318dc767c67b0d553b362ac85be9d97140c3394207840e02fa764c4dd06013b1e70983dc9d8b0d3c1d24ec38872122a760c63908420f3c306846d1a2e1f943f38e050a2a0c841ee4ebf869a0e3275ec4650c1a11e469b83e09d77359c1954eb987da0d7c1174eb786c6154c3534eb59ad61522759cb3110163972758c4d306013abe5af8108809305d40244ea99d521962756c60907d93aae3068d169d530fd41944ea7869a0e2a752c21b030a0962751c20504a539ce46c825d04f639ca750c04706013a7e04683649cbb16643574d6582122d7c1ef4d4f86da118a6a5c533068534ee33d8d988ff7134c17e47f582d605a42fc47e385be255c3f1832b07060c241a7895a8fd7191433947e986220cfa3f1c95705be00fc26c832b06020c1c1848371074e256a3eac6090d211f2e18383f506121aa44ad858f07551f0e01d803f07d11f0607d87b580aa10623d9c0f900411a7e359869e8253056409447af88ca353a3d4c4731a75058e26681628e6b12f439a416582b205920a9c1eb1a9500160a980048f3b05346b2420382a6080a100c153040106ce0a881b285d30b5417442eb85aa0baa176c2d505d90f8e1e783e282c305340b043e1879e0f821eec3cf07b91d963d487648daf1f8c36b47018fc61c023a0c7e30e811e563fa87948eb71fd43ad47498fea1d2237fc7f50dfd1e6e3fa87c28eef1f543bb46f98faa1be21fdc7eb07f51e663f587e888af1fec22b47738ff61dca3a7c74f0f811d8e3a787628ddb1e7437647438f961d0a381c7cb0e05126e3d9849a8f2f1ed424d47958f5e126a22bc79b08ad0fee3cb83fa8ecb1e641fd46db8f2a0fea187c765061d002636d80088daf1b5c0044e1f89d605ce0a7817287cf10c41f34d178c72345a6f6c4411cb9350e0a28e1e8fc30f443f04d3188e237b211ac157046909060ac82408b9709ec2e5472b82b21caa5a6c1591a852d0e2398d3085fb0b6417e430385b20c0a303c3d50c0d02fe1eb80be82fb055c0be448f88e2123a246c4710919122e238848a891311c424443ed87a20fb21f4c3d107d10d6616e835885ff0b6417f430185b20c021d3c473074d06ee0ac81ba875311cc1d443a588e60e921d5c47307550eb623983ac800300045a1402380462d3273ac4371ce9349621b8d249d3b008406680f302413a6e00680a29d3310f42968672826703040994e97811a02da74ac46908f53a4e074810c8d3f189434f866e9d2325741f5c43307d539ce739810a9d1f10f431286710cde1a8432185291cc10fae1e880e307d53a3609d880388a60e321f5c62907d51e4e3cf88030f260f3c31f83fa9d1725140758e89884e1c2408646d5884e1b5468a4e87869e0e0a742c465020e1c2638487eb0f46341a36ac6d50f55145e35986250a2e1a842b78e609d07381c32d4e818c1a25741e88e7e9cd70ef41db8e6b12b139fe30480e307d538861e880e31c4115be2b7862d0d4d39f62398311083139ee30486729cf3018416f83409cef140c19f4e7588e20eec245449188e210f435f83c1092139ce07589448f1f1e3c3ff4e718c1219ba6edc4711bb5358e1848d330656358c3b94e6f81ee04926d5c6091b5539b66b383289cd734cc4ad4e69821a1c7c32f4e6781d204f2732ca83056d398e0608dbc9cc31a0c34084b88ed71fac3b54e5f88e21ae42464801900620043554db18c8a18946d84d979b2e0fcc1f88e249cbb191413e86749cb70f5c20c4e598c72197a72bc5530d45394e21a8e5287bf0f3c1ef47d18b861fa43f587d08fbf10cc3ef4e558cea13d420c46df80121e7436f4e538c5e36ca6b0c1591ac13946074810a9c9f0f3c06083e09c9b18d431c84191c9703dc4a2478f8f521e3a3acc0b70df71d6437d477b90061dea724c6851c8f18943504e4389e21692087c6371c8500b60ac802c820f) (ReplayFast.packedGroup 6 0x3d0e06186090c1a258c24885cb12be3d066c789449e770c2479d87c09d5f3abc1f04f3b8ed60cb2004c0c30012360c46c80e91e6704243828dd981520502197c32f065a0f6c6ec4f2d81d20424771c0c11d23030c09a4c3d8d9a19ba3b7c4510d210026004895f12ca030c46c806712ae39d42c4876e8f97088c09a476f818610dc24583b512b6258473a89590ab2165c2d58c3c8013259423680c311b211d423c87a30f3200244b186d11d7a3aac081894504da306a004c46d08f21e846b7879f01520a1c00440c5887a105420b83451dc619ca004c8d900ce255c299843d00ca018c0748841107a3cb409d867308aa04ac09686090d260a8c373800881870314061876f12ba3d04748895e8edf236479d89570856019c3b780c31e82257c1df83b912b2256c170830901d20cac3b587c0818b259446c8f3b12ae10ac033876f018603144ae8f4112be120c1dc895b061203a43e0876b1b960cac08482df01820fa2062c46d018a258c30687cb11b23cec4ab842b0ede030c1df83b912b2256c170830901d20f743c587c0818b03143e5cf4112bd03163b7852f079e236479d895708563ccc0618483077203144ad8635061203a43e54f4188ea052a79fc46107093cf60bb86490a013cee3b780c30782052a79cc6450ce93cde04681389e67030c243814a9e4b00fc03c4e8180c20d123b7c76f12ba3a04061814b1d23120c710476f9d22256423588d90ede258c2168e810186052c243847112c23c944ad83b512ae019c170850b0ffe3cc63048dc29e4b25843428dc31d261a8c26b85870b2e14fc5904e738a6614ac1804e7191b210846e5878b1ce639c41f0476f9d223a04061814b0906121c3b7895d0c4636dc79286a08edf3a444ac8e810186052c243847108d63cc44ab82e10ede1024749c6851e511dbe46c80670842030c2418487018a140c19787ff0ede1824369867104ba3a4a798ce9112b2236407480c3029625841da895b069a165c7984e918186052c4b088d907760ec44ab895b00ce10ac1848e9112c6142c7994e918186052c1dd89570762256c18488d90856019c740848701d21f043b58dcb065a3a4c281825d0c4a19ba740c0c30296120c243896111b22594740895700ce3a444ad83b112b216242ac8b6919ce25743e18be51e6b013c03c4e9191b23a044ab806708563a444b189610a160c24799c32d0ece02a43bd8f02840f19ec31b82069e0703a47464e919d022594061814b090e2584781895b076225642c4855912b223644ab806716d23a44673c3d905c23bb46734f0391b203a474089570856019c4b280c30296120c24383090f823cb43b58dcb065a369c0864e8192ca030c0a583bb0b123ccc4b189610186052c1dd89590ab2121c1da895b069a11bc24184711d023cd433c86910fee1dec7814f3592b62f9458e8463010e151c2cd8cfe9e6714cc061814b12ca120c24388d901d23cb40624f3182820e3c797c7810e2d36be02b8dae9e5b19144a28f2b8cf63c4a794c6a30d42118c26b85430b0d3c9e4ac851505be0f7478e86091e4b1a0c35384d90b0d393e3048e4e9e3b14543b983dd07be182406086a5027235962a9808d06d52e160f785c08adf0fe432d42078b2e1aa2062c2870ce9030e0a582071e3a1ae478a895d1e4a25642358e4512ae0b8446c80671db6258c21680e91aca255c4ae895905c22364033868b108220f406180c50ade0bf45ac8cbb1e1a0aa45c2874b011e35ac36b8549009631540b480789e4b052c1038f1d0d723c547228d878aea361c2b7846107060dfc02283029e47191c10486069e4311443544e7785be39da78ec96102963c741034f1f8106027a78ecedb1e333c644b14f1b885e388278cc63711b23c5e0748eb39d66050278ac42f09113c3e25c8efb86aa16841d2479b8f361ee2775c781071d081e0a582071dd6259277cc67b1ddf18dc3544eeb91b23b744b18ee981d23b9e33d8ee58c6e348669081409cb335ec7038d168db70f3c1a38343060e0b7c36d851507b91c7e77b871f1cb11b9601d8078840f052c103895d085e122436482071d2115ee369880c840f25940a589610dca081c4ac85890ab21b24679420792ca258c306846d11b210841ec8961040e255c033850b1dca1ffc16f87fd0af6013c0518079069e359e01c83808af725844b189570a162f6c5ea84d10af62a9e25486328fff0cbc6b383dc840f1b2469240f981f2081a3fec0971df11f8e0428d608f970fec3e0c7150efe3a323b6cef70e3e345a372c96508da0f6446c814b01d2258423884390cf61db44ac85890ab23bbc58b85331e1e01d4789894504f619142e58efb0c1210643488ebf0dca1ffa3b6c14b0872259446c87fd12ae019c77287c10e0a1c2c6c586f91bba251413d86451dd6052c21c89650ffa1f043828d8b1bba2514322827b0e161be43b687071ade145446c895700ce3b9433d846d084225843e587e3065a3b9c281808d0ce602dc30485b90d211f0646c895700ce3b944b284390cf61084074810d04ba1f040278f1300f2251401c803f0c8a3b9a3e0c8d912ae019c0748421021a09747728965087219ec2388f151e2625143e0807900723ba23e0caa70f813c563228f1312891ff64b2846d11b210844b08f0f00c21ff438287070e16362c28a86f91bba251413d86450b961824788c3dd015e))) (q (q (ReplayFast.packedGroup 6 0x256c01084731cb510364af841b12ca3bf423284790f561bec3d0851516863c4215cc95d12be106c062895712c2119423c87a312ca1e6400482b90ed2258c285860d08191da6220828f02490ae64af895d001203dc7a040c58012257c15c807701891d161138d57045d15be3d18799081b18dc32c40c592ba002429880c501b21032282c74507bd1036004843f08ca106c41f88430ade25641de834706861034188831305e2256c73084790a0a1e043d2456f8836119423c879f0ef63afc3d08773001210fc2b783b712b60d343428139011a34cc1b482df0aa60d142f286a28adf106c23284790f3e1dec75f87a1001210fc41f884306820d1c16f84d30a32398478e40c592ba2594004843f08ca106c2b7895908f21e7c3d1877b0f32194406289630c1a3b6416f8ebf06820d141db850312b619641a683f5071903163d08515001214b414480c48e8b0b7c1a2456f80120ef421f8465083611e43cf87a301521dec3cc86510e8a258c3068ed905be0d04188856f12b51d163d08515001210fc29680c5068e09f4183894501e21e4a34bc465083619fe23c867d9c061e7a172c0f51d390ae64ae800905720b9433e867f078e01dc188867d12be258c20d846508f21e8c3cc87a1001210fc36786371b863c9c30483450a06196233fc95d0cfa257c20d846508f21e7c3bd800900ee25643288009087e3afc1a0834709a617e402281388cfb257c4b0841b08ca11e43cf877b015219f41d78e7112b519f64af89610836119423c879f0ef602a43678e7116362c644ad86851c6914161a38307080e38cc1c642e592be25744b082b912c6194420d846508f21e8c3cc87a11ade1e7c3bd80a9001210fc420883d12ca1b443068ed905be1d144ac85890ab20b946798b1d163e1a4434b83c70cfa19fc18882a31c9a1d2c32c85050f611d160048077001210fc3a283af12b615bc1a285030cb20fe41fa8e8c8adf10541838d391d1a09742b747458ed22f7215cc95f0836119423c87a10a2a1e7c6c580a9001210fc3a28c3d1c02251407b864504fa0ae469c833d0c4a19ca15cc0c107c2182415c4c3d8836119423c879f01521dec61e8959001201dc75f8daa987b25840048c3d1ce2256c1d780771b5539c62cb8391071e0fdc713c453027536ae004843f0a660d1a61ec3070622256c2cb83908e8b257c4b0841b08ca11e43d08d6f12ca1d144ac85590a663bfc5a1c0090c120a2461e48d98a06170a3a2c00900ee23644ad83af0e8923664af896112ca106c23284790f3e362c3bd867b0b2e1aa41fa83908e8b257c004841b08ca11e43d085150ca210fc3668bdd0e8a0f7416f876986821ff418a831101451d16004843f1b56105c1448d38818b031469c465181b20022248c053034d030e0338f0a8013030c46c80091c4e2d0c2488e450d72255c246848f00ce10bc1df83b912ba25644ad846b05c20c241a68745065618243b487731d6d1246248895f12ba1944738844308ca002471384790f42145432883ff07fa11940048e271686030c77183e107be182416f8f010d0a3d2a738c65111b200247138b43087a255c0338e8a8ca33b8c23283cf11b2002471384790f3e1e843d185151b960f841ef82df1ce2258c74289571d020fe4328810a9d0b236423280091c4e11e43d18e7112c61e8428a83e11b961dac0338e850caa0cba740c8d90012389c5a1853101d2381408483071d013c062ba83bd06fe3ab623086a49ce300247138b430d6614bc7384e2781862364213842d12be35dc4b14b4392c22d0c06180091aee3c625c2c71907c12d0e4b088d912be2d0c1f5896308fe1e8c3cc876b1b962e144ab80671d592e165a18f0500112d0e4af895d08ca11e43cf8d8b170a0ff41ff84011c4e258c7a68f01078e030c09a8f4b026e010433c809f00fe2d0c31b858f0d51389e46c8b85087a255c033895f08ca11e43d18dcb1e592e164af88d912c2119423c87a31b961dac3cc87a10a2a00245c2895700ce3c2c4b18625050e3b8c1f08109065e03ac28187eb12892e164b0895f11b2119423c87a10a2a389c7a68f01078e0c444b187a50cda1e8c6e580c3026a04dc060804107c2027c1ab807f01d20eb4085858f0caa2e12780cf4d0012257c23284790f4214540618135026e03041bd83e10c123c027a6c0c30d9e30d27a5c135026e010478f4e278012030c3128533050e19cc204840f0d0a04d409b86a5010601047134f49808a0c023c7c78f0d2104ce04681329dd73bac404400992ca030c46c800907de0fc4210842b084e25744ab895f1cea163473d8959076a25844ad834d0b2e19ec1c5c38b1bf21aa27a3c0e302693d1607481091e87372c3e04ebb80fe027a748c34b06c50026004895d0923038c748400992ca12440044745877e0ee44ac895b05c20c2475d83dc89232364236849101d21d147718eae9e0f0edc783474591b203a42d8846d0c1218343088f4312c6255c29782870cde1afc4af84791d12363c3d182690ed6372c3a2832f0e9e38bc31e850c8923030c46c806712ae39ec248895e9cf70f0421b848a892311b446c806712ae3d0c24889630a62018423c8ed91d7a1e7c3d182df020602a43bd87990686196c1db83f51e06256a248c8d900ce255c29880610186124421e828712be11e43cf87a10ef614541ee8e7b05be0ef41a28ebf12b1) (ReplayFast.packedGroup 6 0x1d407481e9063a02d437a86f70f3b02a42824075855611b465581030f3a0f82024c009061e16c416582c30d8e19ec32280e91096213423685cb0a66012441c806100ea3abc06080f900421ec44bc85590d221e5c3fb483988da259416f83dd0f3b1e1c3cbcd8b1a750c3e304860d0b962652032c00912be0c3c03288528ebf19ec31b8e148aab03a428240658c22182c3068d150f561bec3d18dcb12be09fc074879700c90c3e031800912be09fc2d886c700120b0c1658d150f4235bc28a879f1b1608c4236831d0c9a191418783dd07c219ec16f80350d2215642aa82e90ebe1d843a187230f3a09a42e5853312ca018436a80e707f2096c35481830b66312a187c6090b95018e004895f04fe018c1878839129d215e2998674907320e418e8ddd12c6201241cc6090c1a1e544ca430f9a2a1e843cf80a900c600244af827f063a03a441c830f0a09214e68a87a101d21e7c054831d0a090c3e0748d150f561bec3d18dcb0c1a182c308806590a6019411dc109018220f2032cd150f3e02a43bd823b01d21e8428a846d061e140c03248538c1234543d18dcb021632c465480c107b61a3c1178caf196605a40b583770bf120e668a87a1063a258c3cbc6090f2b14cc337406380c616564a7830d81d63caa031c95f00c60c322c9c5590d22115409d4505827611544b0430d9a2a1e8418e896280c734543cf8d8b079e00244af827f0c121834305861100c6363c4a98835107209a4299873f0ce619ec31a80e91c0a1aa427685910f29019668a879f01521dec11d87a50cda1e8428a877308da0184032810307be0b7c1a0830d12fa15644ad85c2861b215c429831d06b60ebc17489870ec23c0c186813b0f2e114c2c9838e861f0184081850484770c1c1888f03130d018e308860b0c1a182468a87a50cda1e8c6e582cb079e018c4a980eb02160f6c11d8503061e1a3c0f785c2861f329419b8ca684771e8c6e580eb02160304117816b02d20434030879f0ef602a411d83f51e06261c1888345068e0ebc2fc40638f46372c3cf8d8b05960c7429986730c6a08ec41a88390cf61aa42cb85910b2a1e54074810d1c0a018c187423b8f46372c3cf873901d6042c08680c100c208ac0d681fd02e208ea4b2c1af068a087471b49638cf625866b7851508da0f741f086930d2200d415185590aaa1d2c3ae82e892bf257c47084271315257e210841b11c5256e0568e2706d1255e68287638ec61c92421c52f0cdd194626c830080131944004483f87ba384c32c4009801204d23b2c04f014903163b287ee801303140a2800886c7137417e42b98a620f041a3411d9b6a11ea089c285023d031600480c51ca625945a1896312be11a415c8957084611ec3d1876b0f321e7c6c58009018a10d41e88e7f023a044c1b144f99e9204e21b1c009018a036c21a8dbd07d2137416f895f12ae108c1b183d1107e210c092806100e20cac18083070612256c23983b3069e10641d2846309f234f2089c00901ee044a15cc95f08d22d0c4b1842508f61e843d187730f32257c212800900ee0d8c2988469018a10d41e880db0fc239fc16f811d05720d1c79b8e6a823b002412e8279023a196a4acc31107490d8e1b180c51ca600221b1c009018a036c1b1476f88a20da21b1c95f12c225942348009018a10d41f48dbd05be18245a18963084a0d8c4ac87d312ae36a428587a30f321dac754436388d211e43d087731ade15643b7836296870fac0624b1f80d603d43b4495d808a0bfa271c2ff09c5251626e83028dff1104297828f0ce9031632880c48adf119420d82e11af10ca618184d907050b8e02c817c84cf0c2474641139bba2512062c113018a255c4af895d1a2a1e7c0548d8b0ade1bfc4b1832905be0b8c17089590aea16b44ad8309163e257c2328d150f42145420d83e10f3e1dec05483cf001203fc74683f904cd2c7e3048d22865325744af841b08ca03144ab8d150f3e02a43d085150f461dac2b7877307ba182458f832907ee2d0c4ac8d230aa6389c1b14b43963a044a58fcb1f12ba257c20d8465018a044c68a879f0152362c3d085150ade1bfc4b183dd00120a1432a86091a4608bc1af8caf0bbe32b258fc95d12be106c23281131a2a1e8428a856f07ba182458ec5751a4521063b484170ce916b61d985ac8dff1acc29780091bda38044a2456f92be257420d80c512ae34544b2884112c6183476c82e31d7a0f3c2b7831f001203fc31b82678f461e643cf865b1c0a03c40768267018e1bfc39f484192be25740048d150f561bec6c7894501ee1da4030883c8227044c32881348573100420a81248227002406c81130572257c4ae80610836119423c87ab0df620f679b80ae881b14ac25c42b992be03144ab896112ba106c23284790f461e6415c80090ed21a5c72542b992c6142c4af896308361b3c31b8f310cb1047631c8944822700244af80c512ae25844ae841b08ca11e43d189650572018408e8113023601c43c98963081a25642c483cb05fe15641708ce08f271dac3cc8de2881b20fc4218009057225744af841b018a255c23284790f461dac4b2806100d601c477e840d079211cc3c98503065a0c1c20c83d700421ec604b81388f271b3433a440d92be257420d89651dfa03144ab846508f21e8c3b5883f10861034281852b065a0c0c18383090ffa)) (q (ReplayFast.packedGroup 6 0x1aec39b898f04c63834798865a8f2f0a6c14e821f02721e4e04081ba8e6f1adc31282831085164601f85f884cf0b7423140c392be002406182670e6e238447188e911ce11943068d150f4214541f080c10b211cde39b89971dd226523afc67b1a411cde074859310a6263a2c8c2ab04d6081414d822b09db089c343831f89be18ca133c26711c2238c4748d8f11ad099e06182671316265c4a78995061719ec3068e5884cf030c4af804904ce26444c7894d0c7238ba133c0e904ce25544ce86390e21099e0748465079e34543cf87a10f46362c33e8d6f0f32183476c86370cf61aa43f98e050cb213b415184c1063e143c39b874a847709cc2c840c38012012406188e111c623a447286c11b1e1d7c46b40c38092257c061823b0012099c3c9898c84cf03a4004804912be030c11d8267109a264c425899712da1b0423680670c8a09dc1858ca7018219c43048eae84cf099c3c9c6c10ebf09dc155859183f20b3a197c7ab0df602d2133c46501d2213c428896f00ce0cbc6d4423b8b22099c4b680e900ce050438a87171b961be411d426788ca099c6d487438f3e1d06054871f81d20502061c0090092030c13b86450d2626342c989928d271b046c9459381d234546ec879e8187257c06185919322262c4a6857b8c7e38ba061c00912be01240618993132e11b4074895f0af60edc1de898312f214161a681410e2e1e042cf838e8187012428280c28af714b4360843d0506364c33784130c120cfc1a384dd007e01842fc8eaf018204e41be81f90be9141629680090d82119421e828d1a26364c337879f0f421eac20986090a2a35bc37d83dd05be0d1419f8061077a380c4aa89490cf61a441b080ae8187266c6c78950809300240a3804880c7347c35740498012257c02480630186238c4b68ca500ce15542c989948937147c73040c380120124031879512be030c47088d708ca19fa061c555093634543cf87a30152362c33e87990ed6372c06185048aab1adc72445059c02251a031c0630012257c4718997009225b403380e9061a253c33d85051dca2652282c0e91096213418580c1021215ec69d430f83de02d2031c505001201240318443061e09dc653430f861e126e5a38d0a861f34543cf80a91b16126c1874267928e363c4b9406392be099c03188e111d2119468a860d0f3e1e843d18d8b1ade1e643af4063801201244af85910aaa25ac68580e900ce142c3d187990ed6372c139832d02120fd406086590c12018a2aac95f009234543d187990ed6372c06189731a2a1e8c3cc876b1b96030c3d0879f0c1a02a42aa45918b2225ac4a6860b80ce164e285871e8b2334543d187990ed6372c2c880c312e516463cc8eab128e019c3c942678092257c133850591c223a424dcd1505af1e5c3cf42678012099c16b8849108e263c4b58d0b01d2019c197c7a31b960424060830b84ee0aac18542d79a2a1e7c6c582d71a76267216bc0090556191413b80e91a2a1e8c6e5876b0f4235bc3cf8d8b08ca08c416b80670daa042419780c10a0a0a8c3f9885b10ba0c2e102829b04a608ac34481771b450b5e69d897284cf342c3cf80a91b16258c07480091a161e7c33e8465051a0f3c3d586fb0f4235bc28a8d8b0ef602a434986351c0a0b5c7008955106a251c33d806704ce0c2c35486d51296164424d859307ba1a444a482df0aa616d41a78e970709126e305861109361d0c134469381d2119468587a31b961dac3d08d6f0f3e362c0548e0112aa251c33d80670daa0cbc34982a30a0b1d2c3a08268865f1824765832e80930024024850512be25844718839129e25961358ca6907330f415d82c9107125864b2843d12b625825a3c79f1b1602a44b1496187fe0ff4685879f0cfa1a141558463053a1e762a7808903751416024843d12be002413f850511c6262c4cb89950f3a329c4a7479d81d2183418e8d170fca1e743f3450592be012421e831d0a0a238447488e71a2a183433d89608a0b257c024800904fe10f42028403168e1412653c40508062d1e1558b4692c325843d045059a161e7c0548d8b12c619f4685879f1b1602a470085048cfb380c4a9450581d234543d0879f01520c744aa860d0a090126024800904fe19f44718c3d194b1e544a74c3d81d2212c426863f0d0a1cf461e86a10c123a3c4ca8c4b9a2e39643f284550152343a61ec68505861adc14d8def13291cf639e873b16622d0e4038e008cfb0024024827f12be002433e896591c234543cf8d8b015238043ca88d68cfb002433e80090f2b0aac718467d9a161e7c3d087a30f5602a46c585150f321bec4b184650f2a0f84060867d1c0618944a986370cb620f6081883c8cfb19f468549639c0225323cacd0b0c1219f63ca867d12a6256e07488538c6e1c423cac6b70f2920e66e1868504320a6a03ac4d70a7e12e2024c04911c2262c685879f1b1634ec4c84063840a08aa024c00912be09fc02489971a2a1e8428a879f1b1602a4232806307ba0f8416f80c100ea0c3c1558205059e094c0bf8226861f38044aa4075858638044aa820504a638dc113818503060d12031c9971a2a182433e895500c60aac10282cf00cb094c0bf822880c718242d885cb0d8d01264af804911c60c746c788d71a2a1e844b186090c1a172c47340498012257c13f806300ca0c3c02482ab059e) (ReplayFast.packedGroup 6 0xb6416e89609ebf10d47af4fab8eee1e92423c2d905b6211a7d4c44107a60b6c32280f708313e96657829e9f3b059c0f981ae9f2321dc170887a9f1309947854ebd84a605dc69e829a9ba7059c114478f88da1e3c1f047e9876e1fa21f2c3e506052c0e3118dc2881b147c2064afd884a3af257dc44708aa374a561c80d0d591b8e02284d90dc52ab62cb8aac957b018405b4ab18baa16aa551c59f15592a8620882450011104612282af157a3e747d4841115422b0c1568f91040a2bec0ba80810376089c258804101a60082550cf9d08222b3455182af032a2a847c48afd1cd12a867ce8411154605fc157821d154110465818ab10962091422d841115eb06ec14f44119f3a104457a82af1f352c0e7ce841115ea2af415780811f212ac67d48f9d055e2ac47d28b029f53116c7d3c15b02b20a7a657c081195d10467ce82af157a2ac41ff841108e2052c0928193044e08140ad8fa5048a116c156829d010206ec2588b029f4b104410580be9f3b0a1413682af08b611c4156829b042e3d360a5813495070adc54186ae99c302046704b03957a0abc238841107fe2ac40a5812500723d3257ec40f08e20ffc2f0869d1f39096e0c4825a95eb2c0c57a82b115f93e8e10b8fa1855a0a6a33bc6770e492af655e81369f3b19cc3674f9b840a0ab236ec0c70dba1b8255ec2af15793e5637687229f1b129c2c34f8988b61a94734c40f08e20ffc36586cd0bce19ca6cec21b025e074255dcabb16112c0604a802095f7103c208825b04b20a447c84ad981d239a255fc59f14d12a9610a829a953b14e42af4a9588b636723b2c227038604e2122ca9d154a0914046816703e609fc0e887651f3a0b0c54a4a9d848a059c55281f3011a329c0e8827f157e2a743b2c08508e63e243b281a4953b2a745564abf9f363e540d34a9d953a2bd2552c245011a2a9455ecab102712aee58082b115f52ac62388aab81b2052a552c245011a04da551cabf15760ac455e4aa188b6103c208829b04b20ab254fc17b04b12a760f08aa51f122b62122c24508e62aa40538aad0b56174c5584a97809a05ca545c0850155091654b8a9f15162a740e38244953309b4156424583c209147c68aab15461324399c73302c109161578f8d15462a6455282b1055a09145504aa988e62aa27cec4731f392a7654f8a9d15153afe26185b709ca3afc0b04ed98b6e2b5e272850e953b11cc0ef81e115ae2a74546c0591db12a2e54f81e902ce07440f08a8d1f122a2a54fca9f1f4206fc7c68a8a9f432a7c2398fa1014e2a927d0c4731f220b047ce4f919f220ab254fc473153d3e7e0fb86c69f3b029c5584f9b88e617142d54f998b623dca7cbc0d9028604d254bc16708e62a5a7cac4731f1f152c7c74a97814e2a5a7c9c5d30b553e4622d8f909553029c5544f91840a0a7a7c7c4fb0b5d3e3623980a69f1716c42d54f8988e602147c3c05901553e1621d848c9f0708a41f282269f0300a46824f7f8a8a07041204f7d89923de46b6855e9ef713942618ebf1ef300bc6824493892612542af4f77828604c27bac59f0d593dce29f85829ee310cc3118db69edf168c18b83a486ff0d3c1d9857105f20dfa7b6c33b09a600fc1814f6b828a39ea7b4c4231d293d9e211847e9ecb027409c452b8a5619ca7b1c03f09a60cec1804f618a8a136c0e285869ebf036c1f44f5d863a14d27adc4d909ba1a9a7acc16b0c5a08a27abc8c90a1622427aac6fb0f553d4e1d884889ea305246984f4f80e23d36035802085c713ec1714f4b885e1232726c6371c993d1619f81a306813d061c7844508f10bde29882f69e5b119c23c4f278bea0e6c2f64f1d82ae05540d44f19893e16a2788c0f10c721094656867e9cc71e646e58e6288971c5c3c0871506120fec225838c9e1710b40854f03885a182a731c42d1a2e398c0854e078cf6196c70386a89e030d5c01047d388621f4a77ec54306b13bde05f80209dc7010402283e89db301fc0524ecb992a02b45c44ebf8a1e3ade3a787249d57101420a83449d531bb43df4e9d87360f1a747c34d071d3a363048e2a9d1715dc35142b9886e0ae2742c68505353a0e20f842912213a062cf8b9c8e33183438c4e7f85c230aa38cc71907b9392e1848e4a8de335ac3784e6b8a16043a70ac4251c29396e02385f89c9b18fc47c4e4b80ce3d12713c44708f5385620f842d1261384e23583e089eb13d427984189c1b11941f04def8836108420e891294df24d42138a6e9bc70ebc1c042a982c2088611082a89b9f373c6844dab81d6042a6c9c2e107bd35e66938ddc9a2719ec74186aa9a1f18345c24ce18d0a1a8c657829e99670ee42474caf838e00b2656c449088e3892653c1f303b532960db84b8987b107c306846d17092db61df848e968f10dc2464b2996da2ca40568b8e85ef0c441db834681c30bdc07087e092c7164419f49618aea0dfa4afc60d0cb5211e21e852d067d20e62cc80631ccd1fce0f785990b811e5e04280208e6f01bc010465d85560b3a2b1c39b0791012600481470091030e33d8e588093012400480c30f2a257c39b899311c6253c3f9899504c618fc07486bb0d0a370c35186090ac61e5c15d82bf02821c543cc8dcb0e76197477b823d106b140c030817103591fce4258993109a0a0c34f47378e6e238434b88d68e6f164c4a6898d0c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x10b44994245849e09fc82d904f048a0abc11781670091416e30482af022641662ac905788de3bfa248c4911f3941560d3817d035d413e13f9054a09706fc81d504789ba01142fc502fa09640ba122c245049f051c09a424d849e093420c4eb59d6a1d2a122c27f209e0abc0898559208e0d6c3f0863120aa091482b82bf19b5415e0f78c98848b0f4434585890b0609141924eff9ca21fdc77f505586b6413c15781130ab2411c34582d302623104829c1cd0b1141461ff8462a09f411c345864d0d8d413626b84d907d9412e25084af0b0541261318c16a08f0abc2d88113028e1b1413f8fb0a08b18344705043924e38444874a31883e10a45185041a0760a7a819c315068d38263048e128227044c7888e08a02b18243d74e09822640540368e092066044c131842d202a40fe0608e0a9c1303042378e091bba201428a80e31c2a388c4984e0981e203041318e091e15048e13180f11c55044e0898122a07b095432d503b8102027a77ac4251de940c60da829c8247405409188f50182038c3ca8e15126224f42359030824701b480a80e9085a03040718ee92072276c4e7812308d618241f08dd90f0d40e6074820505560a6c33c8ee4a06f19ec816503588de10b4818ce231ca21e1a816c0e91a41405680a811300da40b48189033927a1aec34286a30aee238a818c0f10c721d7a811c6ef204540be26b8632a05b03c45a1827f0e752d0e38a8b428e77098c31c87990e76345c11c860903fa08aa814c2bb184540560899029202a23d2815c47306221bf2814c11300da3ba480a89db0d761a143518577129d409e0ba8020a04b1dcc1b2501da03a06ba810c567097140762488078a02b0d6c6f9c26b16030aac3b2826b055628e23b2c2050eca0a6251cc2050532089c09c88818102010c04f41138c6e044a091c6bb1b85044e233842508f61e7c054901480db044c50781231be601b44408609203a044c50781231be601b4440860913d615bc0608e169103109423389eb01ee0d6c76b8a39141101b60898a0f024637cc06c843f01ee220c440826f024a01cc036813901f22c04004501d9bfe28226f9c9a9084a29b6233867e947310d406d8fe70f8609d613c81248247044c5079021120d044e091811304e91d660a180d91be5115e26c8e5a8227050c08989651bc1096e12d82cc822703647bb8143050211bc345864d0d8e0b4c0f4845713ae35f46ee8a6d100a107c306851507ba0b840898a3888af036408f8061011a11bc212847b0eb21eaa1aecd6f0a2a11bc20f860d07ba0d7422b4ed785c23b5a13ac27512723ba40914eb987520eb418883ca9ca3362c76847e18fc236f21aec35d0d2109d613a812299c3098c728427588de09d23f0c4311d7109d6212847b0f3e02a413a47a987a210c43f083111b7a137430f87a9097105f6029817c84eb18dc80a412399c229ec80e8941204a050c13a812314ea0d6c6f0843f14823fc417083cb184d409678889dea03b29ec684879f1b1629ec31b901ca0470d7c1f64ce19f2e338280dc155044d33863ca901b0f2a1a14074842d0c6e40844eb82630e7a08e470581fd01820a7c14d813502720b0c67050218c6e34243cf8d8b203920f6060883ca03f038c3178eb8a03b2bec355501b92723c4447b47098e12394280cc5530c121a9280bc327016d40566f8901388aa04fa7f8c95d1fe20bfa808c6a5201f3d84114500d8c1218347e788f28faf19ec7688805101220346b7866d0eae1a442e18655056d166e2cd900b0fae16fa541c1ed0c6e16645414daf876a10dc2388d2b12b211741ab8daf0141402e2cd8e8ea013002c00680a0a00f10dc1da8d74950f2a1c0a04f2f9e5e0e323e8c7d10cbd3ff66058c9897ff3ff45ff50018152362c8004e0b81d6382a605cc0b090e32427ffcfff184140163e687cf1b161dcc355876f888e1dba801c649062e3522400c637056e38743a8845510011cde21b83b506220cfc1a3803f0e6d400678484551ccd3ffe664848719813ff663d848718fd3fee05986f51ff302a46c5813f08aa3c227dec42f1f793fde1b08c8a95b310b456c425584aa1a427fac0d902253fce04c8ff181be04c27f7c095026d3fb6136816703493fae16d83d308313fa604081369fcf3d7c21a8ec91b650b9620282e49fcb082c07980be9fc70d5c0454fe182b6055c12c4fdf862a017a7eec34706823f6e26985f888af0f3c23584569fb318dc7ebc5971d8f1abc6fc8e8e8cc311ac20f850b05c23b1c330411380ee044a182c13501a60c1409b4d4d8c6e35327eac437076a122a38cc46f05c21c627e9c6091f9d3f46200848a9f9f10bc0718dbc9f9b11ac6c94e078c6e381a3b6c42d0ed93c4e0788f129cdb10747364f9d84fe3e727e5c63f1cb93f26261816094df38545374e8381e205021f2c4dd07c9058e2168e82829b05340b14fc7885e0fa27c2c1451f093d4621d8f509beb1a146fa4d978cf6365a780c3ab07520c647804fc59b521e9433685c29d7b08140b58ebc8dfb0f4437e4547810e151a7e1c22f044e18043194fc180ce0c3a7dfc2d91f7b038c1f44fbb8d820b4a7dcc42f1b6d3ede2398fae99db03640984ceb99d6323c2da8cec9f6b169c1d6481d9062142c40e4f579eae23127d9c2d905b610fc1a2413d87f204f27d8c1f905a53ebe16e83d31f5b1a1423149618766) (ReplayFast.packedGroup 6 0x1e646e5865f021a140c0309006a0471be47e04ff18ea60ada63fc265150710b431b8c7e926302543d947798da61de2414c60d1c210c2e061830b120a20ac4148ff1127a1a148118c7b1e9a24c406f846b1506097413088f5040a3d646e9829f0c3a06dc0da84b920b31ecc324817704b12a0e4828c7b12623d340608e150c6e2a0c5c289390c1241362bb8d22a0470c2c4714d599ab204a27f8c30b0186241423788e318f63854498860d1fe223d431c826101e2196c6ec87e49fe3183410286371da2201440385150f32388c32d80c104ba3f660b382269f6b18e4130865a83db07b44c94f9b81c631e2185c30b1cff0994704c0e9175d329e11784d71f850c2e65380c30616098c4d3842d0d0a081414f814b026a04dc7a380c1195e281c8008d230f0e3822653c0c30616098c4d3825d142608142378ed1100a14540048c7b02ce281c11380c11c450c2e18580c30d0a03a4216863720021f94382865b021618240608d23027231f66578c29853e3e6c14e430b8186284c61489a718f60c2c5034c7b82963d1a63cc6311b7930a60618a13085a0d6c10286371a2618243068a0701c6408c1164bff9ff21f925d7c1eb150d18ae315857d0d49048e24e8122972b128c2558534846b069411a81ae968f12ac16d84b105ba3ed259bc3ad0ba60e9a560c07f048922d6228836481873e5c061460b83821622122c04f0141043e0a18d7c8187030c122810f1582182c45a81470d7a34c421b827f139a044c0f48e6b11b5273613f81f305a522d60618245021e182c5608147116a3f547ec892e916b030c122810f0c162b046ce89188c172b04305827f028e34c435e83fd08e2044c1ad85b103e63a4a305cac1028e182c4e68b4706b607cc45a49cd8c162b04160814703e627347ea80a7172927361ad88b583d23fc445a8973175e0b8403381a1166d22d67358a368c172b040a3827f0c163f5445a82631bd23f644e648b583de2ffa305c27f085a0d6c586860b1bd204d44dc80c11169182e30582e103de3012305c42d0c1637a44ea4baf8a160b846144b0d85fe0bf41af803f09a606ba560cb0d028e2b0469886bd086e0d6c58781f903e625bc61582e113192b06586814706b607e40f98a7515822d1c5208ff11cfd2b060a38471058204d431b8ca7026e010433c8ac11e3d2c365868baf04fe044a5d7c9410d8a3552586c27f16192d060338b40961f3d6c17e4b0d885a051c0898de9026a0b4c06086c5116a277a089c1470d7a0b4a087c27f021e31e415781130b620d6c3428b0f053a2c345d781c105961a8a587c685057e0b0409a8baf1b86087c14f4b0d8d0a0a745d782cb161e2c347944baf826a04dc020904a821f091415781131c2a41344988baf0c6e11ac0f78599021e1abc2818655100a202428a86f90e6219b41ee81e70b7e05c41b08abd03592ebe157811306b616c40f7859918f631f474e8baea09b0abc089873d81d218dc75942398e7a08e281ccdc30c1231fe32d87e50152362c7168e6698f3030c63c81f3132d31e6061893d055e044c2d8864d20ca40e44ed826318fe0b0c0f78c7898ff07bc63f504982ce08ba3f0c07f0141091612286091f9e091430490491a461f82824c2450c120d6c07184f987da1bbc82684f89cc719243238d1a9c67407403781ae8fc3030c49e80e9085a0abc08987e104ba09cc4ed860b147a10c46f9ce6316851f861ad82450c12038c3f04245848a051c7a34d9d8a162b42653d02d1281312e2178dbd1d923f1a60cc0e3026109160718244982f0c5437e469582aa05640e8424581860d6c09a8df30d2a09141648df48d2b24f462589da86cf0d9c222836a89231ecc12b42458c5e1f82061c24520b2124413f81470186156434a8c19182d1a560a381370c12030c2d8868b055e0d6c2c49053039e0b346e982930d2a306632a8ad183de043a34ac55908de19ec76888050ee635bc34a82a30e9635ac3a38ad11c6522d61318e0a8923416460c860d116e22d44988609048a030c2ac85b10d160abc1ad864d04fe12446ce812f194d367613f80652092273a248c0df01a616240f98dd302ce41946ce81b50a8a00842c184cf0921419636382d2a0c7150c26c84630d12160a758c3371d61388e20f8e22994f01240b38ca6a0b3091482c80c2a0c316c43634d7983de02ca2a1c4d90a86160a60cc0e30489129e01b84cd12ae0baa091c4a70b05030e13f80e3055e044c0a380c320be413c09180c11af2306430680651266382c4e84d7981c60abc08981470186417c8278123018211bc0328d78a0bf1b1461ec1f705a5030e06082af0226048c0718c3d209e051c47280c30c1a01944e890611c15030e06080e3187a23941578113028e048c0329061018501961558de9040a019261ec123055e044c0a386c51966123c16985e30bd2417c61e8655198a3ec63478cf8987b029c5f54c19855e044c0a38c188247038c111821f01be18241578113028e03042378fb1209e048c09b8c3d018635e6830893311ee35e4711506184c640d44e84c3d855637a40df8298818718dc61e893301862742091c2af0226051c1ad813720760a64155863711ca048c4a85027880a100c12c8fe1204d3ec611182af0226051c3628fb0a0bf029c5e04e2b81d238aa82ec0e90c6e38aa719c471011a38cc1b4505b893e12bc319504f883e)) (q (ReplayFast.packedGroup 6 0x3b4440288070a2a1e641ee865b06c20ac47fd42b5856a166c306892715b21e044048ed08b37058c237859b1da1205e0f587d784c203c4543459b900a202428a878115b2410a15ac16308de0ad42cd860d126607c42ac87d68b3711bc40b882912650ad61dc88eb1da220343ab859b0d1e07ac15a459b9da220343ab86090b3637ec12e8261201a2a0e1028dd291d7058c237835b20ae18dc7688d4d100a201c40485150f321be432d865904ba0ac44758361202d23ae1ee88e103ea2c34645482985c21bda40bc1f10ab2142c2e187cf1ade1f34054846f20261a42386c35b20d11bde7688d2707b9166e23790451dfd0d76062890b0e1a241c2ac859b018a242c3868907105223ac48184370ab211bc18883b503de0d7437b87730a2a0da40858e228def1bdc3e780b51506170a1aec45308a2205c1ae858f0f9e3b32475c0c512161c34483855911d6166e2cd890091d71c34414864d076a1b2478a481786960d3448083b512b11c36062890b105219ec31b83c1086e11bc6908f131da2039c1f983f711d620144038809101614543cc8781166204fc229838d12020c4438689030c1a0f7473b86588e1b00241e88437102e20648018e7d0c8e08140718c790e1920a6062882912152b661a68ef29053031447e842908de0d6c31b867b0d56201428a90691052240a568c42f1b79279e1fa8ea6934b10dc18883b506811fb622487d1a04a1bda3bcc355200612e23bac095040a03e43d98021182e1924386c4b9036e34fa32fc6b91d15031673f80c48217030479b40c58ef20314085865f0e1a1dd412e82630c6e16c421b835b06220ed43e889a50fda348c8338963107b140c56847d18d0a18dc2168205053e404480086090c5a1f9432c850312c51c362d884370c9a1b2424483b50ee91b6e37a80b48cbf042c131825d018a1de40748f1b0c9a16c421b86c909120ed4071865f107a268a085c0c50ef203a4216810b0c6e1c3436d87758b6216ac05385990edf2fa4383cbd9090e2e7236dc43701d210b41ad8311076a419436d87750c12348c2a9906712c6140c56c87070fa11c3631b85b1086e19343648489076a20f44fe876f1409166e0f7859a8e0f0184056834105be0d9a36dc0e9085a38ac32d80c10fde04e4386810d00c23f740228340821703142d88779086e03a4216864d1e0a3f3c7de80e30d92182416f8139091202341da86370cb61f9c3b983670ab220f450240c58ef210b41ad80c504ba098c4f3810b0d0a391450489a9040a0a7c80090110f0e182470980c11c5204e2085c26301d21c1c12e826313ce2d8c10286370216285c1e085310db618246e980088db711ac21b80e9085a197c36d80c100c23aba085c205206a030408549e781d23c14071865f0e0f18dc3af89aa8cbf0814085cf31044d03163bc843701d210b44f38b61079e03147228637021626a45a18e0b0f32372c1fd80c11a2e197c0868307026a18242818061068e1b4e2438dc2821718dc074842d040a40043f287050cb6042c30480c11ac503165b0846b079e10dc074842d0da618dc0628a1713560f045a187991b96343c1fd40c5886e03a4306867b018a39641e089a88da710dc5b0846b01d218dc36983c10ebe285a369c637079e03a421680c50c1236bc0608f0b0e0a1c1c3698e050a2a1fc418383df1cee197a6d7c2051ac709b411540c5879e10b473c865b060e03125b0c0e9141239145b04d0f860e197c0868a838a0638e24f3cfcf0c122a0a4cfc0e301c20f4421b8e7d1b5e1ecc2d1807f0f511e460da81d68edf11ac2ac860d1a1e196c81e80c10fce04e43b9808d0edd1de61ad9069085a1de481c825d04c6279c6b1808d027203043c8899f040a00247868dd293cf36744f3503981d240e4060906f1e1539b6235850b1b2639b428a83f50fce37aa81cc139011a358e8008ab583de1bd40594a898d0a08147d2477986b641a4216877904c6358c54480c1156a1e444f586b91b863c3630490010f0e384a3c8c46b01d210b43c84ab581d210b44f3806720de0422544c68504ba0d6c09c8e290d721a8c2bb8a8902062ad46ac4a8986b61a1435c86a30aee3c345448d589c5326a41028227053e22060b388809ac703a46b18ee713dd358e1ad90690ef209741318e29018204e4046810316c611ac21682e1207226ac1028d63044e28140ae81671e1a285c1dc8000a0730b84235842d0c1a0f7480087869e63059c0044e2981d210b48368b6308d61e466c987910da6375a5b1c0e916c33b9c506477986b641a4074842d20e22d840608139011a2d8c3bc89eb0d7218dc81c477988d610b41708e290c12348c2a9806706d61de40864e29885a0f743c886d31bed2d8e2168e2914112d86838835b20d203a482e846b16c227ac7988b6296c311ac074842d16c2364a82eca0920ba3cc635c8f30a0e303a42168ee913de019c086906fa0021c12834c0e320d141b64f7903513cd35662388d59185138a64f386b900ce18dc6e1810d0c1238a2835c50b00ce18dc56c50698272312e2178ee318953ff60fd8ffc9ddf09940748e8f83e2200241ec5971d1e1e143c0871b101204ec22a8eee8fdb3c6c216835b0c1218b44b185030cb21f9c3f685150df220f47094963876a0c4421b8963200d419e26c84cf067d39e6216865b0fce1fbc28a870d07ba39e40865065885a) (ReplayFast.packedGroup 6 0x15dc2ef8285045e05a457f8f1e860f18dc085835b0dee28c432d87e50fce1e646c5851516861aac4e789b3088e384217bc36b05ee097408580f700e6030c1ad864d01b2081417386d3044e055426f816902ce0c1c365905b0c6612a425a86471a7e0964120817f071b07ac5dc43078d0a410409c42f782160c1c08580f70c6e01cc1ad80d904de1b4c5188bff0cb50ace03b82f680e7042c21f836b00e60acc31b838d0c1236cc06c86578e02098432b89db0b36273a380c6090e0219ec3068f13139d1c064ed80f1047207f41168167132d0e361b582b300e6042c21f870104c2276c2378eff071a01dc69a82f7138d1c06159864d018601cc365810b050a0ab465543078c120b9e06c8e1685671cac08540738216030c1ad864d00e618243fc407386d6042c1ad82b307e6107c03982e7175d0ad61a682b485671a141b5810b01860d6c32682b30d9e370c35185530f8618dc03b830704ba09844eb81f101b2394c09c8d39011a411c80288d91d550c1e31b865b10461e640f88b4313ad01ce34280d900e50ace085836b0f8618dc1598bff0cb60b9e1308e53139d0ace1b58531021601dc31b868b087e03fc061835b0c9a0f64159825d01b21fe409c8d39208e3aaa159c46b079e2e1432d87e50fce1fc428a875707ba0acc16f82e7054e0d143a583070e023814076c0ed018d1f0e08580d90d0a042c1ad8073827203dc13782051a720a7c1138073038640ea32cc1811b850dae1b5810b0f86030c1ad8e53140e107c1e780d9027219343fc8609208e196415489a68cb318dc21f80f116860fec3cc83070cb2140c68c47f981b204e45508e530d0a10fc6e18d230d9e17642bb86e30bbe0d0c19f8073080e3c7a3e1c36b018619343e186091b86348c367857700111f0e1b5810b01b2030c4f48e53140e04e404682e108d610a41ee87870f1a362c3bb836508a23c221b5c0c314260dac4d3877f9bba202c5988e8286d7042c1b5872b81b20aa21b5c0c3142611bc085835b13d210a41b589a70dee281c170860d07ba380c3c346f781b210d47f38ee302711b4e21a8fe70c1f1f0c092436b8186042c4f48429142611bc1ad836b140e0b8430686f686d710d406d8fe70f8609d2185c4d905f90ae6395829c855303dc03b82791a7109d607b82748217030c085830a82c718b430e84b8821723ac1548163018a0d6c30786d305720974130863703d6042c7eb86850ff21dfc47888f31ff20dac20f87e50f9a140c32c85c30c12154c691477f8d0a18dc3bf47f98d0a23b43bfc205053e06c42cc86af0ecf1fe40f2410b86b6413c49988f70d0a11ac1028ff9053e1e1c808860902160f82369c0c502c6183c72286850cbe236a307c8eb055203143078a87126619860f88e6a8c1f23ac0b180c50c1e0ee4342865f11c21d9c46f460f8d722c6441442a9818a0aa4480863702c6183c47e8e451fae241a307c0c5055224041a6863702c610a41848ad90efe1e64342860f120e165c2858b0d1da9183e32f80088553058c062835b133e241c47582a911fa1a1441e836b86220ed421b8963067e137483386a485530314475890308d6058c4cf89070c6e1a2c1ad831d0a160b84004866104ba0dac41f86090c1e356c17f86d31976059c1548c54907f107c41f436b8d0a0b84235841f026a04dc060808d1b261e3428a87770fce0dac586d0190cb11986170846b083e39b43308deb018218243f381391a461dcc6b2499f86b6391435c83b911fa3c5448182e1161e338a475cf1b02c520a6342865f1ab10d760788bae82c70d740628163105225040f8864d0d9218dc7eb892f11d6249e21b83b5091123ae735891890530d740b180c511d6097413088fb124e24dc414892f0ece24646fe83c1125e029c0f5859f176a17545ec47679ff21dc43b3846b083e0c24170899f065602b46994829926e0d6c102882912322a1e0f5899e905310dc414499f9ff21e1c235841f1b26042e0858ffa924f038c09c808d03d63fea475c2b906b9204e2248447027e347c78442b983d60adc7fc8750856b3cbc0a0416386ba031415c81630c1a1824768880d0eae07ac15b825d04c2403454188e082c70ae41ae80c510260ad40b184370c9a0ed436484889047354432d42b585720d7406282b510270e344098926856b058c15c835d086e11bc062835b1046097413086370cf63b4440288070a2a1e644758a870cb20ad416f83dd133e08144794a878c6e0fcc690499f8cb2140c4b184dd1ba523ae40988e0905314c43f489630fea137411448239da220343ab8dfa9027107c2cd42b99fa60ae21c6c34d1da22024405878116620e341fb81408ef30a743bac54f06b10ae615c8163086e3efc070846f06ba03142388fcf1f7a038c63c861f05be1de41308139011a3b4440287731a66208c478877511bd1ea60f580b28ef311bc09c808d0cf63b4440288070ee61e6441442b99fa6058c1da8f150c9a1b240b183b5062210dc7df835d08de03147de80e305be19ec7688eff100a201c2a987730f3204e4046882904ba09843bc881311ae14c40fa82b9012a17bc12285a30f511de6071820520361de2414c6370cb60fcc712845306c91de607181391f9e187c21b8c7907a211c44cf84170c921de4386cd3d08c50ad628187e882c70d74062870d02c60ad4488859b8c1a11bc31b8eff1a9a))) (q (q (ReplayFast.packedGroup 6 0x1ee41ff8d4d07cb1ee433e83e514c63a9a6dcc5790709353676a8e351c461e7c3698f671485298e32286fe85f70bec276467d8cf636e474a83f307e23482291c5230ae303647b245238cfa1e7a1f2c7b9028611d436585711d4e1ee413e864501ee3f8422083eb1dfe3c2471c8441018204bc06b852307ca14b46a68673202a298a291c56514c61ebc3048dd887cb0f9418185230ce53c267f5847311653bfe6e0847f08fa0fcc1f88cac9d4f0fac45fcea71a5e1e7c68a88bf1182298c6a68f67146d34be0548d8b027e050422a8d2e9d4f38d43cf8d151d4e27522b8c7b9028611d436585711dc7036471c4ed59b8211f271cc44101ee09f40928645040a089c713c18304b1376633985e50bb20e1a6dcc67b1da915c63dc814308ea1b2c71384610d120fac71c84690ae2218e7018db88ae315c4430c41b1a2a38bc3cf83f91bb115c64318861138a0ecc6a88571070602744a64e278f72050c23a86cb07d60ab47138e390cf63b8c68a8ed59daa1e7a771cf131389389e1a783b30cb6171c15c83829b8338d43cf4d35884e03a42cf8d349b7714bc33a413d8152362c35686af08aa04f26dacd8b1b751d563a887551b82362c6da8e271a5d3b566c580a91a5e0502755c2c305353a9e7898e35088e36e2746c51d0ce937366e681089cf31a1c344840d1a7a190c3394e7785ba0b641c24b7196e202b45da4e4d9bd62782478c27111e138e633d8f751c56202c1f98db51d2938ae76f8f749c4b0c5c1d34d359a6a0502711c46908ca29da57dc59915f61ab44058db51662341c2248e669bd7109c074863f0cfe2bec2248e249a6f345469b8dea8f731ee41b983ff08ea052c3ca85551c4623e4726893501e2106c3884e2381d2388c6838e2b0f3d388e224844708ca274c31f8e2491e31914114866f0ce210147524709884e1c223dcc7b911e211d40a582ab040a0a6c33c845f04d638dc54a896507fe388c3cf80a91b161d0c71c86450832039c0a04e399b3224fa478c7b907fe388c3cf80a91b1623c470088f71a7623ea478c3ff0e86388a3dcc8f108ea052c15587b90d8208ea478c3ff11e2388e71183eb1a2a11fc23e842708d224da478c47502960ffc3cf8e2b0d820a0c1f588f1069e0ecc72c8e6d1c72005400d800f1b6602840978f07065139b634485a10cb5396600b801d05b602841d34e399ede35446d185230cdd23c66c580a91c0202a471a871f11e138d63bd80a91007050409f83f7100538ae0548e030e3e23e2714c4271d29388e23f847d084e11a44a1465b88e60d3c1d9865b1d891fbe21287ee9c2f0a1403b85311c1937ce071862f09f2348a292c5251be5383621f8eab0249382e13681ae9be7146425c4de586a6022a57ac58103b1099e1e982668253036407c868502723ebc7d38f65012e026c614802102520ff46e844ed84de036457a82e7040a13b218fc31f044d2bd606c82e70272081482d8097013a2bd217dc26f01f23d7c17d82d901b610d46998205012e3e0c0aa8de49bd704e46e180c10c1238322ddc50b0b75379e1fe83d71bcb00846e8c06b04e90ae604e82b89b67056c80d4daf869e0ea26c9c0e91f112af637d8abd024935960f88950969b0a141154a3980c20492409c6bb1b111d963b28a388f730aac13589650f710dfe1e88473069e0ecc7b7837e8b5b11cc71a43e985f60fa22b2c473069e0ecc7b785ad0ae2159469c47b9840a0a640ac829b0d0e1ee4251801d1f7e2d343198dd28f730814129829b1d7a05dc11482271a7a135c09783bc87ff10947fc879f102611ea0f2c1ef0b3207921f3c7d307ce030474643738d0a18bc71083ff06e50dbe1b784628eb7104c02f43ed8eb61ee21b9c3d11a66038c1b983ec81f3034c07c4d63813a15fc0ed84e1070935661a783af12b102d603380b49aa311cc7b78d38877b11841c183bd08c231e409c437f86fe1c326a6c3b3069e3dbc23983111df634e42b882f10b5934e625c8d3d1bcd34d638b80a90f021e7c7a04d3381c604e2693c6e907c1102e20580f51bc9346618b84189a2f098c6f94d0f89b217e266fc8b5183532ee26481609957098413288f498f30e1462ac04707c923ce0ba805e916b23cc60747ef8fca22d43f74c1787d23b246de411d823a1d525ffc0cf1fc922d66c58db511692e16039890c96c718bc5684b6182ea3f7a58cc15b02b20a62587c4d909ae36da586cdd10f092bfe26c8584950f03647bb4a319da2349c38049cf8c3e3c8a4cfc5e70da11c26234870892bf013c010495b883e257a38cc4290e3123ce1588c2291d707ac7fc86f5026e236604680b2916b389c784432986520e0241fcfc90f92387a41ec37912b920a63a88dfa9047357c05a47dd8e0a1f723fcc3bf09151fc60da829e8fcf0814113816703f51f0e0538ba086b3020c1ac472b884a256a380c46d1c451b4e1778f5e8cb7101c231465783d602d22cdc3b109150be617c8fb886d7027409b410b8af202741c140738216030c039430786120ad217bc2852091030e0a28d7e80e701cc1b5810b01860d6c326863705ee0c1c13089b30852036437b89cf08d60b842cd89db0d0a04e4046895d0cae0f7430486550d42348c36785d90bbe337a32bc7870f1a362c3bb88b50d550c1e17b836b0c6e01cc08580c306b6193418386091bfe0364208865702721a143508d230d9e) (ReplayFast.packedGroup 6 0x11dc4ef8d770916277403989bf0d0a0dbc09b4ffb80ce02da24dc6250d4e1a84736849b0cdd1b4e7fd86d313ae0ffc4ee84771c92277a7fdc6d310a61b3c36989d713a30fac4e88e979fc23452369c47508ee277c369862513ba3a5c47b814519da01cc4df809d12a13a5e23b89df0da618944ee860910a631fc4d446d390a626a406188f703d62ebc36989dc975f03a413288008da711dc4ef86b508720a1c338447790a626a47fd847704ba1b4c0a28e0911ed11de80188f710a626a40748baf0282099438987150e2e1c6c4ee85151b961be440683eb13a2108423b86351d9d11de42989a903d6400c47b826513ba0fac4e8846d08ee030408189b59d2e04e223bc10907c2019c30484771369400e7fd81450da7275c7f086d29ff7214c4d48137011a3fc669786f50f5136a66e58ff08da711a474a8d151a2236a421389d1137e26d436988f69e671b247c248539f2e23dc429814713ae04a44df8d099fc23422429cf9711ee03a442989d70d862774039842d137e39d409a89b50182019c7994ff99a5e1c12429cf9711ee109c42989df1fcb3a547f0cd2f0f3d214e23a82af10a626fc0368aff13b9214e7cb88f7084e03a47f086b710a627727f0cacd1d4f2b2c7534fdf887a39f26cdc0f31b353f5e17281269f9b02741c04a61887a0d1a24bc39b0b55094e0ad815704a5080e2608a60800f001c00182330406125c0b942b581d20ad25e8cbd5165a0c9c5e84f0b8b323c2c6d047a787fe01ca067c0f3019e1e9a5b1c17f059918be31786bd16c63c547dc86a70d42039426c83770d060c046fe858684b7050c12d42a182b605641504fb193ee01cc50a4d739ae6024a7c4c5eb03f53e0e2cc859f130937860fd81f1181d1d6635f8f8484b703dc1408de10eb2100c12d4aff95fe04d27b3cfb119f93d564ab82e89e8340c4010452385c2148a54bc5a112b10f6e2c08d2285d7009c25f832707b60bac1f685108f9300a454b87c91a093bae2648f7893cf167c77586a88ef7165c33d8ecd0f9a1dec6c589e69e6f15644c64f2f836a008257fc6b70d0a0fdc6e1821f15fd3c863628b6c9e3f05144754f0d8d6a3922785c13d0ea13b8677084b89b0b19146c24d9182862a1c7168ff3012a3642784c28f08ed3b560948d7e9d8310ec2454e2d81b21e9e1448d9a8d3f09c434f47558ea21d543d38d8b07e238b275ec6b31c913a9e3428ea7026d36c621c86b51b613abe350866f0ce213cc7304ea786ea0fda752c4390a2d39b631384cf0cdd38ee29d81b29c7316d454e4e238bfa180c1164df7899600cc6824b4584662d126d5c25f1b5537ce21b84889bb310ac6fb43658ee614541b24cb38d7232ca6e0c0df013204e26dfc379026120a66978828847318fc11c40c78176031a6cbcb55064e32fa6a6c355075933fe2db85b919fd34de1b08f7c99cf3444656cf5501652d1624c86d9152e125c1014b0d992a16dc677436585c21ffc099836482170d3c1d9810a8f73099483541b985561ee4102829904a6089c114817702ea0354318861f037212e23dcc2ab0f712bfe7d28136957b183463f423b8fc6152c27d8d610b5e1ca41ab8b370475279e4f386a894ef10e424443f9874a0ea418c80a0847b18fc11e43f78d0a1a8a1c7c391071e0fd4790438b828204fc1fb83f908a611541c54a63828e1232012c025097a0d84530c32705d10c7e18f822a939303dc32289c89473160435249c984fa3f821f9c141027e0fcc6df49c5802a006c05048bfa0461c5a1b9c3731be5150e1b885428fff10747e647b982aa3af22bac31d19cd15a60758ec08acb11a46cb419983323a92291c41d0ffd13b62108eae88172bfc1c042fb8f3e342a15cc6851f4e102420786430c82118c7d7856906a2102a094c2fb0f72050c09482b887df02742c0838285730fbc17d86850f72050c15682b8888b0d3c3428fa70aea0ecc73685650d4a13746a8440b968a1a921f7c2fb0f72050c27684451dc61f7c3428e3b088222fc2058d1507de271431f80f1195a11f2205c6850f3e1eac3ab86fb1b82380c4e4885f03e20adc12e8fa717fe2a8406c8139011a026c05b840b1471111617d87b902860ffc2228129954204a2222c68508ea11142d6865b080e1b3c76286a301b20dec09c44458a461e7c68a8f6707de28b43698a6087df3b5423f8449088a0fbc797813e8a4738d470189ca89db0bec34287b902860ffc29184ed117f16b420388bf1d8927560428d68917f1a1406c81390c4a0dec35244ed8fbe1a1471d88bf0f3e345423e8a0913fa1124222859708fe0fcc27648bf8152362c71a8a0110e3404c6cc47df81b61f7a291c68508ea148c2d6865b1ab2101c1e886cf13da3b1450586a308460dec69b45238a4634547b38a0b0da627b2291cdc1140513b6586838e85730ae41f2c0d902710bee3dc814307fe0f9423a86cd05f6148c2768ee307d611045ff80d9051236cc09c8f65011a025c04d88711c061bd43cf8d1514ea07c4059487190e235944ea80211a2a03d455e87aa89db285c276879f0f4a380c33689ab1bda140c3f944ed9a2a13b43698a0c8a473b8c1f5886108d211f43cf8e030ae2253217dc523117e1e7c70182fb13c122fe68a8f6714ee1b4c521452385f611a4291847c89db3d9c4f743e594c60f9433e87b907fe23544698a6b06fe13b445f4a638cfa)) (q (ReplayFast.packedGroup 6 0x3ea441288539fc2341a41dc45f08b6106241bc539099215746b68f80900303a479d47bb8ae640823dcc4bf064e1eea24dc3f11d9d0a06140901286bb03ac3dc427384be0984473415384e6051c1398153029205141ae849b01e211d440088e51c8a236c41b88dd00e6239c76d83b9060e237a41bc6b91c8a376c1df842f1b0d20063e18008893711d441d883705721ae424d8ea512a5126e0398d8912910d7600485b106ba126c46b8d65175d126e004826101e23a3a1aec1f106ba20ec41b895311ae1ad476d80e9071e252c1da894709361fe615b8e3f1bb10d761ae87c384be38221aec811101e239c35a835d0937097424d47b980ce10ac12f877b9b520432139cd7f029235dc0a9877b11ce235c7d287b90d7a1ae4004827311c91ee623a8d7711ce01cc46e84711d4d1dee1038d770f721f0c3bd8953133222fc74147c399661f0a3bdc7b9040e019c6bb877b001209fc60d8263137e214a3dccd77040e1af435c80090ef71a0415c87b912a51a060748e0304be2622317c61d0d01054e0a4862f02a519861708c8c82a719840a986b91f0a112c47341538cc2054c7a88145164a07ec4cc90191001054e47388e50d6a3b6c36181530ff1198633080090d7a3d440a3820720462db46ce88e48cc318dc15786610d72350c4728e5d10121cc40f281b10d0a30a2330cf85055e07ac3bd88e503f6166464d85ab0cc2249c46d477b9f0a11d40398d8911b918be3178e7f029218bc0f58db10ef51fe623885b10b3207ec64d8af90b560ec4749477b855e03a40a087170e361cc4406877b181626623bdce450ef625c2317c14901fe002435e862f04d60124169820703d21dee69780670db512362438c868897191413d897485f71914297827b0ce9052617d8997091a26740a4844a8e2303046c942fb9a5e052417d88e884b70aac12d41498e22052474b89968e23264438883eb13391c460a483ff132d1b1609e8d808293052424681450d8a3cca0a4c1491afd1b1621d87f912fe12344ce847500e5112e31b88e9085a03a42258711132d112e362800911d2217442d844b085e1dec4aa81b984d606e23bdc0e91a2d1b1673f88e8889723a42258e7f0012012410380670d8a26fc4cd46c58d8a30d2225c8e90896121c0248483175e1e9c0f8877a8897081c47480e912e60024132844a93131c146ec49738c9a2644474897312aa0aac10280650532416c7f481ba92e71084131903f0269123621c848d028a23a4606899b0d7e376c6fe8edd12fe25cc1dc901b13113036246814511d203a436181410e2e1c6c398880d181736640f28679036230a24f3ce0304be38f24bac4390d7e36ea246c6c3001212346a3899a891b0abc21c85b103e2122c246899b1f1220062cc8ea88ef7266c6ed897e889741bc6ec4433886636f21c4c9970efe253a139c1f104c22002103c2071fea0e244b882070c6e21c421d844b12de1fe472f83b912ce25cc13989688897081c438838912e211d4039844b12cd0e261038f8510e21afc4b7838908970ec44b4838f8b2e0e3c1c543898d8600241038f850d7e25bc0f88d7712e6259c2c4855903f6302a103c2070012112c46d838912e22ebc10381eb00110e2622583891a8e25ba1c4c2070012112c0f888db0ef6259c2d88eef12e210e4246848b07620e244b4477b88961dec4b985590b620d6c2c48207001207c47fe477b8896236c10380091aee3bbc4b843899f2607ec1c48c0c8897081c73d8fd5001207ec7c181eb1d51081e103844a84e719ec1a689e6840f10dc6988e7504e625fc3618e7b1faa25f44bd8975040e0e3c40487811ce109ce21b8d3108ea1b0c73d80731faa26744cc89870cf61dec78981e912a609cc6f4502388ea2374361807311cd0196135806488971b0c4b8847500e6259c790896f089625cc09a80c10f123d1c4b5444b88ea1b0c4b8807312ce1af424783b10f850e261c48f828277112c1fd844f0275375e2158dd69c9710ac725501b86120ad27a1c30901d23d0c6ec501983de266279dc42b00ce3cea80bc15702aa069a80ac33d0795385e70b896c87c30e0c03f83f8840711b41f040758c8619042fa80750be500ae0158202803f005c00f80fd1fd50f8620e83e0a02703646d95011818213b2806c04705fd400e1db89589f4b03c446b452388d6148a7a4cfa502713ca61fc80a69d630de47584ec189a63d22754cb8f181a125c60347bb806a1eea5a2c0bb16893a2e23886ce8ddf011418086ef0bf11c3e2ee870e9abf00fc3284d138a223aa40344683863a01e2041c5890b0e1a0c0414cad8aee0fda530cfe705fd21c60a28ec0871f1c6c40687170f02165c1c74803900a1c4c438477d8efa1c4c4014857887a191413d885693bf1d8c0a649dd827a38f24ebc3f10219274635d8e8a937f34bc37a830e9353036c21a8124851f1104147439186120e42147c28f024d254620f860d0c6e344a47bc6371cb91a063408f2290df16041fb41079c7e041a436c3b107011b4e2998a6088ef18a46ff440f995a11f21b7c13f1abe1ea215cc2b906de27444ee436f87fe0ae64eb88530da618d4207840908ee277c436886f06de051447b80e902821c6c40682b9137e031435589dd0cf21ad432186410d46346c79442b98da611dc4ef885313520ae44ee8c7f12a218241ed436f93ae1b4c20784090806) (q (ReplayFast.packedGroup 6 0x2c8607b80d9024b049456dcb950489046607b840302322aee12c8b951ad12a667b2900902722e5482580a1053e016c41d47e78d0a0fdc7bf829e8f7b0afc54c4111857e04442f485e703161ef4156848908061014102819f04b11ef605382bf022217742f485d10f7a40243f3846102960f94506d04b18511f9e15f814b022217a42e880a707f201fc1f247bd869e0f82133c9ef05c22832088c2bf033e07ec0c580a708e60ab40888159010a0a5414881b70142099c02b825915761ef2088c2bf055a2edc3f3812f032a067c0fd818b014e11cc0ec84cf178e2f340a5811115b6118c5b08293168e104c12c4adb880e0e9459083cb0a661b3c56d4b218b021b3456dcb2115e6078c56d4bcd825e0afc5e6845f18512f3615f819503f60764267847308c62d841d88b4710660fe418b801b1a792f1e15f846118512aee0cf8aba976f1f9c09782bf032a07ec278815f8b4e1ca40af47e7857e067c3f382ac972b01fc09c4b6d805215247ca806896c3118c3428348968f356415f81fb08e60e941d8814b0232044420c84f515463572591c4ef0f91194618e8650959300a42a44abb89a2374a556c5391ef92a8e32282ac952f0a5423147bd8c8e1ef236dc1eb1a5e1b6a54ac469084a363477c4a63803e26461dc8edc9313059c82a47758eea25fe00e8017014125ce7db801e92c307ac0f788828443088468248e980fe0e6c7c3479b897a139439a879b0a1d22fe2eb8e9c904f00dc41348ad885a3382455c085048922360a3905e91133c1480f485d88ce22b2176c4cd05d9216e1aa8a9690670b7441946a981f61aa23bacb47003d151e22e8546811302243ba47e785561f9a39dc0eb0e7507fe12981fe90930f4c6f3444592c21112423c4271b9d21160058e328aeb0d6c2ba423981e208e2419ce59003d1aa60378b6085db00dc17643918d5237e41c843f38dea1be405487a507e520be0818068904f13347aa481d8992341240acc2f06c2309a409c4c91f01112e1028dd30375104645f88cc8157059c3a240a399de33cc2d98cf4803f007c20880ab12fe3e5c1ff88cd1dd220aa00fc4110156193425a801d0946005c54a801f110e21fc458863310f6183403980a310ee2fac36483bf17b5007e54a80ab003e23ac03988a302960f9404e884c803f2a5405580731e3e005c00e80a310b619e4055864d082222c4238844b096a12ac41388130c96205400f8437103a20cc1b58483105d20ce7a18888905f0b6416e8fcc903b2084457881c904f1044055885d10222af44244813896a19342518633040a209c4098e091065209e102881311562544413481384ba374a208c0ab082223a44b9881307fe21fa409c813105e1e9c422482f8d7632b22d2c6850cbd104625884ab0b4a10442258faf0b3e2b22208ca950d0a104442d88c4882312c425585a5082202ac2258597157619347458fae882302ac1ff882f096212ac2d28411028e2312208c411089520be25884ab0b4a02ac225801d002e1af47d783ff118a028c5564825886e298a40cc60d1c0d2056132826110291c1e31c80eb1c091ac6417888c8823165c55d40ab815610444c4844b0962007425580170d62206435f88830b4a165c051870690331ac440c80ab002e0074051841113120b64412885f108e21cc7c88bd2903302ac4c4841108960b6400e80171f8e03047c28819014620944238e4b10e5209622584b10956220c2d2859717d11ac64c486c3082102ae4c4841108e202ac22586b1104a26447d788d0932311c47d4884710be25cc41988a92036226a412c67b08222624055882501ce38ac22546b1871e112a055c2af002e12ac00e80ab089612c42d782ad132110465918a95082221fc551867b16da0aac43580f10c7e3b7c3584b6d964612c400e84ab002e028c2d78bcc9647167c2254aa3952a104443f8989152a15544664411952a262422584b1003a12ac00b8b23082223345518fae882319ec2088fa9115620aa591c86b01e223a44668b1b8cf638aa551c0ab0b5e2a8a55dcb231f5d2a5677f844a933b1304778499b887a0d124cbcd8b1bb926264c4899712ff051c22584b1003a12ac00b80a512fd265e4c484711f5e12d425188b10c66235422584b1003a12ac00b8885014a16bc2cf81eb178e2fa45f38bb70d921a3c2f08be29323167c5e6498988963bfc464497f8b5e3a0245fc60d116d22ce45d860d11a120be306889a903b12d42518633172a20cc418882f104e20743068bde916310bc7df48af85b20b7404e8db8915b106c76b48ab81d238aa43cc0770a663eca423c3c1108d217e21c86bf1bb5216e2388266889722b422589731165209632288be8897216c43c88ab104a3824455882510b621e445682651162097c42f8645117e039c22588af12ab3b7c69d48ad92aa22cc4558825115a25d62138fe492ab216c43c88e988223eba455c8ab018622b2455c95511d222cc42d88791156217c2088fa891570b647af8d8f115523a616c8f5f115634543cf80a91b16216c43c8e010d8a217c7d488e90b3222ba474c27d0d6637b455d85e91635216e47488b310b622b44b9c4711f5d23a647488ad10b7216c4aac3ff116123a6345885b11620b6425a84a3028e04d40608ed31f7228c445548bf88e210e47f5485b90b61554459485b87d622ac36188ad08ca363c42f82ab152a) (ReplayFast.packedGroup 6 0x2b8c1f78aec818f2bac2758a81009a00145678ae7064e14443db849902e608cc10d8ade8177001456780bb03222b8205dc03315022acc0138005159e0f44081817f032a2b54575804d09d612fc32a82eb15ce156c18e8d12806700140c98ace800b0ebc57080bb033a00cc559800502ba0f5c0e84033953600cc0638aeb098602ec00283af15c2057420383fd058a2adc08d83e115ba1524392874f03a200e41cc8f3502ae0c747a28ad51db20f340648aef0b620c8c74e43e1875e2b840ce80ba858b0ebc57080bb033a0b12163c03f1a1d0b1605d803f000a05741e88a9b058a0f8418142c5894a13641cc81d48193130c275850e818f02ec1d781a315c102ee05d82c515ba0ebc0cf8ae081772a04002815d15d6031c05d8ae901920762063caeb150200a42a487250e9e130c1628add018e0ebc5708ae90ac62bbc272850f0a2216c43268af3058e1b3a2b1ca9b058a2b742eb80c7000a057420383fd07363a741e483cd068a0ddc0ec42c595d22a6c54081e90cb615a457582c50b9e0c740638562858b2a040f4865b0ad20b1232dca810cb602b4547465b95022a6c063865b15d60f3416286d58b9e3a72162caeb075e2b8457781e10589196e014854915361c943a784c31db22bbc4748ad509d607bc2874569800a057405d80c903a90f361ad8379104e2b9a191c48715e50b160c68ad4818f2ba40638af281930f4418e832715ce0ddc18540c7890e2ada05dc3d10cb5001657980050dfa00140fd8005075e2b841628ab6800b2b741d78ae1050e2b8c1d78ae104fe2bcc22f800515de02ec57880c70d161a940a985c70d9d031e57981490d921a3c2e38aec81770ebc570845f04320a7a002c7e715d6130c1d78ae102c21c943a784c50e421c0c38e86d915e616dc2728ebf0a1a09b414283230c12088c10c8ab315be00cc41e80bb0292031c06480050ad21db2191caf315c60f44578832302921a3c3068aed10922632191c42915e6117c1e683d10d161a940a9884911ca263415c899301d6345436a879f06461c1a424c5df15d120f6345869d0e6a2bb23f3caf3075e2b8433487e715aa09fc41e81e115dd20f62e686c90d9e1a2c0a947e7875e063457047bd95e62adc1618ae48f3b14fc2d446fd8bd62ba232dc31d064e2b9c41e8ae887c30ce457443af875e2a6c1f08111156d0f861f08ae30e421b9c2a08adc888b087c09c43ef8d4a1a3c0a443e187c20f4426684c915ce2bb437186e1151d0f866828033005e2acc54783d7825e2ada1d7c45f05390e862ea86c8873300e41e983d700fe257a15fc3fd20a105ae5a286ea8233166476641118232029c15f816b062204441a783af1ab2163c2ea83990da60ab4551827b115606241028c2904b219e40738edf0d590446053816b062204640888473057e0f840a583b5200e121419f8bdb158206740c983a10baa04e45e3906708ae0f445b043e1814e05ac18881190222402423982bf028a10fc5e685eb07c201dc1a283ef0dfa20ec2fc8d0f09ba3c2435286d087df2a8c36743e181ee0ab213cc361162105ae13c816a877b2d1c1d242798232029c15f8279077a1b3c22286ca877b029c1a78119057e0ec41cc85e10baa0f821ccc1fb07de1b2213cc0a7069e046408882bf154609e41d8848510be0ab40fd8f65013a09ec1c08c550ce509e615f814b08822a8c08c81110fce09f44e480f70ce609e43428abb0d9a04bc2f083bc84f30afc0a580a7069e402423982a904f2386c424832884f30afc053834f0232196c0fd86cd013a160463c8f6482d70afc156811912fe029c50684870f7a081483482790bc2175435c879d08c20a547b783f91532006c03f80c11a7a0e64136816b045218240a48bb714621e9c4bb4bb7931e25c41018b219a5e1e1a3cec11904f2175405382bf168e30a41d281f50f3909e608c82bf0d9209b4342827895332e541fc47bda012051479a8119090a044415f86bf154607ec13d87830ce61ef41288a988f7b0afc0fd87bd04f1169e24e849f0b4d1ef64bf80a7052a0a4c41d8abb04b20c5c097817f0f7a34f2506c119057e052c50686cb088209f45904a0da0120afc3428bb7141a04e25dbc2bf15552a660b381aa94db01fc6b447e7857e0ab21ccc16f03b10aa61e8846284f30afc0fd90091852059c7bf904b178d08fe20d8a6c824b10747084119857e0ab40538119072e0e64239823f07a2118c092814b07620ed4834412581ee036c21a883b0492049211fc2bf014e046411f83b90296036415f82ad014e04641dc814b01ee0e5c2398279024a0ff42018abb08c508fe15f82ad023204440fd82a90296120c3f38139172a2b040e48d69014206ac02b823f04922a623f3c119057e052c24180a7076207ec1568111025e08140b3826d1ba61f9c5e38bb7205d2f1e15f8bc703f50aa615f81fb055a04640a282a90ae20f2a154c2bf04f207ec05383991c3604448048d5900ee0aa421f8345025e1fd46878bc783b227545e34bdb92b235d41ab8244979b10fc03b8d74978f0afc0fd811103b222ac0d5484980fe04bc4248462976f2a8c33a47bd89ae076208cc2bf014e07a415687bd0232052c244840108061014102825902e235a40438d53074a19e42c781e70e6220243564abb85262aea08cc2bf055a081408c4b4788e6101c1cf846282330afc15687bd0232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d546278cc518ce130c27587c8805b00b4146416b807204e2016ca1d190a00b45268cb90dfe07ac545402d805a0aac65c402d997228746118143190a0aec15e88ad0a5e05ac6378bc9014e22ac7938085035e071401648ad990a2a3c525826302d62f246378995115622b237fcaa30dfd293e26487c8851b0a3450e8c8503d607bc5074a1d9972308c167c11117910a365408a9f190a287414682cf05562f240b58c6f115608d40e281c3149d2a7e0f98a81960e2c247498a80953b365c6624a9b970a245a54cc3b919852a3e4de807313b12a2e4fa807314212a0e47f807312112876541807314392a0e0f78a5282d707740ef816a950316245228cc8878b0f146614a6f815a2d52528c1471845293e5c081d7190a02b45e488ab16a929165228148949b052c6114a4b923e01cc49d4a45932615644bc42c380724072031c13f0b3e018a15ec2bd05850b267cf82d0857b0b2415e90288587304c65482c3194528760f78a78941b019c5ae42c9859232e24bbcd3d12ed15461db8551205527ce2cf8ec6872318dc1c849df83ee1b0416749cf83ee3eea4e4cd6b1f9105ae665816b179126ee10287be931301345b64977994a0a723cdc5b30f35257e2b18f008237189c08d42e3897a0b8a11bc029046d0b161b082c487331a1c1cc485b808a3ac2324c3b710b5151e22c854686cb11ac1b24083812a020a11dc23b02c9031607f80c48c6319242a845a18d0e273a2a8c4130c8e3c3a1f4c3531a710be631882f881cb03941f445118b4206dc2a842a188e6192468c41ad854206b429385108a2f0b6c16e8516923b03ec0ba8258915b059c11a489f9e6e052244ec1f10c31212669e8ee0907b0f445878348905f0e9c00f444b84da112a412c26d15051ef63de8228902b06dc0da84b90042192454f47f18c8619043dd47ef8a5a0b7c3f446fd83ea1bf23f3c52d087a1fa210dc6850c82083410d47bf82ce374c3dece4f044d1ede1d88ec48edb1fc43d9473b82ee069a396c49d0a4e41522fac3b11d0d16a60fa85f4895f12a425785a88beb15cc29385f48b4b1a2c2d281528e0f0ff42d6455186aa154237ec52f1311049e07a81268dd7401476643e183de0f8236bc5b9185919de2cf859914bd165e230829a80cb182403243918b2e0e4232dc46107010b261648c1c8cab135426f86728a2f0eb400f42b38dae1cb471d407580ea19ba0d6c1ad154a06a212dc37903b506661598199149e195452585171e22096c4dd45178caa292c0cc8a4f0e5624720ccc19905650a0e2cc813c8333066428b86551496109c32d82830f3d196e32a8a4b1d2a155452842838caa292c6c582831bd626ea141c28303320194155862505a229443608d3b1499066632a8a4b0cb606644f981430f2a24744ba8a50823b111c08e465b93761954525819913e6050c6f5891c8cab1954061891c8cab19544f9865b14a23ba433b465b8caa27cc32d86778d86293a32dc65513e619dc5268e45143a1af432d891d00ce09fc0fc8dc30cba18243b689ba8cef196c48e8677143a1a7e03389be8cef19544f986bd1049196e7a882b393e6066632d8a51056626ec32a8a4b0d3e24740cc86768d3f1a7c526865515f6292a34fc2b313761954525889f113a196c528869f0cef0ffc52745179afe2472159c6551496227c44e8deb1e2218fc48e8a4f088219dc28b8a511c5e108c50e8eff0566291233bca4d07db03c41f6419984fa191422080f7040a18941158229033219ca32ac6eb0dfa247432a8a4d0e0e293c33b8edb1c8a26ec1dc8a1d04be3d0c52246fd8caa29343838759149d195632a8707149d195637e89bb1c061d4432a8a51164a247412f8da08cab030c32a891c8e0f39fc78f891c8dfb19dc375c65b14a119de0f58db1149e2ebc6a1891c8cb7195448e80c30cfa292a32ac1eb0cf618644dd8e0904ba0994527897702ce08141138dd3018234bc0748d211c560604382879f07e229146eb8e95021228745258061076a352a30ccd7b04be3992044c089152d0bb64ef82ec8c2f3f1c1bc8f148c0f17f432545af8802100c28045698d0a0a7a2b1c2db05ba0e9400f455b84160a6a295c54b0b5d144628d84b8824b11ac09244bf8fde38621b3c2e106cd124e33b861688173b2c5b243ef893a2a9a197c32f1a150fb676f8fca87c334bc2cc87cd0b7d0f5e3428137079b06fc14e43af826e07341fb4399841a181a145c48b091e10e4364411f85163d3c08f43238f3e3442139cdcb0e76030445640bb817609cc4a9416382c6398435042eb809e0e6c54542e38b662a72162c4c700620ba213ccc07167202b45ba42478ba2175c1a3421d893a3e3210dc6190c0d083e1078606842b091c20c417f902a2dd20b9ca6f1c2a106c210893a82d70b8c633415d881616220abc279162d046e143852a818f08bc34e8ca68177099413988d680671d843e387bf0926143a013c3ed0a1d0016571802715ba0014567845f00660ac45708215053d00ce3de80051e622b3a013c005159e059c0198a81000a2b3c05d82251566009c0bf8191032a2b545708aeb009a13ac0638ae7064e20bc375849902e608cc10e8ade818f01340028acf044a2acc01383d10ab60c7410e882f02d62b7a05dc033000a2b3c22f83d1080e0ff457880bb02fe06440ca8ad515c22bac25f8655018e1fd42ad834706ee) (ReplayFast.packedGroup 6 0x1d6a10ec31d0795080665b8111184107e602887b483bb3cfc35141978a96390a0c8c4f10e51063e1ac8462831b04bc6254187858606ba080c27b1e7103b63d9825881932cac0568b6e810711cc1cb8a9680f702b45bf405f863a0c02019ceb71db100c601686f11ef100b60178d70805706fc3c94025943a330c0128ccb1c362f22012c02b004a0db46428b071612077c6378a97197100ae6618c85006200ac0198ccb030600b46334033805600c40c88c848063330c6648c85189e00941ad80331702076c017803118ce017c66285b904963df439185390a761bcc6658c6f012601ec6b04031805e3214264802b004a0d6c018405f831e00aa019ccc9190a313c264802b004a0d6c1bc8cbf006e00cc66285b9103a1c9426282e30abe332c29d828d18dd00ce627803719923214264818f18ce00c640e8725098a38e4665802d851a020a015c02b16aa3214661802506f6061a015cb55190a061c6618cc9005a2d54642802506b60de465f84c7006233142dc8d97006600aa018cc85199200c466585cf09e22c1c5848bc907363502018c379197e131c1ad8e390f8a1d740f0802b18ce0614662402d96aa3214012802d030e0dec661402d96aa32140c38cc3004a0d6c6428cc9189e13245aa8029103a1c942628e39199600b45e48c850fc623a463781dd18cd00b604e8025805a009401880c9039a017c01c819681070774637405f960e2c24064805f0086136c66181cd0bc6020c04f405f9986313c06481cd08ea178c1e3821d054a2d5482980ed198a073402f84d71eb633343508cbf08c23ae403f809f00822fc46fb87630f71017e0e68b071612017a076c1cd160e2c24192870e8193330c642847517920d7c66581df195e31ba018c025005a00c40648193189e332423a8cc3099203b46628101063a0ce465f82e9029a332c392874f02c504061e5803903ea065a076c5e92029032601280c9199232146278031005a0634661831d09922c1419c833d197e331401b814d094e16e439087250836345438184c50e9e1e7c3d1850f0a261e6424a84e709d215747028afd12b60404076418d9986321423a83cb03f2173c66581e1031e319a018c025006206340e48043032f0aec04f418d804a00c4064ccc317923214021807f013e070c63781dd18ce23a40cb403196aa3324012802d189e13240188c8510261c943a7818d063a2f241008cc50b723b640648ccb18ce23a4661420199862f2403f84750daa332c5e481e11ad2319a0c6cb55005a00940188475198606340fcc3cb07863c9c5e4418d805a00946278c851992330c23a8ec1197e07e425383d9079616c42e78ccb03c220dc633868b0a5e0634611812f0e8907e66278cc9198600947608cbf10261c9426287210e0613240168475079616c42e78ccb0a72157c170802900ce308c09780cb17e100c66648c4f09922d5423a8cc3102600c4392885b008a13143a78cc5209631bc100831d03f1080666184751d920f2c66685b10bae347466584690d1a13940b1850d0846193c6f841f982c60ba466541638b662b5a018ccbf198611d45aa84c9029a1c943a7803107960c742538d150f561bec0f488d8806316c42f485d7198a332c1938ad6804b00940188cbf03f20ce46614031804a07e401882cf170232141008cc9198600b423a816318de2f241af819783be332a0b1c33d0666136c0aa85451ec207142c583b70b923c1475e801f00ee065c0b18ca91e7a04dc05d804884030c7415e84c7058a1d8401387c7198601f45e4820118dd0b3e018819303f100c60fc8b81004a0c740168475189e13341678cc900623214661833d198a092c392874f1db22f24665835f8b923a72018cb81004a07e41678cc9005a11d45838b091986178c0188c6f05d2332c0f1818918cd0ba645f8bc880630704749860a804f00c401342cf989e1334018831d12ae0b12100c33d05d633141718cca83f32e045aa8a1d015a321202fc3250b0d009602f8025197e3bb401f8fe71e6a2f220c8c18303c2319a012c2cf0322017c0128c85198617246658bc903be22ac637419180be009466182cf032200b423a83c31792066c7934191859e2e040168c4f19920d842d88cc308ea0f0c5e4839b155a332a02fc025190a29bc5c04025859e064401240279ae60ba2012c2cf0b62009401684751992330c2eb83c3199614e40c98c4f004e32fc01f8a611d923cd479281f503f2067402f80091952210c05d40279a6e2e02012cb81059e08042d88cc30bd2175c6658cc509ca12f45aa802d004a32fc1af8c4f102620dc7bd87251ed21d3c3cf8e510a19009627284bd064e009c01242cf805a11d41e58cc2857b0d846618339197d0a361758bc8830f02b45c0402d805a0a340c342bb80fe2f22146cbc91532029a100ccc90323178c6614187805a061c6aa802d0576061c642802d051a06441e28961160e2c24100843914ee191413d86710cea134428f8bc9138a0e5c386420183de3ec20c3c02d14a20a3461182cf03f608040fd8231030e209475187650302062c0c48a9c80bf08c402580fb02ea0c64633805f0342064c662883f189d0aee49380a717910a361568cb8840308c41028d9f193e07040de81bf1992313c5c08139099200bc682871d0e461b643b08201058a17ec65f8181199906460f58c84830f06740c8819f030e)) (q (ReplayFast.packedGroup 6 0x344413f85fb026e0dac0468d7914b1046603a827f023207cc08941198232047c1b58a8e823f09fc03a85fb02320ae4212847f05061e7a08cc07504fe17ec15783ed1e220dac08c40c990461c7a03ac1f3019201d413f81471bd1035e13487910f650326064811f01ae07dc53e42c9813204bc60b4269813224c208fc1f7023d094e0338b58823f032406b88c9118e047c074807504fe0aac33d8d210c6a367c1028dc1036a12420b8c17101ce096208fc1f70192035c03a88c7119224ec0a180f9150e036404a811e8193035c06481f70de20c8c52e40c9819207de03a827f0556094c03a80f904fe0aac4ef8d851b3e1dd407d8dc11e5d03260fb846901ae01d4118827f055e0aac37887651d46367c16480c1025e2754384869300c209a439f87490546009416580c883ef035c378832b03ee0c32195c0d70de21b1c0ff89cc861b01d413f8de903ff050c191892281af193406b83ff0eaa3d9407181fe81af0c341ff80d70c9a18dc33d8143205a292a186c30d013a34ca186c64d03ff01d407c827f0556367c1028dc1036e06d414d85970d0e0c340fb88af1ac607fa186c0750556081414d86871b3e06d40db8dc101f2027413f86c70eea19740ff81c1037a3cfc11482f11289061e28a818685a7059c0ed41878dd21c0206bc07504fe0abc06b836b05a6061c3ad42d386d6035c03a827f055e3bd408c818783ee37a208cc06d14a5035e2d8864d0d8e273203ac18704fe01d4446811905721b0c0a380d705a61a7c4db42d39faa0e3c4e540d780ea04640a3847501ae01cc1b589c281af01d413f888d02320ae423a80d70656093a0c3c11900ea061c06188fa830f01d408c86c305a6030c47c41338ab207bc2cc863f0dd5046608c827f00ea2234361813301d6061c31f86d508aa34820c3c133023209fc03a888d028e11d40c3830d06be01cc7818a24861b10b4131809d207e04c20c3c27f111a051c23a8e751faa0d7c039838f149104ce08c8075028e3fbc13f86c30266234c46a89430876049c0668d94826701d408c813308ea01cc13f888d028e0dac1af8d9d144904ce0a386c308ea39d4061835882330c3403a811904fe2234361814708ea061c1b6867b05a6248c6ee846f0ab2201440487730a2a35bc3c086910c123f3c49a900b125a3f5454d836702661ffa169c11900ea11d4361827f111a061c1b682d3065703043c480e307890b4e1278074830f03646ca8074823301d406bc14706d5033e0f7811880eb035c03a89db0de21ee203ac0d705a6061c33d80cf11ea1c7c38d880d1a760ae40fb871f0e36203438a876b10ca21a443588670c9a09fc7ba902d0d5a271c1f883f50c7a18ec2ce8075065626ca0c3c46901ae0b4c42981868657019c196899d0655061e25e8187057112f613f89cf02860c8c37888ee830f19ec6da8d9881af035c3bf82d3119a232c6c8893d04fe3a0c38b81f302ce1be4398818714f607bc2cc8fc103ce28f40b88533034d061e13f89df0d8207dc37e852f02ce0b347ce8845030e1b941488fd8850318fc81640d79bd6035a11fc125097a15ba06bc2d3019e0fac3cc86f1047d033e13f814301ae2a1c7168281019e273c04a80f50eea00823ccc46910c51c365dc86ff965e02b45b9423f926e08fc49242d38f320b4c3e082d30f321bfc23489750e191f063e289d88f330ffc31b82d30f821f1c13f87988f8f0ffc31b82d3127a03c43af47c5927603ac7958a7c8f83276c81b88f48b0f3f8423d42c984fe0b22169c1431afa07cc06c814304fe0b4c2c386c68f730c8c4e147b5864627023ccc2731685061e0c381d08f2701bc81942139a7a008414d821312ed049e03581268ecf0b6c16e801f12fe2cda3b1c22f017a08a23b0cb5f1bad197613f865c859b190c21e8e8c85930b24166475d88ce11940cc40d78132035c7bb475b80da296a3aac07314ad1cb620f881884b70ddc12d472997ca16cc5f0470f94ae01cc53e43239a5e0c8a12ac6370cf6183412a895a8e1b218c47c46ff9c9a250a378c12906d51b5653f89e10c7e20e235dcb35167e1a3c59e46a196323d02349c42701d23734683468d8cfe0ae2329c67f12a501d61db80748c9f0814155826b1d462d8c3de40758d821a4c29680748c17056c0aa82288bf71aec61e45e98b66324a2e7c15b094a055425b86330451161e0b3872d1f8512f630480c1045d0b1665582c482c712f40b1455f81f623ca288c6890a2115760ac881487d3006c1f443bd877a0ea22a8c2870df908ee3218e5482cb059411d453b8b322afa27dc4fb0be5148e2cf87671ee902a63a887550152362c2248447169d144e30d8f228a1b01cc49644eb833a19d226bcb7b09ae32621b1c3630ff619ba274c5030c12148a273cb5b164e0d845b444d786c23232264cf431b4e200209dc309085a03a47a188010f82194c09d44c780ce2d92253cf251acd125602a8d4485c711b4171435986b2250a211c5f50b8e1eda028c05100aa35221f1c78707c50f160398198878709f4737436d86da24fa1bdc8eb127d0856124821486db01cc490435f80e6296a1acc07312490cce17a855085d32ccc602832718110b8e2378198859f3f441d542bd812a04bc77b41c7838e0af2162c90504c6269a161c2db05ba20ba15ec0811c1d0aee04b80cd026905961558164819303245d8428d882e) (ReplayFast.packedGroup 6 0x12408d842d040d046e08d8049090e047a08dc11b0092054c33d8169037207b434f826483db046c02481530cf605a40dc81ed06221b4c03089be82d3054c33d81b904e5046e02481b904ee2144427864501d210e40a9867b060e26144148141205a34bc12e871b07e21e1c40683eb01f2081408d86ad02ba24742c7846d0f7a05a44af802106ae2e541de82251cf10c1e024827f82a603a458d42778722012213ac71f0e36203469d411f809206e421c81530cf6122408f83b510ae07b60f682739e260ae20f6c38f03e218644a5411f809210e424480e90372054c33d868b03da099434080671aca0ae43fc838f04ba252c1d883eb0b12047c0ae83630ab20b842ba8b5a84cb25bc44e894683db012421c84890372054c0f683b1085a259c4b782418ab20f820f6c049087206e432281ed130a1a7c4b441ed871e13244b741b988721d6435f885f1dba0ee46fe82fb03723e9446e88df060e236a0dcc1b91292252c80d894683731dfc0a9411f92f622744a4409b81360994024815312a2039204dc04902a603941ec864d0d16030c408880f00e63b4446e8805146225440c380c104ba02ec04d8097040a03e4010831f0c8e2472024c04911c63e5c08f41659a5e1bd208fc04911c603646bf83e5088e09d4214894e809301244a780ff023e00245a182810cf6052413f855504e62652024c0ff023e00240748205055638c413582991c6e165c751829b03da15340b2899504820eb403981b90c6e260c4bc8f4312da2e441f3804883db052407f811f001209dc2ca411f91c60abc08f8149071226540398baf18fe25e43048b1d03d90e26157811f0292238c31282af1c92348c35989931e16097c4a7814b151204da08fc67b023e3c4c4a7411f8012052c475811f132906e6471825d04ca00241558009109621341c481b9009204da1c4c07312f203e4425884d012e026c01081751d4509d604d8043007225e406c8073132a0a24220822f04ea18941c4442981e200245ff884b109a10a40fe863f047209844ca8b1f0042020461486791a4110a65ff8009050a2d3411384df0c12380c3f287870fee12444ca80731f6a25e420f842902ba1f4c4b644918c12212c42683eb0c4a2c7c0ae8149004219ec23680970d2225e42fc8a45024a385a223c12f040a09bc07b8227088e26543228e270ed1111e426884b0012081407c807312f2111c0978097029609bc11380430042409c6e8444787ca04e447180c105a340043828d92823f238c13b8009023e10b44b6411f84ee1a2c1f5815d05a209c43228e990c1210f433d88e301d238ac0a089830fde047a216c0670db50b4600489930d9a378213bc3eb055e012413b88e302ba1084155879505a20524360846d132634ec40285150c9d108e5f5868f17c908f647384270ca5079e075825f047a078415b41718b3234ec404880b0e622cc40f3817102810f367ba838b9a3e0e2a072c0e502b90d9e7688c7f100e18246e5871115a10d7e0a280db040e04c41af831d1895039607282f98012051c103831d05f10d7e2c68dbf1f8d0be62c680e31f7a04c41bc8c4a81cb054c768880b16621c7c475835f01e20514072826d11ad0396217847108ea0f447df8073028a237446b880f01ca0be410285a101c621243d8905886bf3b9c0a9415d86be262c0a9867b02ba051447080e906ce3b944c7436786be262c1e6898d06ce3b741dc8980879b0d7c4c5815d028a23841c8c0e912aa054a0aec15d02690d9e1af898b072225ac1b3898f0eb2217c470901b03310d9e1b3835f131623ac0a2813b11c10e461af898b02a63dac6fe88e10d7e3ba44c7415d86ce0d7c4c580c101b223841e6896b02ba26041c7898d0e3e37f438a86bf1b96364c4c7415d879a25ac1c8812f06be262c0a9868b06220ed4493842d069e17d43db84230a7e0572216c35f1316054c345819900e6263c76e898d113e0f821e6c0d911c203a406083af9ff2375a1c8c0d911c20d9c1af898b11d6263c6a3898d0d3e081a1b3c00906be262c361898f0c6e051c10381530cf601cc0cc8f21131a0e444c083b110e240b4470435f86be25346f588e11c061e7c6bf81291a2206621afc3ff131e0d7c1b38149075e0abc1e6812907bb1a1475e820504e21894614900f1a450f361b3814907fe263c09b83c58c4a2a2469143af8012012457f436786be25d4470435f87fe3b8c4c7423383d208cc675432d813a2bd2195c15919490c365868cf48597323c2f48c90846716dc67841ff87fe27e20fbc351070507ce21a80dd0c1d050e0da8568823f11b4389871b0a2a203424d83dc81632efc5dd8233174d01d603a85550161044e1918a58816301d43ca81f3023e044c0588143028e27620a1c0b1028e23d431b80e9028507ce0f9811f022602c40a380750d0a03c449d863f1a42274422a883914f107ce08f863901e202c40a3814380ea1a14058807313a2050c7598a5282871a147b2886f1472087c755411f822602c41ff811f11f204a468489c0823f02c41ff81291bd607fa08cc4471b89044e0a180b180ea02c435b89cc816301d4058827f026e0aac6f48685079902c603a827f0162044c35e83ae8163047c08c807513b209fc2fd8a79026e02340f785991f9620240f986f90e6219b405881e7106a1fca08fc119023e0dac3da411f823201d470186f50f3e))) (q (q (ReplayFast.packedGroup 6 0x7f41568e8487130dfc15c80f10c7e0e243af8a7a8713002406c82ab001229e40398f6514a50dfe06c835f801208141af436586460662196c32d00110d8e17286728557036431282f684d70aac1358b631d450d7e0b3826d044d09a62a581d680230044134432b80220caa06bc01101ad084e008821286670044350432f80220cca15ec01105790aee00882ba81db0044076431f802218c20d6c01103590c1e008855c860b00443f842f980221db2172c0111b8d0b7600887ba85b700447eb42d980221492169c0111a710b0e0088d50850300441bf427f8022398a13bc01105c909960088736849f0044182423d80221eca103c0110819080e0088e6083f700446d140cd8022033206ac01101a907b60088d3c83cf004469f41d98022346a0ebc01109710086008802083a700441f441bb89fe09620dcc577001105c621284be82d31bc4004415d8d2a00220a4c1d30011051e3428fa6828b3fbc004411f87b6002208ec63f13e502d62138dad023a186204ec49d1e31020e00881590f2d01f600886a71cda10e47574027813a002200fc0750d95004600882d91ebe22c400ec07518f500463ba801f003a004200bc579001100464b98017003e0b7403a81690022009c443888510f621dc306885d10e601f4041900280fb25cc03a8027110e005c442887b0c1a004443b84b5094618cc25885830da237244414027802225cc00f82d905ba0b6c03e8027118222a40f5897f075a0b0c59b8f070bae198444d4027804e3bd40b440838b1e2a540b4407d82d2009c21281b912e611e43cf8d8b00fa23dc468407d802e25cc03a81690372009c21284790f3e362c36884a3002212c42c184b50c66258403e8d3b117501f621284790f3e362c16c860d19d2340403e8d3b114901f61b0840e804f00440b4801712e622f446a88a70836009c46782d71e59009e0b48017117a106c00888a712e6235425a84a30c66007c16e800903d63a543cf87ab1b161bec0139003113215bc05a80c105ee20c2013c58f0cf61ab2008c1710962128c4b981470b0a154c1ad801700220b7404e81450652020c013811f119d009e25a8017094625cc31984ab0a6a01d43688cfd171605a40dc842508f21e8428a802711a222ec44a86e90405009e16c8ce90982142c4398027104e07c403e8c61193a06f463b4083894612ac00b853500ea25cc36881690372007c1e98149023e10940ae86b108f23f143d2866d0b76163c0ef851718ea020c66c41b992e6119423488c0823f05a400b897300ea12d42518633110a226408f883101b20bda0b4c1690372051e0a380088373005c4b9807510fe06e446281f11192104425a84a30c661b4464e8169096212ac2c281cd038205146ae8f5719f906e60b48171803e042e085800882d3005c4b98075116e232420884b5094618cc45181690d96007c16c8ce905c233dc1db889082d3228c00b88c912e610444668075096a128c31984b1118a160c3688dc882bb25cc28586b0829325cc00b88b3119d00761dc8832802f05c40a4815d00ea1dd40b48891003a004400b80790372052c5a041b990fe019c0dc85eb03d6052c59941b98ac62d942ea81eb169505c6531877482d3007c16c87e682bb05240a9c4271fc211fa0a4c01d003e1dd44c8882b0012042c1918820828f027473b4145803e0b6416e809d1bc5047e03381f1065d046e33d8618813f363c15c401d803a027c676401d92e620cc0a2811f0ae2036400e811b10f20f2a08dc1f5013e0b4a00ec2890962007425185830b92177c2ed8517048a046a08fc09f01b20a2416c801f05ba12c4251811f1cee0e041d98584823f027c25884a30b16051c08f8832828f12c400e81bb0091047e25184b10b1621e41e5852f013e12c400e81bb0ece043c0c9811b88822102087c1d70011039631283da81771d7423e409f803e11cc7d48011003a12ac3ba80bb0aa2027a05dc01f0eea0ecc419407580ea0022024c1d9001301240ae800908ea0fac07280bb02960ffc7af8e5305be05242b28453025234cc4be808d1a223eac68640e580120ffc024815d01ca043c1f5800911ce37ac4b2895281cb01240ae810f001238840a4846901ca09ac1ff804902ba0fac11e800881cb0024024815d1c420524234810f01c60fac05d83ff11ce04a42138b010ca502ee0248f4702b9026e20d846500cb11ec3d587570f3e362c39c863f03ce1aba024ce97001301240a9806501ca00240608a308013012404d824f00110196024809b00121b0c03288e71b2a012404d80090d86019406c88e680cb012404d80090d86054c05d815d08da19ec0a3820700ce03a409a82810182254c03284ec8177012417c809b8176047c08d8049013605a44738871028a0d7c1df83b902ba25f44c3834d06ca1df20b4c42d0177047c04d811b10b2215402481530cf6081c4b881450782239c0748169130e0c44414814101761c6c07c880d0a621ab439b858f06ae0e920b4c09b02360124103814504fe239a08fc11b01360abc02481530d161b244cc811f12e2249c1c78986823f026c08d82af0092054c3458f33085a239a08dc0490372054c33d811b023e21c447281eb1052097478988d70c8a08140b8411f823601240dc8153023e0514472838f11be0ec412088dc823f01240dc82af03d607ec5c780a7201204dc1d88eba8237) (ReplayFast.packedGroup 6 0x1dfc4db826d01d2108423781410e26145425a41bb869e06ea1c5c59f07161aba1cec017004e07d41b6c16703b50c2e27b84fa843317f4769410b96aa2dac3478b68813f086404282af07720564085836d08c2153c2a3824513aa07d404f8caf061608342148fa0861717bc28d830a871b0ee421b8fd51fba39f416c812f0bfa2b4204fc36d07720864042813903ea275412284610216151c2a782af02b2027c2f881c508523e8c0d2409f826e028402b8245073e042c2a3845d055e0ee423884850e9a0e3415682a1063e191c16e809f03b50e3623085970c0606b21b6c3b90432021479481f506da0ee40ac854b05860ef4132436d87720864042810b02b22b0444089d507f2152c161849b0b9a06a2132c16f03b5086610c831908020ee40ac848904ca17540df836c84cb0ee410c840109120c640ac8265195e171c1b6c3a906ae0a5e06f813884cb086420083b909120c5c18c82af02b209942e683a906ae05b4293895f042603e415642658772100424583170632101c20a85ef073a152c238846302b205b423882d3052e05bc15e81da84330ee46a283a70756168c1b684890baa171c2e6821882db02640b681da84330ee41ab848b08c20abc0ac8491071a059c0ed812f06be0ab482a85970ab6083410c826509c60caa1c6cfcf1f36187c195437b83d62e3a1b6c3b906da12145cb436d83ea0e320b5c6e502d601e206fc0df01a60082041c0d301be020a166c31705990c2e16e81d70a4e17ba166c51b1e79027e26d809e85970eac134c4010911095e1d68386847b13c41344233840a09bc11341bb830e129c03c4187809e1252094c27b0e7503460688020823f1a1414e40e5859608cc2dc8cea813f13542f7408b81ca022c04f8075120e0dcc49981290572380c3f2869702961ad449f836d083e3ed4304811e8253022c04f8075030e0f7478681290641039604583f70aa6370c30480e5122a06ec49087a7127e2c0c499830b08d60b840928b13162a1e347d687771d2106ee23c808a81cb027c07281291a4a0c82072c08b12421e9c724893e8117250404580d78efe0ae2045c075013e052c0c38271040a03e407280751542250423b846d0c8a19ec04f882d087204e406080df1a5e1e1c12b826b052a0a7c0f3845f08c206ec073823d1c563484045892b07e204441ef80d705be21b409142958c8a09c412b8205052a144c17c830684d71954313822884af081412b823b9b3e06d411e409f86d6027c23a836d1aee250433d8f130572039409b409f86d6248403a832108ce027c34281370a6a0ae433f841b09be24ca04fc075120e0c844a086cd06f63d1c04f89330262363c06082b90f5e081430488f084571c1c2cd409f9e8e039404f893281cb20b429a8689030e08ac0fd8271040a116c22f80750c12061c416847704d60b3448a823b01ca21740138920847710e4008823a84d7191433380950022026427f80ec8457061c1388205011a08ac114812f04d63fc44834535830e20b407c8513040a09c414f85350c4e004404c83068a6b070c1144511923a00821f1c6251a45061e0c38511055e1b3c23a836d004e061c28882af0d9224fc367847506da04e40608137090e11dc1ec904f075a047c1c3860905be34bc1f14517804e0eb42fa451180ea241a0c3c93f08ee0ffc1b6818708f225020c3ced1100a009c0c344778a22044c19080751a862504499842f08ee24fc364836d1da23d4c6928809101624ac48a878116623bcc229813e88ef044c1908d4307d624ca089c511022624cc76a83648227145c23b85251dea05a4089452587fe29fa28bc94107d63bd449f451180da0dcc49944df9bea0fac367406d80ea030c03682ab0d9d132632086430723080c0ec86a482e3073c117406d9f0a3924190839100da370c1fb84c907ca2a2415c82610c1205c2264c3f71bea0f945448a730d2e0ae2036c9f700da28521c8c0d9081d00261c8800885570aac0044143828600221ebc3d700111306315800880230044004432b8656002206bc0d700110b2616480088427084c004425b84b6002225fd03100110cce1998008857b0af400444bd8a22002225cd04d001112d64dd800885ef0bdc00444b19fb20022255ccad00110c1e1838008860b0c1400444a3904a002217cc2f90011126e2d4800889233704004415f82be0022055c0ab00110b7616e800888f321bc004436b86d60022223c65f001109fe13f800888533fb400444259fe60022208cdd30011103e7b28008881b356c00441d983b200221f4c56d00110f9e2b58008839f073c00441cb839600220b6c16d0011070e0e180088393072400441cd839a002204cc099001107160e28008837b06f400441c1838200220dfc1bf001106de0db8008812b0254004416782ce00221edc567001107d60fa800883b7076c00441d583aa00221e9c57f00110efe2be8008877b15cc004416f82de00220e8c1d1001106d60da800887671efc00443ad8b0200221b4c34b08c2395c1b4428982b6055406c8289044d0e460b381b503a2367c0888fe2871325040338a40864301d40724239864202da072c38912720024507839104720ae40728e7f14f1039607283dc847308c412f8238872329ec33d827314f619ec36683891272002450788c3040a37040a58e09205a3fbc12e8635174235a407642398472)) (q (ReplayFast.packedGroup 6 0x2442120c241013205a403a824101320c8c4f1424180ea13b44f1824104f6030c47e80e90a09090603a84ed13c6030c47e84fb00ea14044f784ed13c6264412089ea8a033c3403a84ed13c6030c47e84fb818a27b2276c07509da27bc06188fd073a09d44f544ed80ea13b41d880c311fa0e744f58edb0e7a27b2276c075073a27ac208c38f04f501f6312828700f90af604c8e97057a036c20786f6857b026427684e11dc628d202bc4e301320fac27d8ee300ae2464430891080af015c2c98a3680af09c4102867b0a02222c070827b057a015c0fd84108a0338a43d0851508d2109c15a44ff8a2a0ad2259c52f050e059c25944fb81320fac74b84ed81ba26c2271c4e31d7a0a02271c64d050213861ff80988503026477f827b1fc2225c68a8d11146a0a04511409980ea02644f444df80ea052a04cc4e11226026451d84e30dd20b4204cc4e11226137c2768a3d01321dfc4d94099812a02644478645040a09c407c80ed02ea0d8a276c07501fe137c0a580271d7a0c841e581f1180e07341f144eb85062ad2270c3e509c228ec271c073004e287a270c0d917fe0f944478b1f06c702641b144df80ea03fc0a5813684f701d413d84e1145909ee03a89e509be28a4061890f09c628bc0218a2b03e2279c4d7827b07d60814513842108da0ecc28a880289c7137c51484e31e1a28b2271c07509c3137c51480c3121e39fc4f244df89be243c3958deb145a26bc2708a2f00ea05a41ee44e189be243c3958a2d07d6289c71487a10a2a11a42138deb135e09c425a44df9daa0c8c50d44cb807200f40ed42a58c0a17fc11640a981520ada100c201054a36ba1e4c111074d01ee03d8cc50b66332a1c6c0851e510bae7a983b1069e10bc1944201869e389202ec31b08320174280410f97fe0e3203dcbc50996331c6608fff1992174c100839b1d3a0f241ad831d00f631340ed837909bd01ee66082011906132c663810f05d62d4c0e1807a821f132c6638fff198233242e98e9d0402009c08744df904e32f226ac0c30115132e0b384d50996319226acbc5040229b40ed44cb84020784641420184022f1225ec31d18a912ce0fa81ae89630c9c63a44ab863a3a82253c4a719f633e42da8c96894f33fc64c85b30b72326a104c27103f608241144155894a12cc2c1815489370fdc0e0811e892b2f640888c3088f309ec1fc44778732075a0eacb57199e0c9c6694127921626ac6f58a1281a3034421a812682332e645ce85b31735037643184490231034606e80d080ff021403f81d488b70ab410f829a889f132c2668ce4889b1a3c29d415582aa05640a443758ef2118a192c4391bbd076631781d8831f0c941ba818e83ff07fc4fa43f98c8a10e433a43cd816e1be43d28d10875f068427543a181d20eba1c9c78107250e16013838485b303dc16c8fe6873f1c6c2c78ac2871b01ac010415782ae2a421bdc45f00560a7a1b3c1eb03de28221b1c09500410aee15d8136865f182427642d98c920f44218902b0542191c19782d90fd1041e08382b686b303a415b8e1d0ea21d4c22a8d8b1b96275c355424581e2091217dcf1b09bd0b2601382c885c7182c1b1407d8d6a01f2160c2c1074104a628f812884ab11b412a42cd80ea0ab211ec15904790af61ed84bc82b7056c30081d6856b09b425a426181320af2070c59f0799015e2d182cc8087015c0218dfd1f0a0e7423a826101c20d6473f842d14850abe07490010fb9098602184aa848b0914227844d1b89091631f83fb1685015e02b80e1808610e44c882af014e2f3c17d82ac80af010c6fe80e1056a3e141ce805720d2010c7c28dfd073a098412282e1085a24d2130d00d12ba04e2122cce30772029c5e940578d1641a402b819881c31a2c0218dfd1f0a0e7423a807320d209140cc404384c219ec070809f02b21afc021847500e60b8c41480c31e26097449681b50922272c81680f9040a18d428842e381c2098433d81b103d6148a130c0e1013e1afc35c8043073a11d4130887106b201cc074850514d50986070809f073a121c09b81350082412c13040e1855e30a40fa80e10772121c130c0a706f503860fa80e103d6029c5da40e183ea1a1c34484611ede09841d485c70292055407042619ede2714070c2c305ba05bc0a4404381860e7402181990d721afc23a80e1048b09141718abd12a20984477424588ea081412282e39cfe0d62122ca3112a2030412e84b081c30e7402181990d721afc52e805785c62974491877f138210847048d2f04ba1e1c25a40438d7e0e7402b8f6b01c2248c07486b914ba19ec0218e2b148d038602b8f6b0d721afc1ce847501c20d647e98c7e81c3015c0708f6b078210bc1ce8367103e038c29887930272025401080f9102e23ba02bc39d20d1010e04f839d086e37f473d8649073e0d5c02187e9200e091469485d50b8e168c0878149025e055427087f50dde187c0eb40439bfa0e7c22e83110c920e742f385d90b9a043c0a48d290fc22b040aa804300ae0e321cfc31107720e9c1d285d50b8e17340878ac1200d0ad61ce839f1f0a0fe44c884390cf60ad478982fb11d90ad63bf82fb01d226b44d782b507ea1d7a1fcc47514462a6c23783f901c628d43bf8421136e107e1368b2109690e7e35f839f07f31dfc1af89b6873f0e7435f8a2308ea038c06c8a351536) (ReplayFast.packedGroup 6 0x99e03a8266878b01d454142c580ea0b12145c07505150ea603a899e874f01d47d040c580ea03121d2c07515410e6603a8e68872f01d443e439580ea27c21c9c07513f10e3603a89a086cf01d44fa432980ea21d218fc07514050c2e03a89fc85d701d450042d780ea2402168c07513450b2e03a89fe859301d448142c380ea281a15ec07514150ab603a86d0850701d4502428180ea285a13fc075142509ee03a8a1884eb01d44fd426980ea23fa120c075121108ee03a890a845701d4482420f80ea1b220f2c0750d99071e03a86ce835b01d450a417b80ea28420adc075141102fe03a89a6807b37f42ea8d2a807301d401e83b9007217642e282cb055a081405f83a508c2122414f8403040a09b41af891d010502fe1dc80390bb209a201ec3b9007217642e289270596133c244840108763bec05f804f03461b9428d819b007902fe01c85c5077217642448401074a0d5c2308efb059617740508059053608340d6403d845e056c1134039817e11841dc803d1f4e00e414e8597038217cc2d1820d05b900e603a8039017e118415681c702f607140e08e0a838f02fc23083b9007a3e9c24481b105ba07042d1830b0b5d06c603a8c2882f701d414f829d04220ab205fc3b9007a12242008efb074e27141de82c2807b00e41dc85e10b8e00f40b381d1077a02fc063c38d075102fe0ae83b908e211742308357026e04e424281af00ea124406f80d3042e0c644af874d063e3e8201ec0390bc202fc01e401180220c7c20c40bf839e29b40d4403d877200e480385c70bc20eac1d482cf06320c5c2308f1d0826105420081cf077a0f6c35f82dd059204bc1b180c7041e088c0ad80be80730ee401e803902f6171c0d880c300f106c601e817b0b8e2b04694417b807a0ef40bd403d87720e741de803d1e2a258c0b381b103ea05742f985a305ba04e401d8489203a100c111839883630ee421d8488807b0ef41dc839d0bc2171c0ae81b1007a030c03c8d2912c6400c027835701aa04e203cc0791e6a0c641d541b18bc207442e381b1007604e20d8c8ab077234a41d58319018601e20bdc39d038e0f6c0e680c3077217cc2d180391e2a0e744b18079002a075c10681e682d701d455541338686015a070c4610d4501de03b805680c7038422a8062820b39d402b406381c204fc03184510e2e0fd41c940fb891a300a076c34f016b256402b409b82ce06ba04cc4db0b05015e07680b51afe04dc7a3809b1222015c04c84e11bde119433f8917078a23b202bc057011603b434280b508ea35dc54d822b0821026e0768133016a04d40608f47026e090416880fb146628fc6bb83c50132026c15c40fb80ea090407680b5020a04cc09b81f101f6301c61a81cd07c61b3a082c0ed026602d41b581050796288423a8d7700e628fa099c5a509c5041605a836b0b620f2c07dc24103e203b405a8d77175e279c07d84a3136d03b6076816b0482079408280c3016a04dc0d8843906d6243440d808d008204cc47640418c8a0814138826b008103b60d8823b0c8a079421c820504e209ac05a813702f6010609a80d300820514076417b80ae05ac13a889281db09c4102864506c60a54076817b03cd08ee11d8057016a04dc04684eb057108ee03a805702d602d47a38135018219ec1208ddd0c32201c1b38dcb084236aa0d8c0b503ca08ec0d880c3048223ac48b423b80ea02d40f280570d923d2c09a80c102d628fc5188a3283cb015c0b5809909c2079451f82bd122e0b5c71441e5816a3d1c15e809902d608ec3cf8d8b03ca37740b580571a760ae20f2c16b01320af405a8f4704761e8428a879f1b16015c234867b040a09c435581e507e20ecc519423b9a2a38a448841e59a7605aa02bc057048105ae120816b00af010c2708057050105ae05a8137011a13ac52040ad815a2df205ac0b503d60902081c23b1b0902d60818241016a05ac08282bd00ae022a0b5c0b5020616640b580c3071e0a0c13d87cd07d63c3448c8ecd121a12441d8834f004e0ca20b5c0b5057a02642cc810307d61b1448840b5820609041f580b50132010c786816b036306c413a83ed137106c6102871f0e2e1c6c398880d03ca36640d88679053d05ae5198a4108421dfc236841f057102d608183eb048211d42138057016a2bec15c8a3308ca052e68a84ff0f41041602184d48207090408180c3020a010c51f8e7f0115041603a81030922030c23a85b1020a2a6c1c7802704f60bac28b86c8820b09040f88eef0b32225c4ee8f17071e279c12e863504f626dc07c820506be24741b1800901bd040e03a82bd029503ee276824103e22ebc1c7827b0c121a1427d80fb1db6288c7858d2f137e09740828787020622247098a3481f709040f884ed071e09ec23880ff080e3eb41cb8395088a0fdc240848300ea0fdc0a3868508e2140409c845b04fe106407d816b0e1a126c0e0824d0ad1140603a8c7c890304dc0e68c0e888b09041c7827b08e23eb41ca814703e22ebc4f386b50902121c4db81370022106431a8f16880f01d43428407090e04dc55c81bf1851101e1fb8af90382073422285688793101c22e8ac516160f2457b44fb876216b4115840716162bdc0888d4489db13b404c80c3071e09ec28b8625153513b603a860908ea13b43d780c11e9a11d415e44ed88ea138415e89170c46)))) (q (q (q (ReplayFast.packedGroup 6 0x31e2188056815b0c5402b409f8626015a045c43d00ad01b680982da8013031c08980c301160024210806d015a11b43bf82b9013e34940c1820e813f044c04f80c3080502b603681130186022c04f80c7015a083c53f8d2507120aba056c06d0226030c0568061071214cc80380d6815b01b405680d780c629a2056c0c7022601b40618009013e022c21080ad077603a46968d590622163c09e87050212030456d86d2815b018c53480c3076206ec02b808b01d21c7c1d087150e2e03046e586f91bb226d40f482b1004e02b2063c0c702ee035a063c1130186022c0bb82b901d611d4063806700ae01840368a5b00e629fc29990070a0a29a20bbc0f90226030c04580c700ce015c21b806100120f64036826d02ce0d7c2518181134a029c35481770b9e0d8c06f902f036a01220bbc20504da1914299826b04da1e0c0b38491035605dc08540c7813e044c061808b035a097c15c800900da03a412c8a5b08d6031a12cc09f001211b408980c3011603a40d6825f0572031e1af80c7094506b604f81eb013e044c0618359011505a6138816907f1060e2e586091a5e1e1c0138d2682d313a4192415b9baa380c22987711d3e04e204fc06d050219ec139811300da0a04004846d0186022c210841e801300240ad811308ea01b41f5818307b90026089806d02d229d4061808b0cf622e40f58619175e0ae453980f9040a1914136891d00c6297c248809f06c600240104169822601b40b4818387d6038c699820f0c2d05a603681130186022c1f58fbd1f9e34cc834820f05be1824046892718fe299c52c8a7f0efa0d3423790248227060c0d68321022603fc0b48ef5003a29ca0c1c1ad0642044c2138e950f421454234857b056a0ae2089c08b0306044c1904183835a05a4190841b07b23bd4717857b0c6a0ae407b82e701b209bc1028ed50c1208cc12c8a590fea061442e81831c1a015a0d6c16900da1494190416986420fac0d6816906c906b6190846508361a3413883211a2a1e8428a841b08ca12d2036c06d0d0a06b20eec027075a0774692840f18aa1a9a0d6c26301160bec3cf82ed08ea0f2c0d6863707ba145c1c582ea87971ad472342fb8e82022a176cd0b0641098e036808b05da0bec19086b50796098c70443cb89221a147d3820501f206c417c826d060f18bc1028f59060d0bee036808b08ea05a46f581c707960ae2176cdc300da0bec23a84df026a101c17d847500da137c1fa808b01d2182406081810f5e30ac1fb81cf039a2fe445a884705d9101e17d847500da100626f813687eb137c1b542fb80da022c190840101d20bec31283f514b2100c493850514cd100e045842d00ad0fd60138d25075a0fd40ee44018c1231fa1fac4911289045608a813887e3318462f844d18b90e7e1cf8b6481a303446cd43c18fb217021dcc53300ad0ed61e0805680e307d40b38071036a0742031c59f00c50eae1dd80568687105c20286730d3a19d2180c03f06860c04776868509810d0e1a1803f1e0a17e43168d2286870b1c7828d5e84c70ae4045825f04c606b2167c34300ae0b3c5a543a786ee343a1cfccef064e338a1bcc3790bf1079e1a181e686af0ed402b40fb81f632221aac42b0ec20f7a1a2cb2f090e2cb2197c43f00ad07ee0fd82e508ed077e6038c3103be2ff2113cc2f186216d4603420b8416089a0eac1d50265043e4cd805680e301c408742f5965e2f4c1938be0859f322c1938c8e84cf0fac1564253868a015a123c92700ad02b65a880ad1901090e00f8cde848309a42ac823a84271f6c0a641e7864e015a0c6cdc30972071a0b6cf0500ad049e803805680df01bc02b410b81f2081414a81e6818f0304197409f8872010409b407f8622015a03ccfdf00ad00f621b8056807337cc02b402b8bea029a008c017075a083a000c00102ce00e40158057002205240248ac10079004601580571bfa39ec21b83110002059c01c83b908e205644558f07007a34ac3d6845d03b6132c2d185cd025e0cfc3c9836300f2137400882cd042501e6105822c80570c74093809f0056000401c83b90186264412085a501d207d40b6827b028201e433d839e805700ac1ce84750b4a01cc7748274805719341ce847501860f12000c3b9073a11c423a8127013e00ac06380c3132201fc08583c500ae142403380010e662d42085c0570482019c5428b2d16ae151c54b407f80fe264406180c7024e027c1dc839d08ea015c50683c480ff264406180c700ae00ac2d1807f024e027c0ac816700720ee41ce84750b9a17443fd848f03b604bc2d2818d078a019c08584d11aae1d1413681ed074d063602b82750476099c12940c7805601fc0b3803907720e741888437134a3f74123804503b500ae01c83b9005607d42f8402b8772049c063846106aa059c0c68137026a0b3c01589d5034a085c21483a6831b00e41dc8127018e0d541ab845d132205640b38471090a07d40ed85ef025e063420a8319045f0d8c1058260831b0eac3a684f3031a1284268864b045a090c117418d9c46075a03fc12702b2059c01c83b9073a11c41e8858d085e3c5476e818d062226946ba82f50b9a179c28c8d2903b601fc097874d0022181c377418d9a660ee42c6839d0319049e0b3803903ea052203ac075024d07fe03a81fe87bb01d47d842fb80ea0bea1e5c07507b9) (ReplayFast.packedGroup 6 0x962117c12f082e0fac11784ad163236cc1248606814b002c0068045014a1c3212cc0f309bd08c666c8cdd0b66336a113c659027101ee03d823104b209e411382ad036e13746ff801c8583085416642ad82ce076c09c84d90955089e0b3822705de0ef40ed42a384de100213cc1f504610966118816703ea096a118c07b043a088601381bb83760daa03dc07b09b20ddc0db805f0413011c09c407b80f6137425e8139036f0114104407b9f9e089c09b84870d4e059c7e78227009206d40db849105da0bac24e84d3073a0ec4295800900f6340c22582cd07e21d1c39086e704420a9a113c045004e0baa110c68f19b5079e314831c806706b401941e1861a00220efcb99173a1e6c5cd41cd8d1e2e6a0e4c2b9001106f6172820e83770f9426f41a98bd600220cdc0e308ad06461da800882ff038c17641498cd219ac167821d04a503960dd82b9060503461cf8132819b130c01840cb840e06b417884f4817300f421782ec813f2f645ea85b317ad026e14280770135020e0df81c90659020601e807f05b500060008008806f1224263803c8027004c3414033813e015a00bc167002d00b625385ed0011005e59481d1010a35a400181a9002e2fcc60081db0bb600240d2825d0a06154c01685c30fb21d5c56487210dce3684151402d82ce00b4594816713aa0742016cb33002f000c0ed81a90bb607bc0044003986a00dc60380330006059c5628ac7184a005c618802d065a2e5c2a38fac805b0b0476181e4802f00b40018bfd03c62fec0c58189002d00de019808101063b0c01b81e481070204019820f006f059c5fa802d184e133401b8c1f0d160882040c03303e20022019c167000607d40a48c350b8e077a016c1670006020404180b9006600b205cc14906fa0742016c0090006059c041835b0102140c5fa8bfd03d206840c58b3917f600a42a4872303c61bcc01680b30df60f02041c1670006020c0a4808109a6012402285f90b1a30d42f38e73038d020e04084d302ce000c04185dd03a2011402f825881070204001816717fa020c0e6818b17f6078c61884f102bd020e0408f631672000c0b38bf5183e074456480450dc61c84739858d0dce30d4156868b054d0206001816717ea30b42618081180e05240e886e309b20df4022805f1d7e058461a8c310e42171c7b9856106023c7405c408182ce000c041804909b2020460c8e5b026102e661a80c707b2059c5fa8c2d09861a2c1f3869d05ce30cc04f86150bee075a040c167000630b40fa800901020cb408281e51869020e61681f5001202040018167186a020c196810503c9020e0fa81cd185e002461685b3186230d42d38045010217e42c680c71562079403f82e68103059c5fa84c3183e142c0408045039a30bc013805f05d613741ec8c330d1e124c3a340818006059c5fa8bfd00922dd426c8f790e421c0c040835b006102060b38bf5005e017c1778047007e0f645f68b3900ce032a019c5e71869005e6168b3903ce309a001c08116ea005c0198bf50dc21c8437380030b62307c153868b186a0a1c10740038102005c01980030382301c5fa8b750dc21c843738c1f0a823052001c01700662fd40408b75185e3bac39086e7002e30bc60f80030ab20a9a001c0810e461bcc38e86d90932005c0198bf503b62dd4017809301062fec0018c2d033e30540038c1105223092001c72301062fec3798081002e00cc5ba8bf5005e024c001871d0932387c11882cd1849020e0408131172e01640414033810206f40e28c0704f230bc0cd86d6802f2e5c004808116ea307c00b8c071efe30bc0de8bf5006630c429c8c350bce30b47758f7d02621c941ad817f098a060439a868f186500ce2ea8c34802f005c040816703d200240ed85c71869005e00481e9010209e40198085019a30c40278016806707140cd80e4802f02040f4827902b2076c05c8017006503360f48279007604c2040cb97158202045cb81bf038603340048c07014e028418c80591df62fec0d48c3503c21c9c61840cd837e301c6578c2f0b62089c0c886d681731a0c0da80ff17ea2dd40ac8021017203440668bec81a300bc36e4017972e09e40278bf516ea136401f80d10012005c7b1805f1ef630b2068c03f004216c42db8c2d186a068c7b68f63022616341d6868301a20ab219bc259001100ce5fa8c35184e17642e3814d099a30b40198c30866b00f424540e581ca17bc004431382ee0c4a173c2e70602015a021c043001100e61d580388577019c1ab4115873a0022035c06b022a0aea137c0db027103d6137901281e703cc07a836282eb00240dd81748663137c09a432589660022190c44107850c7626e82ec8413009c02f4175857201fc173412982ce04a407c82870a5e069c0ba836303a2076c2a2820905b90c560fa80088627027c173431187720c0e04582ff80fe015a16dc0571fb60b6a17ecbd10265040e58c8102841312dc104424f828a093a17dc04506f1025e04b8de485e7130c22742f1863a110a177c31d05f90bb618e830285d70c7417f4057868e015a173c33f00ad0b6e1a0805685730edc02b42b1866e015a157c33900ad0a06177805684e70bcc02b42638662015a12cc53100ad06ee2968056835b148402b418385e2015a0bbc51d00ad04f6294805682270cec02b4109867a015a06bc33500ad)) (q (ReplayFast.packedGroup 6 0x872004c129001105262d8814881cb039400441c78b620f1a038c071001106ee2d88f5c813316c404c41b98b6208020aac5b102a902762d8809c836f0b6400441ab860a00220cdc1b90011063e2238008830716c441e417f8b620a2a0afc5b102bd05be2d8834882d70b7400441639d7a0022091c5b1024505862d8854282b33b74004412187b6002208cc6bf001104162f2800881db177c00440d78a5e0022058c51b001101461de8008802b16c4107400f8b62071a002c02504420eac06180b1001e005400283e906a20e1200ac22107560ec406180b1020a0e7400483d302de027409b81db090e06845f28be10b662fa2007c015001e1a0a002c22102b202c408c82210756030c05881210342064c07680d708e200941ad868302c207040b183af010a01441ea80050c662b4c54982f30061058e110839d076216ac06b82e5081204840b081c10aa602c41d580c3032603b40828471004a0d6c20780c10432353c6db867917d214ec33b841d0f1e18445b98ba500622eb20b0c0b104420eac0618121033a06840c980ed01ae0e7400483b108e2009420783850092117404282e5043216ac1148291046105662418136824302c411083b1073a00241d580c3020a03b40f78bb8823300ec2074105809e3a6c34140b18162035e11081dd0197121c09b40b1804a02c420782210762059c07680a71792076c5d28be519761c8437382a70846087c11183ab16e60bd4017818b01ad02c60768221073a0ec40b380a7174a1c340e080250756002406580b117d21bfc2a985030b861f3c28a819f155e3ef42388d4f0cee14ec236841d07660a4c5e740ed8442121c1b540d784420ec4053816706b62e945f2881d0e3a1c8c24c86d90de62f045b98ba9177a001c04940cb86b62f84065850700622e1c1938b26819731c42588b48816313c43ce40a5813a12bc278823d0f3a0292056c45d070100463348010814b059c024409f8196075a04bc08b062500ce023817e80570024013802500661364269802b013d016e6d78ec500b60c5c0e980a08113009c1f481f68067009c01982091a660bb2042c1f90d0500ce0138009004a041407680a700662dc45da8bd9068a16dc0898bd48067009c0048167006601242a983e08067009c012815903820e0c1a9803300de0a5a019c027004a03b4053803303820e0c148835302b200f414b8025014e02b402b818b033e2cb4053802502ce2f645d384ef174602c45278bd68067060c01e8273004e0094042815903820e0c309835102720a6c05e833300de083401981d6810b060c01e8027004a025c042806f02722c6406f408580662c640f6829c80f706dc151406d89be000a02ecbd91756078c5d340598be60782012c07b004a0d5c02c8487014e2abc036805d004a016403d8357075611c41588263055e035c0b380a7059a0854126808903561e0c024855f04a20982036c07b004a0d5c02c80a7090e0ed41d5847101ae2abc036822720c5017603d802506ae01640538487076a0eac23882b1055e035c02e8aaf00da1c3424d906280db1b8c097818f1b7a1a6c41e405d814e00242d58729014e2fa202cc07b01ae00940a28357076a0eac23880591dfa04dc37183d11f5a20f202cc07b004a0ed41ab82b1014e00242d58118804b01ec01282af003a09bc142901301e626a2012c07b0562016401281f501350166042805d1a46137c036805905f6021402e807b05620abc0b380a50d76048461c8c3f17ee08dc392874f02c6310c2e985a6824301ec158805d09be01b4052812100120ae405381cd1725048626f806d022f16c40f240a589be079415c85d3014e077a036c05905f612ec042805d02ce31045fc8c471846058434787da804b029402c82fb094a0254022808500f60ac415780d704ee0484036828f042e071c0128c3a814b016404284df025e0bda02cc0590271021626e82fb0376060409c405982d604da012c025014a002402e816700b2079462e85b318be125c5d2405980ba348a012c05d0986348c0cd807b0562098c15780d702ce00940538473010a0bec04a81bf093e028402c81ab05320dec160408580f6017415882af02ce012404280a100b206ac09c8137022e137a012c0a500ba079401284230fb605820cdc0a500ba01ec158816704b6076c1e3822d1a460024097819b07360794253419b9a4607945d040a580ba01ec15882af02ce0ae405280a709761374116819b045e09242f58ba48493076c0978b8c845f08b4124822f045a175c2f5816101b21c9426f874f02c63112124c22f0bd62f92117c5b103b604bc5d08b9f0ba61d1c392874f0a1e13945ce419b8336076c0978b93173e2e343a387210dce0a9c3478c36833716c42eb85eb18b633147b38cf916ce20dc67d40a580ba059c17d81f503b5017626c819b05f6038c02e80a509b20bec03d82b906ee1bbc34e82668337066c26f83770272036e06d845683370ddc0cd8130814b01ec02e82b906ee136413180a50dc60e9c005800d014208bc1138582845f14fc6a640a580f6017415c837709b2035c1e884731c420d2202ec37700f60abc1e385e30bbe02941d383d100f60abc1bb83c70bc6177c05283a70b920ac413180d702ce029c3868ba1045e0e940978015031e0a9416e805d09fa0a32117c70d174204bc27c83a517421c3411784191e3a) (ReplayFast.packedGroup 6 0x66010800100360e5c00b80ff02ce0c54016817b050e035c192840d005e01bc00c402d8002006c18a8043002e03fc326801f005a128c162402d800a18dc01080010036013c1618367008609fc12a872d0e32154c2c783370059013e07180210002006c21980068037005c21380210086006c2c34045842e0cc2021c19b1a45008600b80ff0002137c000802102c604d40c68147026e093c316861d043e1f2c1128569037e0cac0bc80b1034d008601080399e8e000400b80ff09bd00ce01980168043001400b80210067109c3ae874308f500860108033000229f401c800913b500e601080170002010c0228a71084200140008a57002e03ac12f811d03d629941ae80390ef501160028043002e03ac12f84270eba11ec3d18dcb008a0432021c005002e008401980ff000229f40b9875d00c900860218020808b01841924043802e07ac08d402180860a1c0b3802101a6082a010c00501ae0a1c18a8167064a405c0d38053002e03fc000836303b60b1c010802f09be1092010c0d7050e0c5480b8167064a069c02980190c36076c0b581ab0116008404b4019802e03fc20687630d060d8c045801903b604841714043808600cc00b800113b2274c71487a10f5614543ab8167062a000400f8005000227644e0801703d634d46fd8c951396097411f81c88087005c07f800104da002418a84df0485002606b8271062a405c0044033802e03fc00084df11d5008618a80d7050e059c33a80ed03b5005e00b802100662ffc14480d9008900ce02180010d1600cc0278f5f086a3e6c03d404f81b20a140558167062a0bdc0d381af07de0d7c0be404381b2010c5ff8051028e04e4342803f06c606c416681bf038607ac4148bb304ba013c11a4051800a2ffc06c800111961c3c022cb1f064a0d8c0384021802e19f4010403f81b204e43428233040a070c14f4021864600fc1f58e530041010e0008043000e011402880be80ab036471680f30261014600081630efe09fa022c00100863b8c003404387fe010c191800507260e340b1877f04e9010e00283ff01ea03dc0218323072609f40f98063036e0e52021c323007f001474b819880370014234846704e9005e0028001002e08ac1918268802f000426f801700060094000801b039207ac36d8315181e018408282e8802f000426f831503d6005c607403b800a0ffc491401780060fcc0d486570f52018404680168003018c01d8159000200fc021831e807f001401f800108ea01cc73f8394807f001401d81590186000423a850d123500ee02180050322030c000803b072a09a4184842b1e8604ec400825d0726140c08c83f9048a0e3201dc1910186000423a803b05ae01cc03380e9063e046401f830b08d60b841aa80c102c605a4141815b05a100fe000803b08ea01cc1f5831e8077064456c87850e3600ec3c088091ee900ee06184550cf219ec0c78e67047500e603080e480670c5419b809a8063001402282eb00be1374568402f835e069c029868280570014328402780c624ba010c00507fe297200dc063125100660288264800f001400383668023022c0ba400780e605ea002c115000e009c00880050032029c017802b070e006c0e08bd9176a16dc5ea401b804e0014003802f005604e400c80a7003600ec1c383d30ffa196c0448011053e0a747d380bd0042015416682111e7a075a017c0070106045c0138011000a0d6c02c80a3171233bc0b381c118b203346394019800a0224003802708e63a1c1e9805a800f020c00c811700660064013800702ba01ac1fa4007800a00446778027171200cc1ad81670312067462c8c6b196200bc261824b00621c743918c7309321b643798093000e32841488cd68067103c01980191f160014008807f00ae0cbc03640338032009c0088083000a038c019906100720342019c033002200fc143866e807f006402e4039808e0bb426c8e87013900ce00c80110106001425e8117073d006e008800505f900667c58005004e0d3c1c085f507a600cc01f80b9091612240c3816707d2020c01c83a30186028400c801b036a06f40e881b1002a044441d810301f900e600281b8806700e40028027069e0e042fa83d3006500e60088005007a0bfa008c0110072009c0cf836c802300e4008819f004e00e40d18005081500ce019840e80bb020c08b4039822a009c070809f0382059c042836b000a00e47d3829d0222062c0528381069e0172052c4cf07d20b940e0829f01060dc415f80a50952180416983990ce102961f4820680730dac09c83e9000a196c3438047040e0a2430584df0cca079c01c409f81c2059c042815d07d2133c28f81fa810b0dac0708005032e0e0432d834f010a07040c5829d0222017600280a500b9021600281970cb63e9c1c08459015a04e41b580e107d2133c0d681bb095213cc27b81a500d600ec04284051a66027c24281ef192906b60f7800506b631244138c8a832f04e407083e9099e020c1b880330502173c00281ad15520b4a070c083000a0e1c1b68167009204e47438197014e00ac07083a917b9038602384d307720a8c1764083822a00140e68083075a3a1c12b80e11f1600aa070c005075a073404183831d5a189400780e0839b0eb4013836c800b009c00241978b62065a052c5b1014900ae2d8802a837b16c40de41298b62))) (q (q (ReplayFast.packedGroup 6 0x1f3400b83f6803b0024018801d017200cc1ff827e806300740188ee3006e014413f403786460022018c009002208ec05a822a803b00440618159020900660ad80ad1925005602b802504a5004600a80ff09be004200ac019013e03a40aa8009002a0d5c074801d0a0a0a0a00ac01d006e005405483b9024d00760048f0d06e6027c3d3804100321244040401980c2014a008c0110c9a00640a980068033031400440118012006400880970209004600880630505006600880e9003200740018033011600c40308109007219ec0278287004219d432280518efe02fa027c00908de025c2138f2d1d121e8412e8d6f0faa02ea01cc009004203fc13f807508ce3a243228da48067002405c827a8063000c1dc803a803300640948002803303a4239801101fe040c0338019006203046eb870b0df204dc0468ffb03d204ec0a2802501460f442178f4b010a035408680150cc619940fc8b3b01362cf2018c0ff026200c47e380a2803300e40044011801200640088033003a0314020c063063d00ce004837300220064019803988d60b840748d8306a900ce00480c5057900761ab833480330044003800901fe00441b98173001e119c79687a10ee604dc0468369159a2b2c7d640118d0a04dc28083e28013007403d8019002200240208033009e0192008c011001200e4028807c80a700b4064404f8c6e046200ec009002200e478d801d0083004400480390186010403d87df02450106061801980123a5c02c400980120046008868b003200841bf82cd19ae0094094816719a2209c62940198082137c008c0c7002200641388439040a191413580f90922030c037810b052a018c0aa81b1009e039c22f82a08033030c063812100d90046063805d0156030c23a807100223b4400c880506be145406080e30e0201ea020c0c700aa04d402083eb00f50106060805300ba19f4049805508da0f3c761843900de02ac03181370082013c046806d06ae03c45a1863f1c0610741fd878b0dea08e41ef40898a0602f202ac0cf00a719f402e80c300a623ac04440538186014c02a40cf80ba23ac038405d80ba030c01980c781d2055202ec05908d2048c1f5807b1a2a106c3d08515018e0ad402e40c78f32016205dc0210cdd02e60358323000d02d668887a50cda033a054c0a7014a02b45ec40a38592027e03380ec810b36dc7dc8129018d00ee094803a810704dc24383f680d702ac052806a81030d5c040406b81a2390405c405b89b2034c06680b4807f325462c8b6503162c8c635403b82b6009403f810e805f01fc0ad40178aa600f2004c01701ba002200bc0170012020c40b80890156279c1558092802f030c00480ab002e1f0c004401780223c3401740118fae279c03840098012004400b8019007e024c0558685014a34bc36d86f50f9a018407080bd007a02342818553026e04e41fb86a51b62121c057807101e604ca00cc05b018601b200bc0110012005c03680ab0152097400c83ff00d5006606c83e50c4a05c41f140178022002401f8475014a137c01d80030d8a00947b8807a8023002404f802f0186004404283ff01050046061808301ee0fac06c80bb0ed21eac03086fb01d5002600480170032004404f808307d6045c03d8427029500460948011011609c4312860b0fd605dc09e820303b21a9200cc01700120064786809e8003028c0004005800a036a02fc00500bd04a600281290001052600281490001056e0008005038d0206002808082b30014120800082ab255400040998002001404c413b800200140aa4125800a0dd2091c00503fd04861f68000823b001477e40bb800a02ea08dc0050e1d046678b8000822f00143ae40cf819e000208ac005078904360008005030504161f08000820705fc00040fd82be000207ac001000a05ba079ce6b000103b64df800081d70c3c00040e5800a343a070cd790001035e00080050245034e0b0800081a33b3400040cd800200147cc40bd8fe6000205ccd3b000102c60028546815f00140c040ad9f160002055c1f1000102962cc8000813f00144e1409d8aae000204dc5b90001025e2ac80008127001448f4089800a2952042c00514b9020e0028a5680f700140cc4071800a248a037c005103d01b600288ee80d700144e04065800a0e4a02ec0050719016e00289bc80b300141b34053800a2282028c0050651013e002891a808716f4000403d8b7e000201cc00504e900ce0028268805f0014492402d83de000200ac0150001008608b8000801f003c000401b8b86000200cc00103e21c7c38b80c90df2019c6bc808d01960ee423c40178002001400480171cfe0e3c4df82bb148d005e73f800502a62952004c001000a002400b8e7f14ba0e3c52389bf1a5e019c3e6803d00fe1fcc28182e6802f03fc0364011800a00042cc81f1137a109c23f87a50cda16fc2a983e280130014000800301fe137c76d838f14921b6c03080670621000601c8005006600040108007000a005c00d8019005a189c0048591002100260028021000200b4161816304fe0d9c00c8609024a00243c38997017d00b63148018802f0084000801701fe00bc26f802d18320b0a017c08d00420004165801b00c202bc71a86f4805b0014010800106ce11ac00d80610032182400b80ff09be04c4074901080370c940108001000d) (ReplayFast.packedGroup 5 0x2b4053876e8003008401a80250066002c0ad8167006e31ac679801f18b207a465d87230dda02b467a80010226067c01f8b65196200ac014804d00d100de01a80330016056c0b3803700922a345ee403782b63e3c0c58000806b0094005815b09b203340528cf4804b002c0ad816718b2338c661814d0e421b9c0124033801600b40ad8032804f00e4013400982ae0022003c107000d00c603980088057097c003402580720a9a00fc09d0011006e01c8942802b00e447d400d856e001a005c00d0016000c1ab807f0042006c06b801f039603f400a84df014a311200dc00306ae0034010800b004a006c6204025801200ac0128361003630aa015c01b16ed007e00380ab181e006e01b84de801b000c046800b06ae01fc0038039001202ac00a800d00c200ec015400d801200e400380ab079a02dc49e87410de9002e001835702120ac4006800b0072001c004850301560ee400f811b08ce11f43d2866d0036154c1b084d709ce30ac0c5819509be31a462b80ff1311002e0018357000e00e400480ab001500ae673811a801b001c0048039011a000c05583570017339c1dc811a800b03e434282050362124417c83068007001c01c8003015611cc1e4800500160034015811118a2333c1098cb48057001c01c80ab1902322c1098c48801b000c0068111032a064c0ea400d800e000c0558c8b05aa00345bc836f012a04bc0e78a6d038604b409580a117de32446318c6d009600d40a782b2801b002400380ab19160b540478091006207146368151001a1c5c09f8141025603bc36f872f036614dc29e8099192602c47d6400d8012001c0558031038a31b464583610df219b432b8061059e140c0c2804303c6318a005c0050082001c0558bb5032a064c17e400582ce010400382df001a023405583c9000611cc005804f0272136407a8047000a017c34c824709bd0036003800906de1ea422484530fa1002e003800905be02ac1e4800308e6002c027808d08c60dbc3d4834b0fd9002e239800d00160282006c00d010e0aa4072400b80160394015816d00b5013e004803902ce076c0888c51196a2e0c66a80910fb62072020c007007202ac5da8ba31786010415381a10e9627245ea404180722f0c5d18b2d054e00a475a4039800e01ac0044037805e04a400a403380423252018c0091fee3242017c129005d00561978077002900761df86210d49005e094807902b500460448014800f00240088017003a00dc00387df01da048469780630586018405f87870f9a0b2c19080bd0182140c3ff803b06050046004801700220c8c1154017803a00b405280c308ea004408a8d2f0d6a)) (q (ReplayFast.packedGroup 3 0x540fe804500250056103800e802700040058011001e0f8c1f381470d0a007431284c909220d0c17183fd01160afc00b80670006008c009811c801f0044016800f09be000424083f6802303fc005c00b002a004405680a5005a056c00c80a7092a2f2a008c003005e04a469780ed065e1f340308010802b002c26f8137011a0594070400b80163c34000400b800211d406180a5005a002c69780030dea1f34070803d011a154c041400b8062018c49640018002002c0948003014e00845ee400b8002027c0618475005a00c400d8439004e34bc09080030dea1f3400a80b3017a023428180cb02010006000800b014a) (q (ReplayFast.packedGroup 2 0x3c1eb849b038206fc2438d23000602bc004812480230004003802d023e04e409a8caf037e12341fb400f800e00b407d40078002002c0078685003a051c016862506e60f8c724821b09220e440728011053e050c7a481c1038a030406f8229063609740a48061000d00460008011028e003c10d83e307ce) (ReplayFast.packedGroup 1 0x16000c0168001001a1d043a8400184ba0b3400081470009000e0038001074a004434284bf023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29866 : (runProg 6 (evenMask 217) (s29866,get4 s29866 0) p29866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h8 h15 h16 h22 h23 h40 h63 h64 h78 h79 h84 h87 h90 h93 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u31 := (R u63 (R u23 (R u15 Z1592 15) 23) 63)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1276 u26 26) u29 29),Z5770,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u107 Z2228 107),(R (R Z7334 u16 16) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z226 65),Z4574,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1451 90),Z5978,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2478,(R (R Z7654 u40 40) u94 94),Z2478,Z2478⟩,(R u109 Z3137 109)⟩,⟨⟨Z568,Z5014,Z568,Z568⟩,⟨Z1780,(R Z6568 u64 64),Z1780,Z1780⟩,⟨Z2626,(R Z7851 u64 64),Z2626,Z2626⟩,Z3415⟩,⟨⟨(R u84 Z1017 84),(R Z5488 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1991 u110 110),(R (R Z7008 u64 64) u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2780,Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1347 90),Z5792,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2246 43),(R (R Z7366 u16 16) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2983⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4630,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z6132 u7 7),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u113 Z2508 113),(R (R Z7722 u40 40) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨Z613,Z5032,Z613,Z613⟩,⟨Z1841,(R Z6706 u64 64),Z1841,Z1841⟩,(R u84 Z2664 84),Z3493⟩,⟨⟨(R u84 Z1034 84),Z5664,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2038,(R (R (R Z7067 u7 7) u16 16) u64 64),Z2038,Z2038⟩,Z2816,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4331 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1388,Z5812,Z1388,Z1388⟩,⟨(R u107 Z2278 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z459,Z4688,Z459,Z459⟩,⟨Z1660,(R (R Z6262 u16 16) u31 31),Z1660,Z1660⟩,⟨(R u49 Z2525 49),(R (R Z7783 u40 40) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3308⟩,⟨⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),Z5052,(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨Z1885,(R (R Z6778 u16 16) u64 64),Z1885,Z1885⟩,(R u113 Z2712 113),Z3583⟩,⟨⟨Z1125,Z5684,Z1125,Z1125⟩,⟨Z2092,(R (R Z7136 u7 7) u64 64),Z2092,Z2092⟩,(R (R Z2865 u40 40) u64 64),Z3800⟩⟩,⟨⟨⟨Z141,Z4490,Z141,Z141⟩,⟨Z1420,Z5840,Z1420,Z1420⟩,⟨(R u109 Z2325 109),(R Z7488 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z503 78),(R Z4960 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1742,Z6410,Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R Z7819 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3328⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5469 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1962,(R Z6871 u40 40),Z1962,Z1962⟩,(R Z2759 u22 22),Z3639⟩,⟨⟨(R u23 Z1155 23),Z5705,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2178,(R (R Z7166 u7 7) u64 64),Z2178,Z2178⟩,Z2881,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1284 90),Z5775,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2233 107),(R Z7338 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2946⟩,⟨⟨(R u65 Z239 65),Z4592,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1455 90),(R Z6026 u64 64),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R Z2482 u110 110),(R (R Z7666 u31 31) u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z587 u16 16),Z5018,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z6600 u64 64) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2642,Z3434⟩,⟨⟨(R u84 Z1021 84),(R Z5492 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1996,(R (R Z7026 u40 40) u64 64),Z1996,Z1996⟩,Z2784,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5797,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2250 43),(R Z7378 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4644,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z6148 u7 7) u40 40),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2512 113),(R (R Z7740 u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨Z617,Z5037,Z617,Z617⟩,⟨(R Z1858 u40 40),(R (R Z6732 u7 7) u16 16),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2668,Z3500⟩,⟨⟨(R u84 Z1038 84),Z5668,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2046,(R (R Z7094 u7 7) u64 64),Z2046,Z2046⟩,(R Z2836 u87 87),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4348 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,Z5821,Z1393,Z1393⟩,⟨(R u45 Z2301 45),(R Z7428 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4700,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1670,(R Z6284 u16 16),Z1670,Z1670⟩,⟨(R u49 Z2529 49),(R (R Z7793 u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3312 u127 127)⟩,⟨⟨Z822,(R Z5446 u22 22),Z822,Z822⟩,⟨Z1889,(R Z6817 u64 64),Z1889,Z1889⟩,(R u113 Z2719 113),Z3599⟩,⟨⟨Z1133,Z5689,Z1133,Z1133⟩,⟨(R Z2100 u72 72),(R (R (R Z7144 u7 7) u64 64) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2869,Z3817⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4495,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5848,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2332 45),(R Z7551 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3096⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R Z4964 u22 22),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1754,(R Z6426 u40 40),Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R Z7832 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3341⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z5474 u22 22),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R Z1967 u40 40),(R Z6880 u64 64),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2768,Z3653⟩,⟨⟨Z1201,Z5756,Z1201,Z1201⟩,⟨(R Z2203 u110 110),(R (R Z7171 u7 7) u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z2885,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4064 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1293 93),Z5780,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2237 107),(R (R Z7347 u16 16) u40 40),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2963⟩,⟨⟨(R u8 Z260 8),Z4604,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1503 93),(R Z6078 u40 40),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2486,(R Z7674 u40 40),Z2486,Z2486⟩,(R Z3179 u64 64)⟩,⟨⟨Z592,Z5023,Z592,Z592⟩,⟨(R u107 Z1815 107),(R Z6630 u40 40),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2652 u20 20),Z3460⟩,⟨⟨(R u84 Z1026 84),(R Z5497 u22 22),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R (R Z2021 u7 7) u40 40) u47 47),(R (R Z7058 u7 7) u16 16),(R (R (R Z2021 u7 7) u40 40) u47 47),(R (R (R Z2021 u7 7) u40 40) u47 47)⟩,(R u63 Z2789 63),Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4112,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,Z5802,Z1360,Z1360⟩,⟨(R u107 Z2270 107),(R (R Z7385 u16 16) u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R (R u8 (R Z376 u7 7) 8) u40 40),Z4664,(R (R u8 (R Z376 u7 7) 8) u40 40),(R (R u8 (R Z376 u7 7) 8) u40 40)⟩,⟨Z1636,(R (R Z6168 u7 7) u64 64),Z1636,Z1636⟩,⟨(R u113 Z2516 113),(R (R Z7758 u40 40) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u63 (R (R Z3237 u31 31) u47 47) 63)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u94 94),Z5042,(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94)⟩,⟨Z1864,(R Z6758 u40 40),Z1864,Z1864⟩,(R u84 Z2673 84),Z3540⟩,⟨⟨Z1042,Z5674,Z1042,Z1042⟩,⟨Z2077,(R (R Z7109 u7 7) u94 94),Z2077,Z2077⟩,Z2840,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4356 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1403,Z5826,Z1403,Z1403⟩,⟨(R u45 Z2309 45),(R (R Z7462 u31 31) u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3056⟩,⟨⟨Z489,Z4716,Z489,Z489⟩,⟨(R Z1674 u94 94),Z6310,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2550 113),(R (R Z7802 u31 31) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3316⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5450 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),(R (R Z6850 u40 40) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2731,Z3614⟩,⟨⟨(R Z1142 u94 94),Z5694,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7152 u7 7) u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2873,Z3828⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4508,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1443 90),Z5855,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7617 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3101⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4995,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1769,Z6442,Z1769,Z1769⟩,⟨(R u113 Z2602 113),(R Z7837 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3375⟩,⟨⟨Z936,(R Z5478 u22 22),Z936,Z936⟩,⟨Z1975,(R (R Z6895 u7 7) u40 40),Z1975,Z1975⟩,Z2772,Z3671⟩,⟨⟨(R u8 Z1221 8),Z5761,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2213 43),(R (R Z7264 u64 64) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2890,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4084,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1337 90),Z5786,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2241 107),(R Z7360 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2973⟩,⟨⟨(R u78 Z290 78),Z4612,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),(R Z6116 u7 7),(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R u49 Z2499 49),(R Z7684 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3186⟩,⟨⟨Z604,Z5027,Z604,Z604⟩,⟨(R u107 Z1828 107),(R (R Z6670 u40 40) u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2660,Z3465⟩,⟨⟨(R u84 Z1030 84),(R Z5503 u22 22),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2029,(R (R Z7063 u7 7) u16 16),Z2029,Z2029⟩,(R u63 (R u23 Z2796 23) 63),Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4323 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1383 u31 31),Z5807,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2274 107),(R Z7390 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z406,Z4678,Z406,Z406⟩,⟨Z1656,(R Z6246 u16 16),Z1656,Z1656⟩,⟨(R u113 Z2521 113),(R (R (R Z7775 u31 31) u64 64) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3304⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z5047,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1876,(R (R Z6773 u16 16) u40 40),Z1876,Z1876⟩,(R u49 Z2682 49),Z3572⟩,⟨⟨(R u93 Z1088 93),Z5678,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2083,(R (R Z7117 u7 7) u64 64),Z2083,Z2083⟩,Z2853,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4360 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,Z5832,Z1410,Z1410⟩,⟨(R u109 Z2319 109),(R (R Z7478 u40 40) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4956 u22 22),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6372 u31 31),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7811 u31 31) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5465 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1939,(R Z6863 u40 40),Z1939,Z1939⟩,Z2748,Z3620⟩,⟨⟨(R Z1146 u94 94),Z5699,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2155,(R (R Z7160 u7 7) u40 40),Z2155,Z2155⟩,Z2877,Z3832⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4564,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1447 84),Z5863,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z7644 u31 31),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3105⟩,⟨⟨(R u107 Z554 107),Z4999,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1774,(R Z6490 u64 64),Z1774,Z1774⟩,⟨(R u113 Z2612 113),(R Z7845 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3395⟩,⟨⟨(R u84 Z972 84),(R Z5483 u22 22),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1982,(R Z6976 u40 40),Z1982,Z1982⟩,Z2776,Z3679⟩,⟨⟨(R u84 Z1245 84),Z5765,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u43 Z2224 43),(R (R Z7306 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u49 Z2898 49),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1278 u26 26),Z5771,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2229 107),(R (R Z7335 u16 16) u31 31),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z227 65),Z4576,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1452 90),(R Z6005 u40 40),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2479,(R Z7656 u94 94),Z2479,Z2479⟩,(R u109 Z3139 109)⟩,⟨⟨Z579,Z5015,Z579,Z579⟩,⟨Z1781,(R (R Z6572 u31 31) u94 94),Z1781,Z1781⟩,⟨Z2628,(R Z7852 u64 64),Z2628,Z2628⟩,Z3417⟩,⟨⟨(R u84 Z1018 84),(R Z5489 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1993 u110 110),(R (R Z7010 u31 31) u40 40),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2781,Z3686⟩⟩,⟨⟨⟨Z35,Z4094,Z35,Z35⟩,⟨(R u90 Z1349 90),Z5793,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2247 43),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2984⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4632,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R Z6136 u7 7) u94 94),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u113 Z2509 113),(R (R Z7733 u31 31) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨Z614,Z5033,Z614,Z614⟩,⟨Z1847,(R Z6708 u64 64),Z1847,Z1847⟩,Z2665,Z3495⟩,⟨⟨(R u84 Z1035 84),Z5665,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2041,(R (R Z7076 u7 7) u40 40),Z2041,Z2041⟩,Z2819,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4332 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1390,Z5814,Z1390,Z1390⟩,⟨Z2294,(R Z7395 u16 16),Z2294,Z2294⟩,(R u107 Z3033 107)⟩,⟨⟨Z463,Z4694,Z463,Z463⟩,⟨Z1661,(R (R Z6264 u16 16) u31 31),Z1661,Z1661⟩,⟨(R u49 Z2526 49),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3309⟩,⟨⟨(R u78 Z815 78),Z5054,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1886,(R Z6787 u40 40),Z1886,Z1886⟩,(R u113 Z2713 113),Z3585⟩,⟨⟨Z1127,Z5685,Z1127,Z1127⟩,⟨(R Z2097 u72 72),(R (R (R Z7139 u7 7) u40 40) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R (R Z2866 u40 40) u64 64),Z3811⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4492,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1423,Z5841,Z1423,Z1423⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7506 u40 40),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3079⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4961 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1746,(R Z6414 u94 94),Z1746,Z1746⟩,⟨Z2574,(R (R Z7822 u40 40) u64 64),Z2574,Z2574⟩,Z3333⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5470 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R Z1964 u40 40),(R Z6872 u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2762,Z3641⟩,⟨⟨(R u23 Z1161 23),Z5753,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2179,(R Z7167 u7 7),Z2179,Z2179⟩,Z2882,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5776,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2234 107),(R Z7339 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2952⟩,⟨⟨(R Z244 u77 77),Z4598,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u84 Z1456 84),(R Z6032 u7 7),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2483 u110 110),(R Z7667 u40 40),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3158⟩,⟨⟨(R Z588 u16 16),Z5019,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z6606 u31 31) u40 40),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2645,Z3436⟩,⟨⟨(R u84 Z1022 84),(R Z5494 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z2017 u40 40) u47 47),(R Z7036 u64 64),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,Z2785,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5798,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2251 43),(R (R Z7382 u16 16) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2989⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4652,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u93 Z1599 93),(R Z6156 u7 7),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2513 113),(R (R Z7747 u31 31) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z5038,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R Z1859 u40 40),(R (R Z6739 u7 7) u94 94),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u84 Z2669 84),Z3517⟩,⟨⟨(R u84 Z1039 84),Z5670,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2047,(R (R Z7101 u7 7) u40 40),Z2047,Z2047⟩,(R (R Z2837 u87 87) u127 127),Z3764⟩⟩,⟨⟨⟨Z88,(R Z4350 u22 22),Z88,Z88⟩,⟨Z1397,Z5823,Z1397,Z1397⟩,⟨(R u45 Z2306 45),Z7448,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3047 u127 127)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4702,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1671,(R (R Z6290 u16 16) u64 64),Z1671,Z1671⟩,⟨(R u49 Z2531 49),(R (R Z7795 u64 64) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3313 u127 127)⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R Z5447 u22 22),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1890,(R Z6823 u40 40),Z1890,Z1890⟩,(R u113 Z2720 113),Z3601⟩,⟨⟨Z1134,Z5690,Z1134,Z1134⟩,⟨(R Z2101 u72 72),(R (R (R Z7146 u7 7) u31 31) u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2870,Z3823⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4496,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1440 90),Z5850,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2334 45),(R (R Z7556 u40 40) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3097⟩,⟨⟨(R u43 Z522 43),Z4992,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1755,Z6430,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z7833 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3351⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5475 u22 22),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R Z1969 u40 40),(R Z6883 u64 64),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2769,Z3654⟩,⟨⟨(R u23 (R u8 Z1209 8) 23),Z5757,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R Z2204 u110 110),(R (R Z7172 u7 7) u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z2886,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4074,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1299 93),Z5781,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2238 107),(R (R Z7353 u16 16) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2968 u26 26)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4606,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u93 Z1505 93),(R Z6098 u64 64),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u49 Z2490 49),(R Z7675 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3181 u64 64)⟩,⟨⟨Z596,Z5024,Z596,Z596⟩,⟨(R u107 Z1818 107),(R Z6650 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2653 u20 20),Z3462⟩,⟨⟨(R u84 Z1027 84),(R Z5499 u22 22),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z2022 u7 7) u47 47),(R (R (R Z7059 u7 7) u16 16) u94 94),(R (R Z2022 u7 7) u47 47),(R (R Z2022 u7 7) u47 47)⟩,Z2790,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1362,Z5803,Z1362,Z1362⟩,⟨(R u107 Z2271 107),(R (R Z7386 u16 16) u40 40),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2993⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),Z4668,(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z6182,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7765 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3301⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z5043,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1870,(R Z6767 u16 16),Z1870,Z1870⟩,(R u84 Z2674 84),Z3553⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z5675,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2078,(R (R Z7110 u7 7) u31 31),Z2078,Z2078⟩,Z2841,Z3771⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4357 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1407,Z5828,Z1407,Z1407⟩,⟨(R u45 Z2310 45),(R (R Z7467 u31 31) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3061⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4722,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1677 u94 94),(R Z6346 u64 64),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2551 113),(R (R Z7803 u31 31) u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5451 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),(R Z6852 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2734,Z3616⟩,⟨⟨(R Z1143 u94 94),Z5695,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7157 u7 7) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2874,Z3829⟩⟩,⟨⟨⟨Z182,Z4556,Z182,Z182⟩,⟨(R u84 Z1444 84),Z5857,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7622 u40 40) u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3102⟩,⟨⟨(R u107 Z542 107),Z4996,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1770,(R Z6446 u64 64),Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R (R Z7839 u40 40) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3378⟩,⟨⟨(R Z960 u20 20),(R Z5479 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1976,(R (R Z6900 u7 7) u64 64),Z1976,Z1976⟩,Z2773,Z3672⟩,⟨⟨(R u84 Z1238 84),Z5762,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u43 Z2214 43),(R Z7295 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2891,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4086,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1341 90),Z5789,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2243 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u78 Z291 78),Z4616,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),(R Z6118 u7 7),(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R u49 Z2505 49),(R Z7686 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3189⟩,⟨⟨Z608,Z5029,Z608,Z608⟩,⟨(R u107 Z1830 107),(R (R Z6672 u40 40) u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u84 Z2661 84),Z3467⟩,⟨⟨(R u84 Z1031 84),(R Z5504 u22 22),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2032,(R (R Z7064 u7 7) u16 16),Z2032,Z2032⟩,(R u23 Z2797 23),Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4324 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1384,Z5808,Z1384,Z1384⟩,⟨(R u107 Z2275 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R u1 Z414 1),Z4680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1657,(R Z6248 u16 16),Z1657,Z1657⟩,⟨Z2522,(R (R Z7776 u40 40) u94 94),Z2522,Z2522⟩,Z3305⟩,⟨⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z5048,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨Z1879,(R Z6774 u16 16),Z1879,Z1879⟩,(R u49 Z2688 49),Z3575⟩,⟨⟨(R Z1091 u87 87),Z5681,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2086,(R (R Z7122 u7 7) u40 40),Z2086,Z2086⟩,(R (R Z2861 u40 40) u64 64),Z3795⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4362 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1411,Z5833,Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R Z7482 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z498 78),(R Z4957 u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6398 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7814 u31 31) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5466 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,(R Z6868 u64 64),Z1943,Z1943⟩,Z2755,Z3633⟩,⟨⟨(R Z1147 u94 94),Z5700,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2175,(R (R Z7161 u7 7) u40 40),Z2175,Z2175⟩,Z2878,Z3842⟩⟩,⟨⟨⟨Z194,Z4568,Z194,Z194⟩,⟨(R u84 Z1448 84),Z5864,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7646 u40 40),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R u107 Z558 107),Z5000,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1775,(R Z6492 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2614 113),(R Z7847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3399⟩,⟨⟨Z982,(R Z5484 u22 22),Z982,Z982⟩,⟨Z1985,(R Z6981 u64 64),Z1985,Z1985⟩,Z2777,Z3680⟩,⟨⟨(R (R Z1251 u72 72) u87 87),Z5766,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z7314 u16 16) u40 40),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u49 Z2902 49),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 (R u90 Z1281 90) 93),Z5772,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u107 Z2230 107),(R Z7336 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z232 65),Z4580,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z6006 u40 40),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z2480,(R (R Z7659 u64 64) u94 94),Z2480,Z2480⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z585,Z5016,Z585,Z585⟩,⟨Z1782,(R (R Z6597 u64 64) u94 94),Z1782,Z1782⟩,Z2633,Z3432⟩,⟨⟨(R u84 Z1019 84),(R Z5490 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1994 u110 110),(R Z7016 u40 40),(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2782,Z3688⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1353 90),Z5794,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2248 43),(R (R (R Z7371 u16 16) u31 31) u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u90 Z2985 90)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4636,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R Z6140 u7 7) u31 31),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u113 Z2510 113),(R Z7734 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z615,Z5034,Z615,Z615⟩,⟨Z1851,(R Z6725 u40 40),Z1851,Z1851⟩,Z2666,Z3496⟩,⟨⟨(R u84 Z1036 84),Z5666,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z2043,(R (R Z7081 u7 7) u64 64),Z2043,Z2043⟩,(R Z2834 u127 127),Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1391,Z5817,Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R (R Z7396 u16 16) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z474,Z4696,Z474,Z474⟩,⟨Z1668,(R (R Z6270 u16 16) u40 40),Z1668,Z1668⟩,⟨(R u49 Z2527 49),(R (R Z7790 u64 64) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3310⟩,⟨⟨(R u78 Z816 78),(R Z5444 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1887,(R Z6800 u40 40),Z1887,Z1887⟩,(R u113 Z2714 113),Z3587⟩,⟨⟨Z1128,Z5687,Z1128,Z1128⟩,⟨(R Z2098 u72 72),(R (R Z7141 u7 7) u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2867,Z3813⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4493,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1432,Z5845,Z1432,Z1432⟩,⟨(R u45 Z2330 45),(R Z7535 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3089⟩,⟨⟨(R u90 Z505 90),(R Z4962 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1748,(R Z6418 u31 31),Z1748,Z1748⟩,⟨(R u49 Z2576 49),Z7825,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3337⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5471 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1965 u40 40),(R (R Z6873 u40 40) u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2763,Z3644⟩,⟨⟨(R (R u23 (R Z1172 u7 7) 23) u31 31),Z5754,(R (R u23 (R Z1172 u7 7) 23) u31 31),(R (R u23 (R Z1172 u7 7) 23) u31 31)⟩,⟨Z2201,(R (R Z7169 u7 7) u64 64),Z2201,Z2201⟩,Z2883,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5777,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2235 107),(R Z7340 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2958⟩,⟨⟨Z247,Z4600,Z247,Z247⟩,⟨(R u84 Z1457 84),Z6048,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2484 u110 110),(R Z7672 u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3163⟩,⟨⟨(R Z590 u16 16),Z5021,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1801 43),(R (R Z6626 u31 31) u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R Z2650 u20 20),Z3437⟩,⟨⟨(R u84 Z1024 84),(R Z5495 u22 22),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R (R Z2018 u7 7) u40 40) u47 47),(R (R Z7053 u7 7) u16 16),(R (R (R Z2018 u7 7) u40 40) u47 47),(R (R (R Z2018 u7 7) u40 40) u47 47)⟩,Z2786,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4106,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5799,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2252 43),(R (R Z7383 u16 16) u40 40),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u8 Z365 8),Z4656,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z6160 u7 7),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u113 Z2514 113),(R Z7748 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z5039,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R Z1862 u40 40),(R (R Z6742 u7 7) u40 40),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2671,Z3521⟩,⟨⟨(R u84 Z1040 84),Z5672,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z2048,(R (R Z7106 u7 7) u64 64),Z2048,Z2048⟩,(R (R Z2838 u87 87) u127 127),Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4352 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1398,Z5824,Z1398,Z1398⟩,⟨(R u45 Z2307 45),(R Z7457 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3052⟩,⟨⟨(R u78 Z486 78),Z4704,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1672 u94 94),(R (R Z6292 u16 16) u64 64),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2532 49),(R (R Z7796 u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3314 u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5448 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),(R Z6833 u40 40),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2725 113),Z3602⟩,⟨⟨Z1137,Z5691,Z1137,Z1137⟩,⟨Z2102,(R (R Z7149 u7 7) u31 31),Z2102,Z2102⟩,Z2871,Z3826⟩⟩,⟨⟨⟨Z176,Z4498,Z176,Z176⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5853,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 Z2335 45),(R Z7572 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3099⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4993,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1756,Z6434,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R Z7834 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3357⟩,⟨⟨(R u90 Z926 90),(R Z5476 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1972,(R (R Z6885 u7 7) u16 16),Z1972,Z1972⟩,Z2770,Z3656⟩,⟨⟨(R u23 Z1210 23),Z5758,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R Z2206 u110 110),(R (R Z7182 u16 16) u40 40),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z2888,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4076,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1335 90),Z5783,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2239 107),(R (R Z7356 u16 16) u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u78 Z281 78),Z4608,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1507 93),(R (R Z6108 u7 7) u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u49 Z2495 49),(R (R Z7677 u40 40) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3182 u64 64)⟩,⟨⟨Z602,Z5025,Z602,Z602⟩,⟨(R u107 Z1819 107),(R Z6652 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2654 u20 20),Z3463⟩,⟨⟨(R u84 Z1028 84),(R Z5500 u22 22),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2023,(R (R (R Z7060 u7 7) u16 16) u31 31),Z2023,Z2023⟩,(R u63 Z2792 63),Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4321 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1368,Z5804,Z1368,Z1368⟩,⟨(R u107 Z2272 107),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2999⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),Z4674,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z6230 u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2518 113),(R (R (R Z7770 u31 31) u40 40) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3302⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z5044,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1874,(R (R Z6770 u16 16) u94 94),Z1874,Z1874⟩,Z2675,Z3555⟩,⟨⟨(R u93 Z1076 93),Z5676,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2080,(R (R Z7112 u7 7) u40 40),Z2080,Z2080⟩,Z2844,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4358 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1408,Z5829,Z1408,Z1408⟩,⟨(R u45 Z2311 45),(R Z7468 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3067⟩,⟨⟨(R u78 Z492 78),Z4724,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6350,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7804 u31 31) u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5452 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R (R Z6855 u64 64) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2745,Z3618⟩,⟨⟨Z1144,Z5696,Z1144,Z1144⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7158 u7 7) u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2875,Z3830⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4558,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1445,Z5858,Z1445,Z1445⟩,⟨Z2435,(R Z7626 u64 64),Z2435,Z2435⟩,Z3103⟩,⟨⟨(R u107 Z547 107),Z4997,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1771,(R Z6464 u31 31),Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R (R Z7841 u40 40) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3392⟩,⟨⟨(R u84 Z970 84),(R Z5481 u22 22),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1979,(R (R Z6926 u16 16) u40 40),Z1979,Z1979⟩,Z2774,Z3674⟩,⟨⟨(R u84 Z1240 84),Z5763,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u43 Z2222 43),(R (R Z7301 u16 16) u40 40),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2892,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4088,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1342 90),Z5790,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2244 43),(R (R (R Z7362 u16 16) u31 31) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u78 Z293 78),Z4626,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),(R Z6120 u7 7),(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u113 Z2506 113),(R Z7687 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3195⟩,⟨⟨Z609,Z5030,Z609,Z609⟩,⟨Z1837,(R Z6698 u64 64),Z1837,Z1837⟩,Z2662,Z3488⟩,⟨⟨(R u84 Z1032 84),(R Z5506 u22 22),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z2034,(R (R Z7065 u7 7) u16 16),Z2034,Z2034⟩,(R u63 (R u23 Z2802 23) 63),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4329 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1385 u31 31),Z5809,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2276 107),(R Z7392 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R u65 Z440 65),Z4684,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1658,(R Z6256 u16 16),Z1658,Z1658⟩,⟨(R u49 Z2523 49),(R Z7778 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3306⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z5049,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1882,(R Z6775 u16 16),Z1882,Z1882⟩,(R u49 Z2694 49),Z3578⟩,⟨⟨Z1122,Z5682,Z1122,Z1122⟩,⟨Z2087,(R (R Z7127 u7 7) u64 64),Z2087,Z2087⟩,(R Z2863 u40 40),Z3797⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4364 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1413,Z5835,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z7485 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3076⟩,⟨⟨Z500,(R Z4958 u22 22),Z500,Z500⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6402,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7816 u31 31) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3324⟩,⟨⟨Z883,(R Z5467 u22 22),Z883,Z883⟩,⟨Z1949,(R Z6869 u40 40),Z1949,Z1949⟩,(R Z2756 u22 22),Z3635⟩,⟨⟨(R u23 Z1149 23),Z5702,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2176,(R (R (R Z7162 u7 7) u40 40) u64 64),Z2176,Z2176⟩,Z2879,Z3843⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4570,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1449,Z5866,Z1449,Z1449⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z7649,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z559 u79 79),Z5012,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1778,(R Z6540 u31 31),Z1778,Z1778⟩,⟨(R u113 Z2616 113),(R Z7848 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3412⟩,⟨⟨(R Z988 u87 87),(R Z5485 u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1988,(R (R Z7003 u40 40) u94 94),Z1988,Z1988⟩,Z2778,Z3682⟩,⟨⟨Z1254,Z5768,Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R (R Z7326 u16 16) u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2921 113),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1283 90),Z5774,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2232 107),(R (R Z7337 u16 16) u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2942⟩,⟨⟨(R u65 Z233 65),Z4584,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z6008 u40 40),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨Z2481,(R (R Z7661 u31 31) u40 40),Z2481,Z2481⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z586 u16 16),Z5017,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1784,(R (R Z6598 u64 64) u94 94),Z1784,Z1784⟩,Z2640,Z3433⟩,⟨⟨(R u84 Z1020 84),(R Z5491 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1995 u110 110),(R Z7021 u64 64),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2783,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5796,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z7377 u16 16) u40 40),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4640,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R Z6146 u7 7) u40 40),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u113 Z2511 113),(R (R Z7735 u40 40) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨Z616,Z5036,Z616,Z616⟩,⟨Z1853,(R Z6730 u64 64),Z1853,Z1853⟩,(R u84 Z2667 84),Z3498⟩,⟨⟨(R u84 Z1037 84),Z5667,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z2044,(R (R Z7089 u7 7) u40 40),Z2044,Z2044⟩,(R (R Z2835 u87 87) u127 127),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4346 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1392,Z5820,Z1392,Z1392⟩,⟨(R u45 Z2300 45),(R (R Z7397 u16 16) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4698,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1669,(R (R Z6272 u16 16) u40 40),Z1669,Z1669⟩,⟨(R u49 Z2528 49),(R Z7791 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3311 u127 127)⟩,⟨⟨(R u78 Z819 78),(R Z5445 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1888,(R Z6812 u40 40),Z1888,Z1888⟩,(R u113 Z2718 113),Z3598⟩,⟨⟨Z1131,Z5688,Z1131,Z1131⟩,⟨(R Z2099 u72 72),(R (R Z7142 u7 7) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2868,Z3816⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4494,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5847,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2331 45),(R (R Z7538 u64 64) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3090⟩,⟨⟨Z512,(R Z4963 u22 22),Z512,Z512⟩,⟨Z1749,Z6422,Z1749,Z1749⟩,⟨(R u49 Z2577 49),(R Z7829 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3339⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5473 u22 22),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R Z1966 u40 40),(R Z6877 u64 64),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2764,Z3652⟩,⟨⟨(R (R u23 (R Z1173 u7 7) 23) u31 31),Z5755,(R (R u23 (R Z1173 u7 7) 23) u31 31),(R (R u23 (R Z1173 u7 7) 23) u31 31)⟩,⟨(R Z2202 u110 110),(R Z7170 u7 7),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z2884,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4062 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1290 90),Z5779,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2236 107),(R (R Z7342 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2960⟩,⟨⟨(R u8 Z251 8),Z4602,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u84 Z1459 84),Z6050,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R Z2485 u110 110),(R Z7673 u40 40),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3176⟩,⟨⟨(R Z591 u16 16),Z5022,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1807,(R (R Z6628 u31 31) u64 64),Z1807,Z1807⟩,(R Z2651 u20 20),Z3439⟩,⟨⟨(R u84 Z1025 84),(R Z5496 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R (R Z2020 u7 7) u40 40) u47 47),(R (R Z7056 u7 7) u16 16),(R (R (R Z2020 u7 7) u40 40) u47 47),(R (R (R Z2020 u7 7) u40 40) u47 47)⟩,Z2787,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4108,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5800,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z7384 u16 16) u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),Z4660,(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨Z1625,(R (R Z6166 u7 7) u64 64),Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R Z7753 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R u78 Z708 78),Z5040,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1863 u40 40),(R (R Z6747 u7 7) u64 64),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u84 Z2672 84),Z3524⟩,⟨⟨(R u84 Z1041 84),Z5673,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z2076,(R Z7108 u7 7),Z2076,Z2076⟩,(R (R Z2839 u87 87) u127 127),Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4354 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1399,Z5825,Z1399,Z1399⟩,⟨(R u45 Z2308 45),(R (R Z7460 u64 64) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3054⟩,⟨⟨(R u90 Z488 90),Z4712,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1673 u94 94),Z6298,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2549 113),(R (R Z7797 u31 31) u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5449 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),(R Z6842 u40 40),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2726 113),Z3613⟩,⟨⟨Z1140,Z5693,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7151 u7 7) u31 31) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2872,Z3827⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4500,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1442 90),Z5854,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2337 45),(R (R Z7604 u64 64) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3100⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4994,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1768,Z6438,Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R (R Z7836 u40 40) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3372⟩,⟨⟨(R u90 Z927 90),(R Z5477 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1973,(R (R Z6892 u7 7) u94 94),Z1973,Z1973⟩,Z2771,Z3660⟩,⟨⟨(R u23 (R u8 Z1211 8) 23),Z5759,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u43 Z2212 43),(R Z7232 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2889,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1336 90),Z5784,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2240 107),(R Z7358 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u78 Z282 78),Z4610,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1510 93),(R Z6112 u7 7),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u49 Z2496 49),(R Z7681 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3184 u64 64)⟩,⟨⟨Z603,Z5026,Z603,Z603⟩,⟨(R u107 Z1827 107),(R Z6658 u40 40),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2659,Z3464⟩,⟨⟨(R u84 Z1029 84),(R Z5501 u22 22),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2026,(R (R (R Z7062 u7 7) u16 16) u40 40),Z2026,Z2026⟩,(R u63 Z2795 63),Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4322 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,Z5805,Z1369,Z1369⟩,⟨(R u107 Z2273 107),(R Z7388 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4676,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z6242 u16 16),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7772 u31 31) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3303⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z5045,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1875,(R Z6772 u16 16),Z1875,Z1875⟩,Z2681,Z3557⟩,⟨⟨(R u93 Z1077 93),Z5677,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2081,(R Z7115 u7 7),Z2081,Z2081⟩,Z2847,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4359 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1409,Z5830,Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7473 u64 64),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3068⟩,⟨⟨(R u78 Z496 78),(R Z4954 u22 22),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6352,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R Z7807 u31 31) u40 40) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5464 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),(R (R Z6857 u31 31) u40 40),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2746,Z3619⟩,⟨⟨(R Z1145 u94 94),Z5698,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7159 u7 7) u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2876,Z3831⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4560,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1446,Z5860,Z1446,Z1446⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z7632 u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,Z3104⟩,⟨⟨(R u107 Z548 107),Z4998,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1772,(R Z6470 u40 40),Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R (R Z7842 u40 40) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3393⟩,⟨⟨(R u84 Z971 84),(R Z5482 u22 22),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1981,(R (R Z6931 u16 16) u64 64),Z1981,Z1981⟩,Z2775,Z3675⟩,⟨⟨Z1242,Z5764,Z1242,Z1242⟩,⟨(R u43 Z2223 43),(R Z7305 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2893,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1343 90),Z5791,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2245 43),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R Z296 u72 72),Z4628,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),(R Z6124 u7 7),(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨(R u113 Z2507 113),(R (R Z7704 u64 64) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3205 u110 110)⟩,⟨⟨Z612,Z5031,Z612,Z612⟩,⟨Z1840,(R Z6700 u64 64),Z1840,Z1840⟩,(R u84 Z2663 84),Z3491⟩,⟨⟨(R u84 Z1033 84),Z5663,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z2035,(R (R Z7066 u7 7) u16 16),Z2035,Z2035⟩,(R u63 (R u23 Z2807 23) 63),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4330 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1387,Z5811,Z1387,Z1387⟩,⟨(R u107 Z2277 107),(R Z7393 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R Z455 u77 77),Z4686,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1659,(R (R Z6260 u16 16) u94 94),Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R (R Z7781 u64 64) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3307⟩,⟨⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z5051,(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨Z1884,(R Z6777 u16 16),Z1884,Z1884⟩,(R u113 Z2708 113),Z3582⟩,⟨⟨Z1124,Z5683,Z1124,Z1124⟩,⟨Z2089,(R (R Z7131 u7 7) u40 40),Z2089,Z2089⟩,(R (R Z2864 u40 40) u64 64),Z3799⟩⟩,⟨⟨⟨Z139,Z4488,Z139,Z139⟩,⟨Z1419,Z5839,Z1419,Z1419⟩,⟨(R u109 Z2323 109),(R Z7487 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4959 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1731,Z6406,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z7818 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3325⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z5468 u22 22),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1960,(R Z6870 u40 40),Z1960,Z1960⟩,(R Z2757 u22 22),Z3637⟩,⟨⟨(R u23 Z1152 23),Z5703,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2177,(R Z7165 u7 7),Z2177,Z2177⟩,Z2880,Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4572,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5869,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z7651 u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,(R u45 Z3113 45)⟩,⟨⟨Z565,Z5013,Z565,Z565⟩,⟨Z1779,(R Z6546 u40 40),Z1779,Z1779⟩,⟨(R u113 Z2617 113),(R Z7850 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3413⟩,⟨⟨(R u84 Z1016 84),(R Z5486 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1990 u110 110),(R Z7005 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2779,Z3683⟩,⟨⟨(R (R Z1275 u26 26) u29 29),Z5769,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u107 Z2227 107),(R Z7333 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2924 113),Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29866 ok29866)
