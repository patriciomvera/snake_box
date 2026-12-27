import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s38836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 10551960982613777399830) (lf 1008918479804039244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747289221) (lf 131951999451166) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1044957721445335096) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926082057) (lf 3424597) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 112159850332176) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906480269) (lf 927833890537193512) (lf 15906480269) (lf 15906480269)) (node (lf 1080994218402152652) (lf 801717702841729036) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956871) (lf 1597475) (lf 9731956871) (lf 9731956871)) (node (lf 7583834161) (lf 131951596797976) (lf 7583834161) (lf 7583834161)) (node (lf 974937) (lf 131954281152576) (lf 974937) (lf 974937)) (node (lf 7852564533) (lf 1044925284241702948) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813074) (lf 12080144436) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716906541208) (lf 13422362652) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321749) (lf 954873080487510088) (lf 6510321749) (lf 6510321749)) (node (lf 16175079617) (lf 107763280150566) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 1335443) (lf 3195187) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 5829855753602429288464) (lf 106113677910161) (lf 106113677910161)) (node (lf 15503777927) (lf 7600959365160463040542) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 630578717843881992) (lf 15638257831) (lf 15638257831))) (node (node (lf 6198790635083801870468) (lf 3440993) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 900799098633388048) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 139650057355316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 8707745985290935238668) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10035244958226898321416) (lf 107212584484888) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133603213598867) (lf 864774699660869656) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023635) (lf 116562057658446) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 11946688562) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 954868679756480540) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1040479) (lf 9371954912317672259668) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 12348489776) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 954842291477118992) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 1144001175227432990) (lf 13490495625) (lf 13490495625)) (node (lf 128108608430249) (lf 91268592222216) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 3342703) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578863022218) (lf 6641539518842936737816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174915729) (lf 8855337974269622157364) (lf 16174915729) (lf 16174915729)) (node (lf 1657386792662171752) (lf 1098966279941685268) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 98966985670684) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 954846692208443416) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 7822284280641524072506) (lf 5973286937) (lf 5973286937)) (node (lf 8389615675) (lf 1099005863165591656) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 16107462768) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114341567) (lf 1008922871206674460) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 116008409235476) (lf 942181) (lf 942181)) (node (lf 3440913) (lf 134152364916786) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3539273) (lf 13355786375) (lf 13355786375)) (node (lf 1324080283297005574) (lf 7527028265980833103888) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 59928551661581) (lf 11275305000) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 6567707499954620760076) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419495) (lf 98966247473176) (lf 16040419495) (lf 16040419495)) (node (lf 1728707) (lf 9372026952319524274228) (lf 1728707) (lf 1728707)) (node (lf 7986896947) (lf 9002812830075578630164) (lf 7986896947) (lf 7986896947))) (node (node (lf 29139004465157) (lf 900809546275553310) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098979476296204436) (lf 1008898681950502940) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1007643) (lf 7600977398250670227520) (lf 1007643) (lf 1007643)) (node (lf 1711436585663037532) (lf 101166076067876) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3959660571) (lf 918841539252813888) (lf 3959660571) (lf 3959660571)) (node (lf 106115624272032) (lf 98966650126366) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990851) (lf 122606686961702) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 130857453863016) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 88521357615247) (lf 1008922875703066708) (lf 88521357615247) (lf 88521357615247)) (node (lf 7822338331541218279556) (lf 7379535385880762466334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 14966882372) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432583) (lf 3359063) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128485) (lf 131951059927056) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629901) (lf 1080956277868068904) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833233612) (lf 1062926485121531916) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113810124955787) (lf 878294295977984016) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695639569) (lf 7527109335172172431384) (lf 62125695639569) (lf 62125695639569)) (node (lf 679959) (lf 113263120072776) (lf 679959) (lf 679959)) (node (lf 134706483601589) (lf 11141382182) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1677910035) (lf 954870335466537012) (lf 1677910035) (lf 1677910035)) (node (lf 67624193450035) (lf 15033171996) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241820749) (lf 9371873843126332932172) (lf 6241820749) (lf 6241820749)) (node (lf 139654084690112) (lf 828755793683021866) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 872488965) (lf 3326259) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 6862873421732043227152) (lf 123705863905425) (lf 123705863905425)) (node (lf 40136939708425) (lf 8855355976573503766558) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 78074452492296) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 3539297) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 927820696397660176) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214353) (lf 8264979113515059462196) (lf 13893214353) (lf 13893214353)) (node (lf 140203907735759) (lf 10738581518) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1225005488064790536) (lf 10939990040) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 8929061900174174208146) (lf 8855337958876459368472) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1630359) (lf 139651802185806) (lf 1630359) (lf 1630359)) (node (lf 7986815033) (lf 1044936279357980728) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 13422362691) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244511) (lf 1080973869248479260) (lf 35738356244511) (lf 35738356244511)) (node (lf 2089183) (lf 1144037459111149664) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 13153894448) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 1143993478645252112) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 7527082322370501181480) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461608) (lf 9127198728) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 15944059559947) (lf 3457393) (lf 15944059559947) (lf 15944059559947)) (node (lf 2885984269) (lf 7379409281792660979736) (lf 2885984269) (lf 2885984269)) (node (lf 16175079569) (lf 8855355988668131672116) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792527921200) (lf 9002749779680795328532) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10403094675) (lf 112163272884252) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 1143997876692549656) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 918836586887086138) (lf 14564368537) (lf 14564368537)) (node (lf 17114816755) (lf 747687701318516772) (lf 17114816755) (lf 17114816755))) (node (node (lf 119309428072601) (lf 1335420) (lf 119309428072601) (lf 119309428072601)) (node (lf 140200551866527) (lf 123153624596508) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 10738098224) (lf 1892581) (lf 1892581)) (node (lf 3391763) (lf 127555697705016) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208417415) (lf 3440973) (lf 11208417415) (lf 11208417415)) (node (lf 15503532199) (lf 9371702673355143708688) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939107644646129676) (lf 7822284270745919422504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 738678309214519308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112159850864772) (lf 3416479) (lf 112159850864772) (lf 112159850864772)) (node (lf 12819161231) (lf 7822230218754297856024) (lf 12819161231) (lf 12819161231)) (node (lf 64327135043605) (lf 112162668904506) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 129752305074196) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840614172431630340) (lf 954849988058832926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 12080021532) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 8855365002464456196160) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 104464611000356) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550660251) (lf 105561438289955) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 7527082316872943042590) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 93464058789930) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 9003074085033454960744) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 8191075032088930599054) (lf 1144030866671910996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 8855274911780210950174) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 15839420524) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 3490135) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 8264979093723850162192) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322920488879339946054) (lf 105565196386356) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856897103) (lf 101164465455116) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892706439) (lf 9664225296) (lf 13892706439) (lf 13892706439)) (node (lf 32439150206995) (lf 837753101896597528) (lf 32439150206995) (lf 32439150206995)) (node (lf 974871) (lf 13422788680) (lf 974871) (lf 974871)) (node (lf 134706416484532) (lf 1062942981286101034) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 2080563207) (lf 98966986260532) (lf 2080563207) (lf 2080563207)) (node (lf 105015911276715) (lf 864793387331960860) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 1080976069077368908) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 107763548586026) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 8855121781696298680336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12101532535098123534404) (lf 927828392979054622) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047274569) (lf 10738532360) (lf 7047274569) (lf 7047274569))) (node (node (lf 2885804043) (lf 3309923) (lf 2885804043) (lf 2885804043)) (node (lf 1044928033423917192) (lf 1143993478646038544) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16175079631) (lf 7379562419573154644020) (lf 16175079631) (lf 16175079631)) (node (lf 17114718439) (lf 93468018163726) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520417992841) (lf 918817891967852568) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638579221) (lf 8855355973274968883224) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 139652204838996) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862825528) (lf 15570567272) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84628054252196339615170568) (lf 13826023502) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1432179870104240158) (lf 1008918473160097820) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1585320401457348696) (lf 950340894631034892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 16375513136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 6862900443329807499280) (lf 125906229469349) (lf 125906229469349)) (node (lf 99740291179273090748661770) (lf 9371756729744811786280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992018976014504) (lf 127552476479496) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315267621) (lf 711652312329994264) (lf 7315267621) (lf 7315267621)) (node (lf 1080987069697327248) (lf 927840487606960180) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194345) (lf 828743699055116308) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 131954482479132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 918821190502694940) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 8855392020763685584954) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 93469494558756) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576596) (lf 17046683715) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356228145) (lf 139646433460252) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 1826976) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 9003074058645175894072) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786663461) (lf 7527082309176361648144) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 7527172394363048755240) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501035) (lf 1062937482385784844) (lf 8389501035) (lf 8389501035))) (node (node (lf 43432789811215) (lf 3539325) (lf 43432789811215) (lf 43432789811215)) (node (lf 130854635782310) (lf 9371756720948718764056) (lf 130854635782310) (lf 130854635782310)) (node (lf 134704738771093) (lf 131953878499386) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679253) (lf 9002893894868871446548) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108257235091) (lf 11274838056) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825541145) (lf 927840484519739420) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 9371900858127027437632) (lf 1728715) (lf 1728715)) (node (lf 17114816703) (lf 130852890460196) (lf 17114816703) (lf 17114816703))) (node (node (lf 1279038238836817932) (lf 918844288233209928) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 9371756724247253647390) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 116010825220144) (lf 7047258149) (lf 7047258149)) (lf 3440927)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 131954482577520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 7822284265248361283614) (lf 13893181639) (lf 13893181639)) (node (lf 108203214782563847118569510) (lf 16376389748) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 92919001391241) (lf 3490139) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335525) (lf 7527136352371890192400) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040714439) (lf 116560312827956) (lf 16040714439) (lf 16040714439)) (node (lf 13503584177088541573222) (lf 107761535320076) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9346855575561) (lf 1080971122617221136) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 7600923333064909127704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777863) (lf 123158993305676) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 129753110380592) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 12482723875) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 1080966172666970140) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 9372026966613175435342) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 828760191729549360) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 810727101253779472) (lf 303139) (lf 303139)) (node (lf 12101532535098123517960) (lf 9371900839435329765406) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584161833) (lf 90169080578056) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 927825091356753944) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16174915785) (lf 8855301945472603127860) (lf 16174915785) (lf 16174915785)) (node (lf 62129856946281) (lf 10738630676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940489) (lf 1080971123154092056) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412501) (lf 927825094444171288) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 16107143280) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 1062953976402378814) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 14228676692) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575611) (lf 954876376337989660) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 1044951121422778380) (lf 1843421) (lf 1843421)) (node (lf 3260687) (lf 101167015591986) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 4764852231) (lf 4764852231)) (node (lf 1026913085091496068) (lf 711647914283483152) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197963) (lf 112161460944936) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 720654015100207116) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351139264657915916) (lf 7379454317788934766616) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 680003) (lf 9371900851529957670964) (lf 680003) (lf 680003)) (node (lf 1974509) (lf 1098959680723877908) (lf 1974509) (lf 1974509))) (node (node (lf 15944596496389) (lf 10603487262) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098979476296319140) (lf 11274616860) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1007699) (lf 1144016568390221882) (lf 1007699) (lf 1007699)) (node (lf 1711436586065756268) (lf 6789203550022498926628) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 1080966176089964602) (lf 1269787) (lf 1269787)) (node (lf 175926222979120) (lf 7822176178857304195102) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892515) (lf 122606552743972) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 127556503011396) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209157) (lf 3490127) (lf 40133852209157) (lf 40133852209157)) (node (lf 31339370061863) (lf 9371756716550672252944) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906480325) (lf 8855355982071061905448) (lf 15906480325) (lf 15906480325)) (node (lf 8389501029) (lf 91268860657676) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593089371192508422) (lf 3441023) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4362477609) (lf 112160387203096) (lf 4362477609) (lf 4362477609)) (node (lf 9002984002601856041108) (lf 112163071557696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566565) (lf 765702107344224292) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 1008913530189774888) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973658265) (lf 98964368424988) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 918844283468480584) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 828753594659766310) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164980977407000588) (lf 109959484866627) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747322053) (lf 112160789856286) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 127558314950704) (lf 7852564517) (lf 7852564517)) (lf 3178789))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 155653) (lf 155653)) (node (lf 10551960982613777399822) (lf 1080976073842098252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840311429) (lf 10604216350) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241445) (lf 1062965522885083192) (lf 15638241445) (lf 15638241445))) (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 113259361976336) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 8265096200508301541416) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957302051044) (lf 828739301008605196) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10671497359) (lf 734170311808974864) (lf 10671497359) (lf 10671497359)) (node (lf 7583703057) (lf 10201563160) (lf 7583703057) (lf 7583703057)) (node (lf 729111) (lf 12885917760) (lf 729111) (lf 729111)) (node (lf 7852433461) (lf 1062939682751217700) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087049461892) (lf 13087703092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532782744) (lf 13690830876) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510321741) (lf 9371900862525073948744) (lf 6510321741) (lf 6510321741)) (node (lf 17047617760) (lf 127554489745446) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 1597587) (lf 3227955) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 6198790635077291409424) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486430125394151096454) (lf 7822320294045380313118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 3473761) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 9371846788543219826704) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214409) (lf 7379535397975390371892) (lf 13893214409) (lf 13893214409)) (node (lf 16175194347) (lf 8707908114877520871436) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224988445433233416) (lf 810731499300347928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 837768498751226002) (lf 9371810764144247308312) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728663) (lf 123159127523406) (lf 1728663) (lf 1728663)) (node (lf 139654554599654) (lf 12349341752) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 13745439023113) (lf 13087801408) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126002723126591642) (lf 1080969471201902620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778271) (lf 1080980467123880020) (lf 778271) (lf 778271)) (node (lf 3482023) (lf 1044936275599491120) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 1008885487810871312) (lf 1368227) (lf 1368227)) (node (lf 15638143177) (lf 98967321215016) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 8560036922513145774088) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 3288686629) (lf 86871619387416) (lf 3288686629) (lf 3288686629)) (node (lf 16175079625) (lf 900818889842688052) (lf 16175079625) (lf 16175079625)) (node (lf 13577312605488510992432) (lf 6567779561946705330196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422724115) (lf 1335324) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 9371900836136794882072) (lf 101716973740197) (lf 101716973740197)) (node (lf 729113) (lf 864793391358541882) (lf 729113) (lf 729113)) (node (lf 8523833459) (lf 1071986464424575084) (lf 8523833459) (lf 8523833459))) (node (node (lf 101715094446217) (lf 16107044931) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117023) (lf 1080980466318344220) (lf 140200686117023) (lf 140200686117023)) (node (lf 876647) (lf 14161182740) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 9003074055346641010738) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (node (lf 1324114368224616482) (lf 8264898028930557345808) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12249124504285601153092) (lf 139649252048936) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 6789068428839538032652) (lf 16040943787) (lf 16040943787))) (node (node (lf 918813498284261508) (lf 3219847) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819193999) (lf 7379508360984463310872) (lf 12819193999) (lf 12819193999)) (node (lf 1990867) (lf 1144013269855338548) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 101165002326036) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 918823944785068062) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515577) (lf 1080956277062172700) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 8855355995265201438784) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 8560118002699601379364) (lf 2089087) (lf 2089087))) (node (node (lf 3959676955) (lf 927847087293972544) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 6862999530218191224862) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1004403883113906214) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 134155988795496) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 1138821) (lf 1138821)) (node (lf 105014166282395) (lf 1008922877850550356) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412634141899923931268) (lf 7527109338470707314718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 15570108499) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454791) (lf 3408215) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833158153) (lf 9664692240) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854107422429315212) (lf 9372026945722454507560) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957302001868) (lf 6789203536828359393292) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 13892706443) (lf 810737552788455440) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446929) (lf 7822257240352062128152) (lf 62126769446929) (lf 62126769446929)) (node (lf 778311) (lf 116561655005256) (lf 778311) (lf 778311)) (node (lf 134705544077493) (lf 1044926383753330726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080579607) (lf 1008905283517022260) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957909018) (lf 16107044892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369941) (lf 8855446073854818779212) (lf 8389369941) (lf 8389369941)) (node (lf 139654084690112) (lf 11408900138) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 7379382255796850196496) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259986953) (lf 918821193724297246) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 8781289765007005958152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793767399556) (lf 3195235) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 1008885489690476560) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101190345) (lf 8855274923874838855732) (lf 15101190345) (lf 15101190345)) (node (lf 17114734831) (lf 1044923084010487822) (lf 17114734831) (lf 17114734831))) (node (node (lf 79724190736521) (lf 10201096216) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376418857106) (lf 900803496679899160) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023575) (lf 123159530176596) (lf 2023575) (lf 2023575)) (node (lf 7852597305) (lf 1098979474886524984) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330428896601853558792) (lf 13423370312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956091) (lf 109959484866588) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826975) (lf 1144046255204171888) (lf 1826975) (lf 1826975)) (node (lf 3211529) (lf 15570108464) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 3557105701) (lf 6198817656675055681552) (lf 3557105701) (lf 3557105701)) (node (lf 1663051) (lf 7600869298665473605672) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1044909887320358920) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42333143932939) (lf 3482023) (lf 42333143932939) (lf 42333143932939)) (node (lf 7315218469) (lf 7526983234382605828120) (lf 7315218469) (lf 7315218469)) (node (lf 1080987069697327304) (lf 918833288352202804) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16175194349) (lf 93468420816916) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 116559171977244) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 810734797835190300) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272265) (lf 8855364999165921312826) (lf 15101272265) (lf 15101272265)) (node (lf 17114816747) (lf 6789149506826970382372) (lf 17114816747) (lf 17114816747))) (node (node (lf 119309428007049) (lf 1015875) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325151) (lf 1144037459110920220) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 101165807853624) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 129754720993336) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 127004935774343) (lf 98965710602256) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980293) (lf 8265006128515753967656) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 765699906978791436) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 16040386703) (lf 8264952076524132401176) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632900) (lf 113262180548666) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 134150351650836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 954870333990141982) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639449) (lf 837768490630152220) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 927847084676726848) (lf 2056413) (lf 2056413)) (node (lf 14093884494345342271550) (lf 107763145932836) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550627475) (lf 105564056027200) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 7822230222052832739358) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 14161362986) (lf 7315726437) (lf 7315726437)) (lf 3522845)))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 1080987068958376032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 837756400431480862) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 15838576735) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454789) (lf 3359067) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 8855274904083629555728) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322848423038629232654) (lf 109963242962996) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826572574799) (lf 8707691942095406694412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 13087408144) (lf 13892837519) (lf 13892837519)) (node (lf 11289668610479358230546) (lf 9371783742546483036184) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 103367511432038938879508502) (lf 139651399532616) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1103514964915290292) (lf 101165807632432) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256524826167014998022) (lf 107214464319540) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911211163) (lf 900822184887795740) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369885) (lf 9372026965513663807564) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 127554758180906) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079192) (lf 684626316519211024) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12101460469257547055112) (lf 9371873817837565493278) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7584161893) (lf 1044923083607834632) (lf 7584161893) (lf 7584161893))) (node (node (lf 5033287691) (lf 3342691) (lf 5033287691) (lf 5033287691)) (node (lf 1044936279962468488) (lf 810731499300290584) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15101190289) (lf 7527136372163099492404) (lf 15101190289) (lf 15101190289)) (node (lf 17114718415) (lf 9529851918) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731956873) (lf 918841536568459288) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864371) (lf 918817895189413912) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385289) (lf 131956428636256) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862694456) (lf 15839002732) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560988168) (lf 14227767331) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1432213955031851066) (lf 1080976068271767580) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1585320401457348696) (lf 950360685840629772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195149) (lf 1062957271447273520) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436549) (lf 7084261372214724771856) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893214411) (lf 102265856147496) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 129751499767816) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167521805) (lf 3375481) (lf 5167521805) (lf 5167521805)) (node (lf 7315267597) (lf 9371657641756916432920) (lf 7315267597) (lf 7315267597)) (node (lf 1080987069697294480) (lf 9371873829932193398836) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974511) (lf 9932505108) (lf 1974511) (lf 1974511))) (node (node (lf 1220629) (lf 13087244316) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 954849988058529820) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007709) (lf 954865383906115642) (lf 1007709) (lf 1007709)) (node (lf 1144052310303654074) (lf 828752495148138532) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 7969822186296669536392) (lf 17047249022) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047669808) (lf 6641584558137745408030) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 127554087092307) (lf 1925351) (lf 1925351)) (node (lf 3277079) (lf 127556100358206) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541666164743) (lf 3408207) (lf 22541666164743) (lf 22541666164743)) (node (lf 31338833174565) (lf 7600869285471334072336) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 7822320299542938452008) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 1098966279404814348) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794827) (lf 3359103) (lf 43432789794827) (lf 43432789794827)) (node (lf 130853293572238) (lf 102264782405656) (lf 130853293572238) (lf 130853293572238)) (node (lf 9003002018649834406084) (lf 12483264570) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679221) (lf 9003056024455457079316) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136283283) (lf 13087604776) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511056563710483300376) (lf 954862082686615580) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056403) (lf 1008911877969543232) (lf 2056403) (lf 2056403)) (node (lf 17114783983) (lf 134151425392676) (lf 17114783983) (lf 17114783983))) (node (node (lf 10478164980977407000588) (lf 954873085252239432) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 102265185058846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 122607894986800) (lf 7315693637) (lf 7315693637)) (lf 3473695)))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 139648916504700) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503794375) (lf 8265006123018195828766) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 1099008065611399276) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 7600923328666862616592) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714383) (lf 123157382692916) (lf 16040714383) (lf 16040714383)) (node (lf 13503521126143666995278) (lf 127552744914956) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 26939175854093) (lf 89619862355984) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816485367955) (lf 7822284261949826400280) (lf 102816485367955) (lf 102816485367955)) (node (lf 2023641) (lf 131955086458956) (lf 2023641) (lf 2023641)) (node (lf 1040503) (lf 130852622024752) (lf 1040503) (lf 1040503))) (node (node (lf 10671546515) (lf 12483584058) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 102262903357468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160135106764) (lf 1144027563506499662) (lf 123160135106764) (lf 123160135106764)) (node (lf 3293443) (lf 11945787440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3326271) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 9663905808) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 1008893186271871006) (lf 15638012103) (lf 15638012103)) (node (lf 7047028777) (lf 8560027915313891016712) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 954846689523630104) (lf 12550758539) (lf 12550758539)) (node (lf 13758963857) (lf 864790092823658548) (lf 13758963857) (lf 13758963857)) (node (lf 62129856946225) (lf 882793497827508244) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805715085) (lf 107212585271320) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 9371873814539030609944) (lf 31339638464533) (lf 31339638464533)) (node (lf 794713) (lf 139654083887216) (lf 794713) (lf 794713)) (node (lf 8523849851) (lf 1098986071956291652) (lf 8523849851) (lf 8523849851))) (node (node (lf 88520954929289) (lf 15033720928) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691405471) (lf 1080977167783411740) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101304993) (lf 1062926485121818636) (lf 15101304993) (lf 15101304993)) (node (lf 3293455) (lf 8707691962986127622194) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 9371657637358869921808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8634004080183119200394) (lf 116559507521576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 78074720927756) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 3473785) (lf 112709673787531) (lf 112709673787531)) (node (lf 1351139265060569100) (lf 7527028270378879615000) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 942163) (lf 1008905280899776564) (lf 942163) (lf 942163)) (node (lf 1974505) (lf 6789203541226405904404) (lf 1974505) (lf 1974505))) (node (node (lf 29139004497941) (lf 10940039198) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319124) (lf 864783491727163420) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 679963) (lf 7527172407557188288576) (lf 679963) (lf 679963)) (node (lf 1711436586065756252) (lf 97867541135396) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2080612379) (lf 900825489529700416) (lf 2080612379) (lf 2080612379)) (node (lf 12953575609) (lf 8855193846986918133790) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 14161313828) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 129755526299716) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 102264245534736) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 918826691282436136) (lf 13758931085) (lf 13758931085)) (node (lf 8389501005) (lf 8560036924712169029644) (lf 8389501005) (lf 8389501005))) (node (node (lf 87420906365067) (lf 3473791) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288670225) (lf 113259898847256) (lf 3288670225) (lf 3288670225)) (node (lf 9003002017000365523092) (lf 113262583201856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 90170691289124) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 1144021519011135528) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288604825) (lf 1144013269854748700) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 9371864833728054919240) (lf 2056347) (lf 2056347)) (node (lf 17114734817) (lf 11140464678) (lf 17114734817) (lf 17114734817))) (node (node (lf 1279072873654419468) (lf 109964250021960) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377215173) (lf 113260301500446) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 134154579509296) (lf 6778560549) (lf 6778560549)) (lf 3195173))))) (node (node (node (node (node (lf 155659) (lf 3162407) (lf 155659) (lf 155659)) (node (lf 10551960982613777367054) (lf 112163273277516) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377182341) (lf 139648580960286) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 13154017348) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 116557896908816) (lf 31339370061861) (lf 31339370061861)) (node (lf 121509793800333) (lf 9371900844932887904296) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 9395634188) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892722831) (lf 878285499884830736) (lf 13892722831) (lf 13892722831)) (node (lf 35737416572945) (lf 139648178307096) (lf 35737416572945) (lf 35737416572945)) (node (lf 680007) (lf 139650862661696) (lf 680007) (lf 680007)) (node (lf 68727329300533) (lf 91270202916902) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 954862087250813060) (lf 837768497676632116) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1531963) (lf 13825064988) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 1080973870054113352) (lf 8389402717) (lf 8389402717)) (node (lf 17047617728) (lf 129753513033766) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 6641512492847125954576) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 8855337962174994251806) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8559919828922833928200) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 8265060158517142978576) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101190349) (lf 7600896326860307644468) (lf 15101190349) (lf 15101190349)) (node (lf 140203907735783) (lf 9003074034455920082956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225005488064806924) (lf 810731500307120152) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1089973376486105250) (lf 7527172385566955733016) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1826967) (lf 131955220676686) (lf 1826967) (lf 1826967)) (node (lf 7986913385) (lf 855785095008075832) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759301653) (lf 13422362659) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227823600260169882) (lf 918844280247222300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1144030862041382996) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 1098979471933243440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 1080943082922541072) (lf 1400995) (lf 1400995)) (node (lf 14564270217) (lf 7084360464600666636328) (lf 14564270217) (lf 14564270217)) (node (lf 132506789159081) (lf 93467615510536) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (node (lf 3288686605) (lf 6862900447727854010392) (lf 3288686605) (lf 3288686605)) (node (lf 15101141137) (lf 9371846808334429126708) (lf 15101141137) (lf 15101141137)) (node (lf 1657386792662171696) (lf 6789140490831622602772) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 82814444134824463330082835) (lf 1597468) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 1080947481775046680) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272277) (lf 900822188377571386) (lf 15101272277) (lf 15101272277)) (node (lf 8523833451) (lf 1099008062188847212) (lf 8523833451) (lf 8523833451))) (node (node (lf 101715631349897) (lf 16107724912) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325087) (lf 116556554731548) (lf 12819325087) (lf 12819325087)) (node (lf 942187) (lf 14966489108) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 104465953177656) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 11208351879) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 8855193839290336739344) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249052438445024641036) (lf 7379562412976084877352) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846250155) (lf 81373255860236) (lf 16846250155) (lf 16846250155))) (node (node (lf 112159850864778) (lf 3375485) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040583339) (lf 7527082313574408159256) (lf 16040583339) (lf 16040583339)) (node (lf 1728659) (lf 105565599039546) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 8707691946493453205524) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801187861) (lf 918841536971112478) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542169) (lf 92367298560028) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 918839885421969472) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 8707691955289546227748) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579283) (lf 954870336271843392) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 7084360459103108497438) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 14161330214) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 130857722298476) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 88521357582479) (lf 1080980471888609364) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670170696942895236) (lf 7822257243650597011486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 15570985064) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 1144006672785571880) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 97865930522636) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 9663963152) (lf 10671480967) (lf 10671480967)) (node (lf 11216124835161333628944) (lf 8264979098121896673304) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 974919) (lf 123158724870216) (lf 974919) (lf 974919)) (node (lf 134706416615636) (lf 93469226172458) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1677910023) (lf 1008913530995081268) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957843482) (lf 1015836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 1008918475039309900) (lf 6241820701) (lf 6241820701)) (node (lf 16107962560) (lf 97867943788586) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 7526956208386795044880) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745221) (lf 9371864810638310735902) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 738678308946083848) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3228003) (lf 1138699) (lf 1138699)) (node (lf 828755251310133384) (lf 9371954874934276915216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174932169) (lf 837768495059386420) (lf 16174932169) (lf 16174932169)) (node (lf 16175194319) (lf 1098966279539032078) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520417992845) (lf 13087473688) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482805) (lf 9371846792941266337816) (lf 1482805) (lf 1482805)) (node (lf 9076798002143725928598) (lf 131955623329876) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7047159865) (lf 12751994942) (lf 7047159865) (lf 7047159865))) (node (node (lf 10330573011789929414664) (lf 13691805772) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 1144024264971190300) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 14161084424) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 15838576688) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 6641539514444890226704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 8855247895680004816936) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 101164197019656) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 15944059559941) (lf 3506545) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315218445) (lf 7600770210677578252312) (lf 7315218445) (lf 7315218445)) (node (lf 1008919579920498832) (lf 9371864822732938641460) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16175194349) (lf 9002776801278559600660) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 116561319460892) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 10603446300) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272217) (lf 927843786141843514) (lf 15101272217) (lf 15101272217)) (node (lf 17114816699) (lf 91270471270436) (lf 17114816699) (lf 17114816699))) (node (node (lf 6789122479188201341064) (lf 1597564) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1144019871287689374) (lf 131949717749788) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990885) (lf 1310803) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 134152767569976) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035920284480454790) (lf 6862999522521609830416) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906480331) (lf 8855301938875533361192) (lf 15906480331) (lf 15906480331)) (node (lf 68727060930667) (lf 87970325856268) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 17043571204107) (lf 3473789) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040583311) (lf 8855247886883911794712) (lf 16040583311) (lf 16040583311)) (node (lf 102762089264516544363790356) (lf 116560715481146) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 9002866873271107174420) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 810740302842593320) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543145) (lf 864790088797028380) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 8265096213702441074752) (lf 1810587) (lf 1810587)) (node (lf 17114816759) (lf 127554355527716) (lf 17114816759) (lf 17114816759))) (node (node (lf 12550627467) (lf 105561438314560) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 8855247890182446678046) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 14966669354) (lf 7852597349) (lf 7852597349)) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 123158389555296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6912811079) (lf 9371783745845017919518) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 15839518828) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 837748703850086416) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322920488879339945998) (lf 112162266251316) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826438324303) (lf 9002839847275296391180) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7600770206283894702214) (lf 900827137522073616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289920815357093109794) (lf 7379562404179991855128) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1777875) (lf 113263388508236) (lf 1777875) (lf 1777875)) (node (lf 1103514964915290292) (lf 1310768) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893331) (lf 1144013272338382900) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610987) (lf 954865381221548060) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305045) (lf 1144026463994871884) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 129753781469226) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453079184) (lf 9371630615761105649680) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135754527523827993837576) (lf 8855392005370522796062) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454227529) (lf 6125057697579801018376) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3506535) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962452104) (lf 10200776728) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16174932113) (lf 7600923348458071916596) (lf 16174932113) (lf 16174932113)) (node (lf 9372026984762366017742) (lf 101164599672846) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715087) (lf 954870333587488792) (lf 10805715087) (lf 10805715087)) (node (lf 29140480991253) (lf 9371864807339775852568) (lf 29140480991253) (lf 29140480991253)) (node (lf 729173) (lf 15033401440) (lf 729173) (lf 729173)) (node (lf 1693418338057388088) (lf 15973220462) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560971784) (lf 14228414548) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1432213955031851038) (lf 112158508154908) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 193520556818524) (lf 14161117196) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211535) (lf 1062977062656868400) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 810740302977712260) (lf 7600770206279531741200) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15772262603) (lf 105564391079976) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 130851011411976) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932933) (lf 3408249) (lf 42333143932933) (lf 42333143932933)) (node (lf 7315169293) (lf 92369177608216) (lf 7315169293) (lf 7315169293)) (node (lf 1080987069563076752) (lf 8265096207105371308084) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175177961) (lf 1044916484390125588) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944596496403) (lf 139648916504604) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 1008893184392282140) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 1008908579434659898) (lf 761883) (lf 761883)) (node (lf 68727732084845) (lf 11006246948) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7969822190145161576584) (lf 864793393975787578) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926223028280) (lf 92369580261406) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 134151156957267) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 129755123646526) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852209159) (lf 3440975) (lf 40133852209159) (lf 40133852209159)) (node (lf 22542605918217) (lf 8855247882485865283600) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 900812292772921384) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389533805) (lf 90169349013516) (lf 8389533805) (lf 8389533805))) (node (node (lf 43432789794823) (lf 3383707) (lf 43432789794823) (lf 43432789794823)) (node (lf 130854635782286) (lf 105563317338136) (lf 130854635782286) (lf 130854635782286)) (node (lf 8117540287063797563540) (lf 139650460008506) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 9003074038853966594068) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516071190661) (lf 864783498371137576) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703145) (lf 1008905279020367900) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 1080969472007602240) (lf 1728667) (lf 1728667)) (node (lf 17114783935) (lf 8707908128071660404772) (lf 17114783935) (lf 17114783935))) (node (node (lf 1279072873654468628) (lf 1080973874818842696) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115941660810297348) (lf 105563719991326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1728560) (lf 7315693605) (lf 7315693605)) (lf 3490079)))) (node (node (node (node (lf 1335435) (lf 3260721) (lf 1335435) (lf 1335435)) (node (lf 106113677910169) (lf 139651063988348) (lf 106113677910169) (lf 106113677910169)) (node (lf 13490512007) (lf 8855301933377975222302) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 720652915320127496) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402149) (lf 8855301925681393827856) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717199) (lf 131953475846196) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584177088541573198) (lf 129751768203276) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 26939175854089) (lf 107212048400400) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213615283) (lf 8265006119719660945432) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777815) (lf 13691224140) (lf 1777815) (lf 1777815)) (node (lf 974951) (lf 134151156957232) (lf 974951) (lf 974951))) (node (node (lf 10671546503) (lf 12482797626) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078634) (lf 1144016568389681180) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794719) (lf 8855446078252865290324) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 1062947375842476080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 837748699420655632) (lf 352291) (lf 352291)) (node (lf 13490512009) (lf 1080950780309930014) (lf 13490512009) (lf 13490512009)) (node (lf 108807456308923179341512744) (lf 747672308155727880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 15772115115) (lf 83571205439512) (lf 15772115115) (lf 15772115115)) (node (lf 16175079629) (lf 9371810779537410097204) (lf 16175079629) (lf 16175079629)) (node (lf 62129856913457) (lf 1044923084413141012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715081) (lf 1144021517937393688) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864357) (lf 8265096191712208519192) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288921) (lf 17046683772) (lf 6510288921) (lf 6510288921)) (node (lf 8389615731) (lf 1062977066146562152) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715094462601) (lf 15033983072) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117051) (lf 113258019799068) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272225) (lf 1098994316951322636) (lf 15101272225) (lf 15101272225)) (node (lf 3375377) (lf 9002839868166017318962) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682161262724) (lf 92368640737296) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 123156577386536) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 9002650696090946486284) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 3506553) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819194023) (lf 8855193843688383250456) (lf 12819194023) (lf 12819194023)) (node (lf 679955) (lf 9371954894725486215220) (lf 679955) (lf 679955)) (node (lf 1990771) (lf 97866467393556) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 10603749406) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 900812289282998300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007691) (lf 7600959383852160712768) (lf 1007691) (lf 1007691)) (node (lf 1711436586065690716) (lf 8707664933691781955620) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1946378259) (lf 900827140743299136) (lf 1946378259) (lf 1946378259)) (node (lf 12953575585) (lf 756691607138664478) (lf 12953575585) (lf 12953575585)) (node (lf 1925315) (lf 14966620196) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 130855037943876) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128487) (lf 105562780467216) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611405) (lf 9371864816135868874792) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873101) (lf 6789167508031340363788) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 7583703081) (lf 116558433779736) (lf 7583703081) (lf 7583703081)) (node (lf 729171) (lf 116561118134336) (lf 729171) (lf 729171)) (node (lf 8389566517) (lf 828752502127525924) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 12080021539) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532881064) (lf 12482723868) (lf 105565532881064) (lf 105565532881064)) (node (lf 9224371956932425629850) (lf 927851482723237960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114734785) (lf 1044926379994775590) (lf 17114734785) (lf 17114734785))) (node (node (lf 1302559) (lf 1144024269602144328) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 116558836432926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 14161428530) (lf 15906709733) (lf 15906709733)) (lf 3227941))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 1144026468625399884) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670172896167502018) (lf 7084387480700872769566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 14161576004) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869319544422404) (lf 3539285) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 123154966773776) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 1008898683830009896) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957302051020) (lf 1044912086343614476) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10671480971) (lf 107212047613968) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446953) (lf 7379535382582227583000) (lf 62126769446953) (lf 62126769446953)) (node (lf 974931) (lf 112163608428616) (lf 974931) (lf 974931)) (node (lf 68727329169461) (lf 828753601639153702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 918833290969448500) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 14227767324) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 1144024264971616328) (lf 6510321693) (lf 6510321693)) (node (lf 17047486656) (lf 8707908129171172032550) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 1089541) (lf 3309875) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 83572547584016) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729259987013) (lf 9371846796239801221150) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 720654014831771656) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 9371864802941729341456) (lf 128105521160357) (lf 128105521160357)) (node (lf 16174932173) (lf 7822257255745224917044) (lf 16174932173) (lf 16174932173)) (node (lf 16175194343) (lf 87970460073998) (lf 16175194343) (lf 16175194343))) (node (node (lf 1225005488064806920) (lf 10200834072) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1089970077883973778) (lf 7822320290746845429784) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023623) (lf 13825441870) (lf 2023623) (lf 2023623)) (node (lf 7986913337) (lf 882806692772347960) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759301641) (lf 13423108168) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 954873077803057180) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1080987064193646688) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 12751192112) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 79173158928400) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 7379508369780556333096) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461640) (lf 828737101985349640) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 7315267627) (lf 7084261376612771282968) (lf 7315267627) (lf 7315267627)) (node (lf 16174882961) (lf 7600977391653600460852) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792662138928) (lf 90169885884436) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10134659219) (lf 109964249595932) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 9372026936926361485336) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564368585) (lf 8855355991966666555450) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 1099009161700474990) (lf 8523833403) (lf 8523833403))) (node (node (lf 119307817394313) (lf 1015843) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325179) (lf 1144030862041055260) (lf 17114325179) (lf 17114325179)) (node (lf 106994141370981130044981282) (lf 1062965520469164052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 107764488110136) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 13355835527) (lf 13355835527)) (node (lf 11342766215) (lf 756683910557270032) (lf 11342766215) (lf 11342766215)) (node (lf 12249124504285601153036) (lf 7527136365566029725736) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15772246187) (lf 9002677717688710758412) (lf 15772246187) (lf 15772246187))) (node (node (lf 112159649513604) (lf 3391869) (lf 112159649513604) (lf 112159649513604)) (node (lf 16040419471) (lf 7600869289869380583448) (lf 16040419471) (lf 16040419471)) (node (lf 1744981) (lf 109963645616186) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 9002839851673342902292) (lf 16443662515) (lf 16443662515))) (node (node (lf 83417800140907063963435012) (lf 954849988058570782) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543157) (lf 1144006672784883740) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 8265069192104676802624) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 9002839860469435924516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579275) (lf 1008913531800387648) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 7379508364282998194206) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1044957720237375526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 134156257230956) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 105014032031887) (lf 116561319788628) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172895966150788) (lf 8264979101420431556638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 15838576723) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 3473751) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 7084387473004291375120) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 102266661453876) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856929871) (lf 9002812825677532119052) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113810124955783) (lf 10939924496) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 8855274908481676066840) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 131954818023496) (lf 581655) (lf 581655)) (node (lf 134706416615604) (lf 11409817642) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 2080563219) (lf 1080962877555081268) (lf 2080563219) (lf 2080563219)) (node (lf 11585104749883086422042) (lf 17046683676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369933) (lf 9371954907919625748556) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 101166478721066) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3309881) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745617040) (lf 7600743184681767469072) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729259970569) (lf 8855364983772758523934) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161895) (lf 87970057420808) (lf 7584161895) (lf 7584161895))) (node (node (lf 1006739467) (lf 3260771) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468516) (lf 9372026932528314974224) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893181585) (lf 9371783757939645825076) (lf 13893181585) (lf 13893181585)) (node (lf 17114718443) (lf 90169483231246) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956877) (lf 900827138058944536) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 7600977376260437671960) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 14228095060) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825560) (lf 13154648132) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10330573028832560988180) (lf 13825761358) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216705567) (lf 954875276826345500) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 1062965519663857672) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293449) (lf 15972810800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 86871082516496) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302214667) (lf 810740300225347624) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110232232) (lf 8560117987306438590472) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1946296333) (lf 3539313) (lf 1946296333) (lf 1946296333)) (node (lf 3288637453) (lf 8855148807692109463576) (lf 3288637453) (lf 3288637453)) (node (lf 1080977173958426768) (lf 8855364995867386429492) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16175194345) (lf 801722100888240148) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 123158389325852) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 864777994168942620) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564270233) (lf 8265096210403906191418) (lf 14564270233) (lf 14564270233)) (node (lf 16846315707) (lf 8560036937906308562980) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969714099905612644488) (lf 17046683683) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 1144046255204073500) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1728672) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 8707908139066776682552) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3539277) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 7084360451406527102992) (lf 1384489) (lf 1384489)) (node (lf 13758980237) (lf 864783495753891880) (lf 13758980237) (lf 13758980237)) (node (lf 68726792478797) (lf 10738565132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 17043571204103) (lf 3506557) (lf 17043571204103) (lf 17043571204103)) (node (lf 104465014505614) (lf 810731504132325400) (lf 104465014505614) (lf 104465014505614)) (node (lf 102762974726248130400632852) (lf 123157785346106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566579) (lf 8560172037099036901396) (lf 8389566579) (lf 8389566579))) (node (node (lf 99516071190675) (lf 11274616867) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 900818886352863260) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 954868682440998976) (lf 1826971) (lf 1826971)) (node (lf 17114816751) (lf 129753378816036) (lf 17114816751) (lf 17114816751))) (node (node (lf 837756402512576650) (lf 107215269625920) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 810734802667208734) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 101160640249904) (lf 7047258181) (lf 7047258181)) (lf 3408159)))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843072142) (lf 1144037463741677664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6912860231) (lf 7527136360068471586846) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 16376291444) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 3473755) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 7379562399781945344016) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879339913230) (lf 113261777895476) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826438291535) (lf 104463000387596) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 918841536031588368) (lf 1187857) (lf 1187857)) (node (lf 11289920812058490978322) (lf 7527136356769936703512) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1827033) (lf 116561923440716) (lf 1827033) (lf 1827033)) (node (lf 134705476960436) (lf 127554087092272) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10671562903) (lf 1144021519816441908) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 1008908577555300380) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 1080977168588996686) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 134151828045866) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453030032) (lf 711647907975233552) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12101532535098123534344) (lf 954849990743326750) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7584161865) (lf 738665108900970504) (lf 7584161865) (lf 7584161865))) (node (node (lf 10403029131) (lf 3178857) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 918817891967795224) (lf 1400875) (lf 1400875)) (node (lf 15101173961) (lf 7822284277342989189172) (lf 15101173961) (lf 15101173961)) (node (lf 1974385) (lf 129751902421006) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 1008913529116033048) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 8855364980474223640600) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 139653010145376) (lf 5973385241) (lf 5973385241)) (node (lf 1693417238545760312) (lf 16375873652) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 84122774184073) (lf 14227767363) (lf 84122774184073) (lf 84122774184073)) (node (lf 1432213954964701214) (lf 1144026463994478620) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 193520556818520) (lf 14966423564) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244303) (lf 1099008059235991600) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682362613922) (lf 8264852992934283558928) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13758980235) (lf 109962437656616) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167620109) (lf 3424633) (lf 5167620109) (lf 5167620109)) (node (lf 1351139265060618252) (lf 6862945483724127797272) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 696403) (lf 8855392017465150701620) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 1062930883168043028) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190509587) (lf 139651063988252) (lf 46731190509587) (lf 46731190509587)) (node (lf 828761849185206420) (lf 86869740339228) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 680011) (lf 1080966173472718906) (lf 680011) (lf 680011)) (node (lf 14020088513050675347548) (lf 1044925280483147812) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7969822190145161560200) (lf 1008913531397734458) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926223028272) (lf 7379454321087469649950) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 1004393987374891044) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 134153170223166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271621) (lf 3457359) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241189) (lf 810727106085814288) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738501) (lf 9371846801737359360040) (lf 14832738501) (lf 14832738501)) (node (lf 7584194637) (lf 747674507178983436) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961376916589078724614) (lf 3408255) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130854635749518) (lf 109961363914776) (lf 130854635749518) (lf 130854635749518)) (node (lf 9003002018649834406036) (lf 109964048269376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415221) (lf 747687708834709540) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117108257235077) (lf 918841537642201128) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288703129) (lf 1080962874132037660) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 8855355999663247949896) (lf 2056395) (lf 2056395)) (node (lf 17114718399) (lf 93469628776486) (lf 17114718399) (lf 17114718399))) (node (node (lf 1279072873654468620) (lf 109959484866595) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115943859833552900) (lf 109961766567966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1826864) (lf 7852564549) (lf 7852564549)) (lf 3522847)))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 684626310076760080) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893165191) (lf 864777998195752990) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 6124949611188743929864) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 864770301614358544) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 12080611380) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584177088541540430) (lf 134149814779916) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 26939175837705) (lf 1144021517400522768) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602810945683) (lf 8855301930079440338968) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728711) (lf 139651667968076) (lf 1728711) (lf 1728711)) (node (lf 17114783987) (lf 828760198708920370) (lf 17114783987) (lf 17114783987))) (node (node (lf 711652314142883974) (lf 13087752250) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126004372998078618) (lf 918839882200645660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 1008922873085821012) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 1098976173398310960) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 864770297587531792) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 9372026940224896368670) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 6789149491433807593480) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 1143997876691763224) (lf 15771984011) (lf 15771984011)) (node (lf 15101173905) (lf 7527172400960118521908) (lf 15101173905) (lf 15101173905)) (node (lf 62129722695729) (lf 1071944682177413140) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 107212987154460) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864341) (lf 8855392002071987912728) (lf 64325255864341) (lf 64325255864341)) (node (lf 729161) (lf 7379562422871689527354) (lf 729161) (lf 729161)) (node (lf 8389615723) (lf 1071984265401319528) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520954912905) (lf 16107044899) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575583) (lf 1144027563506122780) (lf 12953575583) (lf 12953575583)) (node (lf 1843361) (lf 14161133582) (lf 1843361) (lf 1843361)) (node (lf 3408145) (lf 129754318340146) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 7084306408210998558736) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 131952670539816) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 666609713886167052) (lf 16846282987) (lf 16846282987))) (node (node (lf 79174300680324) (lf 3539321) (lf 79174300680324) (lf 79174300680324)) (node (lf 11476983951) (lf 9371702677753190219800) (lf 11476983951) (lf 11476983951)) (node (lf 1745107) (lf 1080962874937835572) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 8707664924895688933396) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801155093) (lf 13087522846) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 918826688060915740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 614427) (lf 9371846814931498893376) (lf 614427) (lf 614427)) (node (lf 14020088513050675347548) (lf 9002812838871671652388) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946378251) (lf 918839888039215168) (lf 1946378251) (lf 1946378251)) (node (lf 12953526433) (lf 9371702681051725103134) (lf 12953526433) (lf 12953526433)) (node (lf 1925283) (lf 1044957720103157796) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 129757942218856) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 109960827043856) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832738445) (lf 7822347321140702724136) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823949) (lf 93467883945996) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477585) (lf 123155503644696) (lf 4362477585) (lf 4362477585)) (node (lf 729159) (lf 123158187999296) (lf 729159) (lf 729159)) (node (lf 7852564565) (lf 11007164452) (lf 7852564565) (lf 7852564565))) (node (node (lf 954846693886673028) (lf 12080930868) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532881048) (lf 12885426204) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810525) (lf 9371873840927309676616) (lf 1810525) (lf 1810525)) (node (lf 17114603713) (lf 8560118003799113007142) (lf 17114603713) (lf 17114603713))) (node (node (lf 10551960965571011592206) (lf 954875284275494988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 123155906297886) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 14161477688) (lf 16443580645) (lf 16443580645)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p38836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac2b6839ea2e7135c8b8c6fb09dd45be2c985430df643b28b6c71b075643528b5c6370ce63cf2850d0a107ad45a608d83d6a2cf054c0fa51658a9244328b1c0d103ed44060759100a2c323a43f181f4a2bf026c810487f89de21fc44288e9114e235447b88ef0e5e1d948aec6b90ead456e80e88d4a2b302440448024a2af1c6c85f51558b3a14ec2c290b0906723a4419515391aa1cca8a8d0db11a5222647a88890a25453e38f87210bcd21264258848a29b23ec43bc8cb10ed452e0ae86fb21753fde7fb855f03ed452603e81b2a28f0c2c1ec514582ba06ba8a1c0d11ce145061bb81cca27f1bf4399513d8a76161c2d9513b8ece43742d951398c6e19cc7ef4fff8b560f247ff44f782f213da89bc53f226b18dc39a51338c42192a898cff1004944be2868436a25b056c0fa50b58c06095a84ec1f5213a42d2895c5ab225516c629c85b0a2570eec7ff51298b0e16ba877c103046d1fb641f884711ea229c3f688a521de080283fc4df20fd449e2d7818b115208043fbc84b0fed44962c3853d0b5e06bc891c8a1224323643ec511f91ea42d288ec8e911ce1d72852d0a50401428685088f2a23716ac1e28ffea23316ac88bc3c5213544563a587490bcd444e021817d0036039a888c4e30e921baa887c5a90e9a0f243bc510d89be166427b510b89be13da884c3f909e5441e2fe8682a20b031c0fb510383ee4406063813ea1ff137c27950fd914e229287dc14b064543e60f081f4a1ef07d487ad0a90fad402680481aea1e7062c86840ab874e0f5a054c0a9001202aa878c7ed11ea20fc1eb50ef8a0616ca357c6af0d62179a876c15d2167135c85950eb8e821d6a874c6a10d4a179a873c5a121cd42d62d090b4a1cf16cc44e88f5216b1fb447990b4a16f164c85b50e591de229c3f481f4a1c7079c07d8210a17714dc26b90baa1c30f5486fc8a5114e211a85ed0bd10fd437644e90db91ea23ca86cc11903e5435e15e85e6a16f0eb485b50d58ece23cc47a883f07a9434e47488e6a1a3168c1d481e30401433e475888109dd433644f8ff8a197034403e8e1ca19321fc863c8e910b143163ad90c3a0263fe2440c8d91101430626b853109de407c7fc50bf8b421cec84f876711ce42f647488f6a17713bc0d790b990fe23a43eb50b78b421cec84f88e711d21fbc47b90b5840214443b350b389de220446c87e503e942c63ad85b32027404c47350af8ac21d6a856c6ed0eb51fd645387f4a15740540fa50a991d21f8a853c8a5114e2372852c3d521471fb4850c8f5107d427e39d875aa13b23d43f0509b832e3ffa84cc4130865425e0f38212a12b16641fc84f4a1270dbc2a181b2900b0214314c80511c21ea2313c6290c4e14b2035c2430c5201aa848c04301cd423e46e908d914e1f72845c0b901bd421e1229086a1131974843c0b9058103a6061857c81cb039400580e8a107091c84150858c161c3a841c14b069a410a840c7cf117e1ffa83fc59509ed41f61f2846107ed11ce2be8ff108e6039a83dc247068e1b9c19348539136214a83cc8090ff141de073847588ea12242be5075883a0092839c3e509d20fd2838c3a917c13fb61238feca0df151c296506d8bfa1922035c06b04d941ae32b8682a0d307b40f58024a0cf0ee41cd47b391c61eca832c8f511a51e3e3c7800684c708ec30b8262a0c707ac1cf47918f22001a830c6090d054146828830c881f0fa4243840ea0bf0f942fb84e907ed11c624184710af941763e5881f91c2207a3d3c7a70fbd416e033852ca0b30fa4207505780d614b282ac61b0c9540f6120804504a922ce120903c8d170904345480991c220123d0c61b0c911e563ca88088c47171c3d088b2893f0fac033849f0c46108a829c6590cb615f2828c80511c22062827c6e70e1d209612086e70c1a097400683269023238c408431382860c4a3ccc799104920ae40f88e1105541361f4804d0c1e102a825c7770f1541261f4804d0c1e1032823c23b04c51f460b4879d8f3a1f42822c65d0d092086471882090a3234442850438dce0ca2820c241009a183c12c47fd91a21ff281fc667018a0b0281ec60d0dce0ca4006825c915b1e5445685c68d170c8c192800d0b9a0972343c6870b961a2a81dc8f50fd940e630d8646a04f1b9c1a58712984b0db41b78ad497b701548134bd7818a15f23d2c6e70bfe1c323d1cbdb17ae18e461241b191b623743d187a510ba1f7421b850f036140de46d9035919621725edc63b0c6e2f6a328c6db0c9f19442e4864ea067169426f85450a5938ee13e82711c7540c633086b4a05f0e8c816c7510e9e179a815d007043240a60f38024a04f185413250258eea1e2a330c6610cbe15f2811c54f03a540862a781d4a03f227c80ec8e910fd406e440901991b21f9280bc58703e616c480ac7e3202723a444f5011889a119222cc4590941403e2d4852d0eda15f243cc7a510f140361bc817903a5402e71e8e470502392a804c7ed11ea1f521cec7670fea229c47e41d783c20e2a0e6c1d70a3a07321cdc39d0af60e6a803c19b03ca0862802c5ff0c8d400e1b383d4a0030c2c06881249fff07a41094ffd813e11227fdc1cf03a202641be4ff98b3a14c42c085b29fef160c2324ff58b063fce2ce85af8a7a16ba7f8c0b7017615f27f7c5df0b96012412e4fed82960c9a7f5c04301c1) (ReplayFast.packedGroup 6 0x16da18bc23f062d0c5611f8314863308fc18c42b9847a0ae21f9c3e507e50fd61f283f487ef0f941fb44938b3e124a277c4d709dd13ae26b84ea8b6b16742da47678b421d9a0ffc5a303fd08162d182048ecb16843b444978b421d9224ac59f092d12462cf8490849b167c24a423984720932446c8a711191f2645387c88f8b229c3e247e9914e1fa242fc8a710bd1e4e46887928f5b23443d6488f91c6223a3c8c8e30f21213e471884e8f9b238c3e647fb91c61fea435c8cb10d5205646588148f87232c3e147d391b21f4a44ac8d911ad218e4748862828b23a40a2486791d2219a445c8f5111520c647a8830907b20f44604893907a22f242ac83d10a91eee44d87ba8f5f226c3d74193917e064a41cc8bf107120b645f882c8f9f22fc3e7478f91c21e3a30cc8b50c31171e45785c6912322c42e3488f9156171a2b1c8970ac5223644c85629117224c2b14863912a158a289c88f0a251f4e44685128f932244289479f9116144a228c86308a1064e3e98192828b1f240a240078f3e001a3cbc797000d1e4e3c98006a4831c6c8cec74703c6467291fc61504cb08ec13245b18b3a16c2100c5a3040148f600d8328829b0d1c373814d064d44262a38599221148ee0cb82128ed716843b552058a9e481284bc5ab212d43ee12390faa0bf00dc82f50278c1a409a821c247208522ce1a588b2904b0d2c41244598b4e116212ec24104b9096e120825a880f0fa4203440d87d21032375c4e30dd50546272815084af090412b42598482096212ac24104a909b6121826c89f7137c27d44f589be13d227cc4df09f1116e1f6845a88130fa4204440b87d2102a211c3eb08450b0612282c08943169c25047798b521de2194c24706510cae123832a864f091c1934323848e0c8a192c2470649085e2d58216842316ac10842138b56084a10ac5ab0429444638f9110a1130914844503f848a40fa803c5ab200d48e60ca81ce843316ac10c523783fe157c24952358a7a16be2ce81b3224616ba919d1510e6548c62ea8648a3df057c8f740818c760202917c33f06823d82916c8330fdd48ae0e881d502e24562871c5ab21c51f6638387d8914b19cc45252278b2642c290fc59321f14796383922690b7479442d512991de21b6453886c8fb3135c2c987d8a19f221447750c7a18e219a858c1db03e9229634686c090bb180c32547dd8e76164c3ad47db8b3a42c23ecc75b02ca433a279c59d0b5e229445088a711b223743ec9206886b1674894408189be02042a18371243e144428681b30fb61f7446588a710ba237421a873707de1bb427940fb81f603fc01252298d56443a8b8c5430b2645c2903c54306e2020431d9206a44f164c8ef5225832e3ffa2d9c59d0b65485629d9214a4471d048aa5221a1ee06aa90fc4df0a860dc431d921d0e6a143c46d88dd1196229c42e87dd086a06ac1f7815309e948762a18371010218ec0d9908f0e69486e10f81d0a137169410f909aa4331c6c39d85930dfa485290bc71b0e76164c29a86fb242b1ccc46a88e791d2239c3ad521391aa1cba908c5a303160802907c58d02ba43e2906c63b237542d612090b4a417054c885506582a60742438c63b0e69218683288709097236442d47df8fbe10cc4258860a41322a487c87eb90961faa903d1e9036548160cb821b0136073a8b6c5a10e8e45b2901c73511a623ce47a85a111e61d9a411c8d1104548068538734a3ff161c3a391fd83c20ebc873d0e70a0614041ce51fb8436065c2d5856d020608423e0c07f0f8147e60928291024547de06e802489db135c27651f5832e086c8f9c5ab074e040c10b51f1a3820f628e5d1cb0fb147be38190baa3db16340ae90baa3d701fc09451e98a221cd28f3d0a910811f068de812710b623643e0518b8b22462a8f2c8d9118d42ce2c690b2a3c709041ac51e182ca07d28e9c35923a60d6a8efc16521651e6e003889b0f3547762c381db224f168c89351db831606ba8ecc4570af9475e03d81b2a3ab227c3f1c8e90fc607da8e9c04904b1474685487bea39f40d43ed51cd91ae472e46c91b4a36f16448db4885914e22123e3c84b0f8d472647a8870836b00ec06f41ab836a140c0d551178b4a087c88b51c7a1b6230a8e2c5610aa607d28e1c33903e947060d79121108546fe26b853502ca1c0c2c684eea213137c884509589be42528dec63b0a7e01fc8ddc413086d46e642483d8a1bf167489e90df2005232646588c8a36f03440fd51b590860f628d9c15303b207d28a2c5372289402e7be8297201546c645288a7108e0f628d7c30507b146b60ae81f4a14b168c85244f789be13da8d5c11903ed46a684f91a78e6646068c088e6a34b0ea40c583d5214643428d1d0d3108146862c9815b225a467e87a81aea33b0ebc1cec5a1073946162a19184a03306b42c880d10fb240640f9519b8a86164c26b815d0df613bc8ccd15b0e6543562d090d4a32f1cec8c8517189ae05748b85195a3260d6c384870b0bcd464e0bd81730049464637e9154a31f18dc21b518d83c244b28c5c0d103e546262bc848aa30f1aac3c6513b8b3a161439d913a90ff162c43f5185835e423c399518382ca163438190b2a30323a446a517f8fd2229c477487f8e761c6c26b85350df621fa8bec74122f71bf43ad5179a25e1cba1cec39d040145de2a481d0a2eb)) (q (ReplayFast.packedGroup 6 0x183412e52119a561c0c64d461f8a76187a804c18b20124842971c07d25c52cf62a985b28c3f14d42a18b3c8c3b187c30e852ca7574eac79b539fa73e16ca9e1c60904b94f0638d8a8ca77f1c0c2c492f0a77b0fc427653bba19e427a9dcc70314ed48ce39d92330ecd4ede38d8d30a76b1ccc85385b2a7671c6c58253b18a86225489087350a2206ba9d7c0f11c4d4eb633d8fe6a7573c8419b8efea75314d437d858b25e12d0638186fd16814e9e37d8c9ea74b469c8be4ea782d6032c3cd4e5983c2164c0fb4e279cb2389c08f8ea6a163161c85853818b0e4e0445353a382b622fa9d0c1e103ed4e7e479889ca03f407c8df50cd86e201ec0d54185a15243320c0c185001a0602458c0d111614e760ae88bea7371bec39953998b1a4e047fc53978df61d6a9cad0d30fdd4e4e00580a2a1b3062c0ed853702ba163485c84ef10fa221c81d87eb21b207fa9c8c0d101920fcc9c7c855000d4e3602280dea71702fc0124451915a11429c4c113094101c63118071000d4e1e32e9060a15705742c690aaa70b487c9c1d01508694e0644f90a9216142ae8558434a6ff1b9c38951d786e2475a9bec3ed0af94dee37d9154a6f3183438653778a5608629bac60926e7011412e537184ce0ab29b7c6570bcd4db6448885307e54dae3a6839ea6d3198c2f3530381e24c0c1265367857a0e829b2c0f102454d8e07881fea6c31884004826c90072154401535f8c0e102a9aec1e7021208429adc6370a7e1c6c2d0844d08261a4c248887510ee4cb447d8559092d4bfe349873b21b64bfc3b280eb074e085a9acc1db04014d5e211852ca6ab23943ab535381e24a3293ac589202249d4275535190da23f29a7d15b0e5d4d363a0888aa65b225442587d30e6a10dc0c3836326594d2e38381651dd54d263f0903b23924c1e98381fea68f1f8c43953458bfe40149a1c5d50e1d4d060379288a67f14d437d90b2a67b42c499dd0150b654ce687e85b2a66f1b943875335816a037a999c8950e654cc63a68778a65f0ffc27a532d80de0752995c08d0332073a994c89f24c742a48699262a64f166488684f50dda0fbc89e53258aba119a991c895109644f2990c5850b66227c43390d325ab19cc96a8462a63f1acc22c531d91de43f42da531b889a222a98cc51b0a56073a98bc52b03a14c5620990eca4e3160429883f124e14c4e10c9179820e0434012407f80fe18ec8bc531181320732987c09903a94c3624a811d0d8d4c2e35984a0a513212c44a9288a0b3183c82c47a586ae1e941b05309832e0752983c50f09254c161f78448a607157c0ff53018832134297fd0db23921cec34984970a1a125297ec68d0ef14bee32b8684a5f30fbc37690fea5ef42a40f952f58a4e128295ac0d125694bce1d38200a5e3466427752ef8d1a125a976c04708154bae8678756a5d312448a68496a5cf23d415a52e58d561de2971c18b01e206b4970d12125354b7e2889234a5bb02d407152db882603c496c929aa17342e427752d9909610da96bc84b08654b562ae8756a5a70fbc0a984f4a533150437684fb07de10e494c8432a5a3143c0d952cf81d60862966c467259721ac3f352c980b6028a963c73b256f1c6c95b52c581e22362961c01502f94b0643b87f2a57f120407152bd8e76125a95dc36b035e4ae62888732a56f1a4c24b52b58b2242a443381f32567157c23252b18086037a957d1bf0e064662956c55d092d4aae15d83a0a55323dc869924aa54f150c1b59218a54b1cec951c71b092d4a860f48218a53f006c0be529d8baa1c3294dc7f110ea236294cc50f0e5606ca94bc50f08654a563a392938e361d9a905c6ed24151276330849d08b54a461f8927ca51f1c6c89d528d8826124a945c8f501454a2637d92878c6e45e2942c6050d054a0e22a857ca503062c0ed81fea4ff40ec44e85b2a4fb160437d927b9ff2407c27552798b0e16cc0ed889d207607fa93bd0dd0b6549d64358882a4e716043819258a4e313b480e889f0b6549be24886c110f321e446650c78862431c2315261a4c21de28c7c413231d49b60cd8024a4d71c6c934c73b0ecd499e2bc84a0a4cb0f243c45263a38a1d6a930c68d0929497e475875aa2a7182c2054717a2b613aa388c7170b9a1c4285dc5370df6162c27790bb203a14448a9525d8abe124a92dc5810df649662d9901f09dd495e0cd8150a4ab43242195253874e0862928d04d06c1405e2c8815d228a0fc480b524f8f362242926c601081547a689088950a8647a48a2524b8b2643aa924c54302ba45c485cd0b90359491e05c80e6a27b44f439752458c6e10e2921c895224a44b41f786ed09f548de3c787caa457198c1605215809a183c12e51dfa14e16da89ec50d086144b631b8736a24b212c44a86370862143439a50ed889a1242862d0a91155430631682b4a0fb118c2ae875ca057012c2055017a17213b2806c46d0af938ee349849097b7054c88648f5807a010427a48e980c214b2471c15309f1238602484f891b3167c91b48d78a9248aa468c5852429232e2c691de9183161486248bf8b3a449245ec58d21d91fb62ce87ec836315040d848b58b5640aa458c59d202d22be2c090c09157164c89648a78b3a44f244dc5f320f9226613d8e3a862708fc189489785062f6a3b4c5492019080e2d1820284c308ec13045b78b3a) (q (ReplayFast.packedGroup 6 0x2e0aa31c0d7019e2a02a30c2d51ea1517e3ce8380a8bb06c41c0527f823649fc0ff545b9fe24ac2a2bc1e11195511604a9431811a00929fdc2831e914f7e29d8639240348042d9519fa70646327ded1d102493d7e29e919e9eb3006c0c14edb9fe250a406f4ec39db63d647af833f1d853d6619e833b1dc13b6e7de8edb06823d629c7c60904ad4c860218182a617003c008914e83f7164406b81f883e307c42aa81fa83630dec1ba81b115c14b7e12685510b6506c60d893dea52f160c2d9466f878603ea0d8c3750cde06c4535519b821e042401248a5808e4b720d8c1b1288a10d444f88672152161c1ef88a50f3a0dd41b18be1252e3254068930b09ce161c21a889f114225f44c09297192a466c0a988a90f8e225496f856d193e4c84649807d286248d4075818704214c8621a88a12242225429e854709f21bb439b8733244618b42888c8f036644ac037941ca3370344854919b25694a5e21a88a12242212c44a85870a7a166494b92df02a651340d5851100fa1ccc64986ed22114a5e29e83ef07f2324c03e929724694b7e29e84f509f6151c3768c930e6601f496f519ba24251340f993b1035606240c681df0bde01dc03e919a9fef227c43390a90b0e3fda985c3ef1fed466e9c783f4a25b012427d51258092013427a50958ba2003c2f1817d0e1e442a337c66f114a1e741ba898312fe2f841e1919a8cdf06c4a22853d114a1e74273837506c625f44c0898312fe2f845b48ca1044210d438d889d113e228486d8867112a448439987350dda17b4a12851d030e22fc0a9910d09f2325464f873b22761bbc24b83a70c2603ec33783fd192522960d894450a761e741bd837506c60f6ca2b8ae1212a324c31b91350b6e1c6438d88a11146328444a91252762232489683ef02a6327c37684fb0ad616643bc88a5192942561ba81fd06f62b849fd94570362511429d879d06c609bc84a8c950b0649fc98550958a8e42540a988bf16d14c2e2a381fd27f61adc29d85830b6648d44509121289a054c985910b09ea1bb41f79321193d4c2e01581fd27f615a45b4878303b605540ff80eb28b603c464b84192615516e0298425130225f45358085095e1ea464b80f30f1d44d629d91df2269516633a86771995515e1ef81b1288a14ec1ba8c9d0efa327c65085850e7616cc44f90a921a62da40ed81f70eba51561698f14a8a716142d95451848e09141cd8984a39f150c31b807d0366473c21c544d8a8606ba0d8c36306ea0dec3ce877f0f0206c2a1fc58f287d512e2ae849083632b8464f8c9d19421c6c0d88c97258e513447c858f2895513e25b8c928363150c2a28595096612ac5358c9300fa18dc89b81b111b6054c81a84f507de10e2a26c71b258e50fc47c944b992a225425b9137192550fe39d86730a8a165422692c711ee219c869846325f21d5a9a8c44d0d26119c9a88496a87b15142ca943d0dce3fb4a1f54498dce511e302870ea87743fca1d910aa88b0dd464d54438b3213eaa20c1e9046150fe387860b09e950f688590ff029650ee025817ca87315ac2b683a0a86f18dc798519b8442466aa1ac4c7209950ce39d91518e66454424b519ba33603eaa18c0d1024550be26984d1285b151c84a542b8cb6116a401c80304714fc62e98646a3370efc08193f1042a466c28e856d2853010c02384f481f7505407d542784ce0bba07dc0fb2053505410b8215033a40a28cdd41527e2040c0ce8215027e079c049802481fb03f408080249d4f024c04580248f3b1e748cd8375193d1e763ce942723360dd41b190bb02ba2da23cec37523363262337c5850a7a167491a81af005610ac03a842f1112155c26e846508c619bc448879d1d4d509e1ba919b06f62b82a12c22127e1508e3a3939ea8430eec0f4839ea83f07a410a541d8a3a14a42245417914210d2a05c18b27394f7e1ba8b68a337502c1bd919b0c3e505c9ef87030b02057c277901d11aa221c3d392baa837003419353df86f64f7c55a54199e423ae419a8efea82f4f7c5c3522da45a0e2aa0ac1e50336084aa09c707115d49662c09258a4af079492b541187760852a07c19b2255503639991810ec1502e9ef919b17114fe62c68d9ea72303349c853dfa7be0dec1ba83df27f21c445a08f36a81318f404294078f5e22eaa02c89f0869467e0ad8587233e4632a01c49b09a15006226824ca3370f7c8cd52af8a6a4aba9ffc53523054ff60f58326a7f7062c5f053f982b63ae29fbc15d1d714fce3748326a4db06749364e3b889a104c71d53a9820608528cdd3f323360dec9d48afd06c61c0c2c681650a6a1dfc9d992f0964f14d429f8b26a7e74ea41bd8ab4a7534fcc8cd83630efe2e1c0af93a927eb1c6c5c753a9a7522e329f9d19b02b64f7c75c53f1877e4fbe0818216a7db0efc10b53eb8df646629f4cce10c6e33129f2c67327c94f9e068859103ed4f963a0875ca3370dd464c877f06f60dd41b18b6915c2327c650871b233546668cc84eaa7c7176c34253e188b615f29efc37b06ea06029eec6fd24454f6e2c293a4a7b3223447752e388264b8a9ebc2c105ce4f563a58778a7a719ec3ae53d18e3634f29d2c6fd27494f2e9e593d327a23e2a9e9c2c3059e39fa9e8c2c91d094f2e7aa93cb1ea14f3e16182d11f294f361658faca7970b1473a53c9828e067a9e3c049278b) (ReplayFast.packedGroup 6 0x16fc7915581a3460f62abfc2ff07b155f61d690a50ac24352abdc5530eb94c962df8f328aa7154c99251ef8b1247baabcc6fd2aef19cc3ac55758b7e3c52ab9d03b21b6080c2b09292aae319dc33d8d56aadf150c1b78734aadb0ea4a90556b889a104ca9a55698e36341265bd5690dfa1bec65b556999761c0c6b755679faa3e541c38fbeaacb0b042e5825c9c7b0fac270852c96bb2d7431d8e3ca47315240b89238a0db41b42fe8684aac70a9c21f804eaac30c6c0a8555f8a3614ac7fd4151832a0542aaec5150a46074298bc51b262d556e0cc806caab31b549ba82b4aaaf1b4c17a55559f523ec4a85c4e91da553d604d950b29e954a61d49528aaa70f1c8c39330aaa3153c0e781d1013e0df2aa7cc5d060a2a1aaa6c4c30f09252e4a5894d0049552e4a28943004955260bc95468e631cc42808736a17f1c6c2c786fd217d1c5e2c485350c6e0fc438b8736a69b078c9a654fb8a6a53eaaa3c379262155161b083570dce0caaaa1c10b08b1257e4ad895f004955062d18a7b15062a2454593e50e82078c22693d8aa7f0ea453d553d8332023c0e751998a7e16241f88703233154ee04f8379039954e61e2941eaa6f1c6c1d690beaa6b1c6c3a3869325d154ce38f8326aa6319cc31b844d082649ba9dfc6fd23514bf62a1815f277d1246209844d09ae16241f8843110ae472444584910e724bf2a97c3ab171d54b62c786fb07e243ac86784eaa06f442ca7286ed07de1cdc81b8430a77b16249de552b8bb2090c12285df0d6a0bc256cc6390c6e2b62a94c3ab180950ce38d9432aa4f163c9f253d7817e4f5a8ebc54323ad4a4629c9290a4e714ec93948c18e0e2302a3ac03d28e9527e32e949ea9430cfca5053cd85864f3293ec53124f9051626e8144a16f076c85b546d832e51b20dbc05d036d523605c948c964f150c593489b8066226a43fc5a110fd546e0cb951aa9cb1514a7253c786aa4f1aa92c74707564a4a888c31d2221452e2c9914aaa4714d43ec539982ca4e62873c73b075a439aa90d0f10405547e2d888a32a3b2324364551b843a44aa837c4df20dd54662098490893b40ec2d1874121a2078c284888a818315f4060849ca3531c6c8d447d9a3ca15843ec551783d20842a8ac21b032e07548719158aa27113494655119f960ccc7f3550f87720f82a86d507140a19dc50c550b8bae173c32684c70c91542604c864aaa0f19ec33a8a02aa0b23dc8698756aa070e9c1f055018a8a165487f54ff87d217842e7854909ea43fc0bc870ea9fb433c3ac54fb8df6539a764cec31dce0cbc76454f981d653de037813ea9e318dc49748999c6a53c444c8f4f050e390aa7ac3e907d6153c2244767875e1d9ca79c51104013ff61c9857c9d27153c1f483eb0c8a3ff273ece831d260b1c73e54f19c6a392c7ab82751ef953be2c091d51ff153b650389fd07e22842a75c2d11f4153a61b7944c90b746ec42d86c8a9cf162c97584eea9cb165427a48bd8a6e22f232fc61b0cbe179a3b0c3030d891d663ac85530ec11b1633a86c4a9c714ec92d54e18d9e1e0aa6fd4d329be1a1ca6984812995537e36c94d29bbb37dc6ee8deca6e30ee4844440f808e181c2074e1981164dc2351c6a70d46179a704c479209937166e28e1909d23822a6ecc550c7633daa6dcc690df631ba44bc349073d08ee11d8896a9b3017c05054d78272037aa6ac245058217740124ddd85863772a69ce151bee0b446ee5471808a51c26fccdf90471534630194cf808a0962a66c1370469532630194c8a99736dc6ee82cf1bed53261548ddf807e0962151c2a31bbd38061e794ba9bf31ebc40046858ba61a126f9c6210daa41b26f1c447014937866f18df31bc20a046fc4de7838208ca6f1cde71bc609f47004de784f20a4c6f354c78c4209b2a62c05f00b60bcaa61c1e122dd377e3108dd980be09b26ebcdd91bbe375c1448de69bbf09f41388dde9bb337646fc82771bc1530608c80530105145e2b2851706920d2c88554bf822e08c283cd079296152f61d683ab17e552ee2d485a50f0d47f62c9874123f952e602a94aaa96f1af4a5ac6130c7952ce08b80e0a963015ca5554af80ae0982a56c80904c152ae30b8264a95302d408a523f80ae48faa53c1db0b0e07caa52d1d50b69528e02d8114a9430cec7b941b7836e4f22a4fc6090d115276826840b00820ad29d4c3bf2751526e2a6822b03a14ea611093a89ecb089c1f04f5d9eca0cec1988f5c9ecb3d9419a8fbaa933128409984d4a92f052405e8024a92b14e4a2954938a7e18dc99154918a9202440bb81cea91f161c87085b29e873a147aa82d51f593cfe32e86090d093c6e7a18f1b0d7e3cfaa46c04501cd522e4a88637128d454638d9150a91303c43e05487825a0bbaa42c4250c8d4fee007801d01bd2d765d4863916b938f65b1863716b938de6268637188d38d671b828904fa0a5471a4e379c6e0a3c13b8e3c9c6f4fec71b54839f263db41618faaa9033db474d82cf1f5551861b0814b06550b2ea4094611cfe0b2c73a5461859a5182a40ce9d1ede0b247ca547f801200540bf547d9336267c8a7547b84ee09f47aa5479803e0044073547783de15f2a3ac1bf01414c2e304930b04b151ce01f94718c120962a37c7c7115151b610e8212a8d7310c31c8c9ca8d3034409454678c1a095aa32ca3b01a6)))) (q (q (ReplayFast.packedGroup 6 0x232e29a8703119546665d58b7917920d9c8cc95930e362f343bd8bd0ad9f034496693e6ad9b43dca744ab3879e2acc1b7837f1e5547be8f78ab4ad8f14d48f7870311962af2b61d6c32d8e3262b65c71b075a1cec86a56c7ad8e5b0c1b386fd266634acb648d2d2d160c2c2628a84ad931dec69856c7ad8634bab62c1532aa15b0eb5b86fb2d831c4479b56b7ad6e327c29a8b8d1197076c46556bf8e72592ab5cc711079e5ae4697837f2d7a570c79556bd86ce3262b5cc711079e5ae437d837f1e565aee1b3836f15c15ae638883cf06fe5ad479596b78e064e9ab5ac36f16055ace1d483d4ad630ea480156af8d964cc2b56c6d326615aae1e7853b0b5a1bf439983d50f0e1b4c38c83a726615aa61b4934cad4f34bc6908a852d0e33b2b52c3a9191d5a8e339853f0c6e5a8a467c7c7119d5a8ea7b93e4abff18dcaff56a186c64292b4fcd29151a33d4b438d3cad3b0fc4b4c48838b120fc431b8882ad371a341e38778ad3314d42c484ea883b066420e569786da3172441c53f11055a5638c9552a6670eb438d957d07aa140c9998842ad27163c9e956918a7e16241f884eb0e5610c2b47c36703c60ea4b21968d8a064292b21c3a903c60d9c80190a52d0a210a901c71b03c60ebc3a39203252623dc47c8833112a1cbc199838aab030d9c8b6513d8cee39c2430c8610e65220e2758883203a40d446a913ca69b18e4398489181e211341d6968911f623f443b87f50926143c1024691875243ac8d183d488b7199c22d468f86ce0c2cac044db8ce611342c785a303c61d04875934d11ca23bc47584fd0a0a141c26d84dd2392590c43688950e5e124c348868f08c6119c31980f301ea2244019879aad170d9cac05689875a49aab43c0f1089a163c2d181e307521d0410196630fde14244315685912a4ae2ac6c3a92b195a0e1f78430ad0318dc79e50c78826431a456c68d266118c631888acacff1beca82567d918a1b22234d65b08d159ee2269352a9ef104c22688e511de4724436885f0926119c8dd80eb018e53da97ec2ff25f958e62a2907e99af58e466b8cdea5fb19ec97e83d8a0eb0fac83a56798cd61d62b16c6fd2c5959de1b58c90aceb1514a14960cace71c6cabe56718c6e32c2b37c7b30f554be644a884b0e6e4be4218566d80fa4b86078841325c2424ab35c7c3024d561639c9584ab1f563c46a5581ab0255e2b34c87310f6434c3fb917b0ac207fab33c6372b39598e2d19662accb14144315663889a03c496081ff0a0a218c3f756618b7e3872b2fc1530dda41fab2ed1cf211e596e1f796598dda5402847c54300fa18dc0d9908f0e61595e2648784acab17f432355bf8b1e56fab29c3ad1a6d594611d80551009593e1d48ceeac9b4bf41ea564ba30e1de2b24cfed0745591e3cd880cac8b163cac854ada95a1ea2b21c44d2392222c28290ecac8317442f1870ea68717249a1563f86de4692b1ecf611f720cd4771563b8b9e1784387563999ae1c0c6d156378c4e09b2b1ac5cf0bae1922342c5c90d0958ce2eb85e10e4638f2b18c5d10bb2191ab17c5cf0bae191ab16c6fb19b158ae2e885d90486090432382aea5e314d49785629888210fc15a9059809a4162b13c409080e41340208601056958961b58c9ea4071c6c3a383af2405588e17e8f18ac43172c2e98648ac3f012412d561d80924f0aa30d46106b1586e2e585cd0ea558660a58328ac2f193c7945615a78e584e8269500ac231b8c38785c90e45583e92693452a0158362a2907f22a65392b05c44111ea102a837c6770606034c744441d883a41bab04c65d0581581e67783af1a6d581627d9603856a0ab43109004ac032bf41b88c5a86130c2431c86c8abff18e4639551daa3a23b2afec3e1077a1e0aafdc6b70c7238da926c43f249957e60a58345064d57de0a5839ea2e714d48b955f58c12096aaf9c5fd0d0a191aaf8c6e50ea557be13382b0abdb172c2ed870ea7c74f8ca23518583160dac38d9184abd72a341d78a7aabd3016c05055058e765412af3c5cb0bb61c32af2c2fd1f6957569f195d4abc7062c9b1535586062a1a9a6c741269a4d52a82d50524d5578613482f6abbf16a481f80b90afa1d2c16055dd8c0a181c27d55db8a361de29f1c5cd27c54d362d1934cab6b1bf4ada55d98172038aaebc60d04b55756302870c8633050c18c55978e36565aae9c4132581574647785071119573e05f82f6ab9b0444012521da43a3212ae5c53b0b061c0c93d55c99a2201f454555c799ce01f453d55c5a02643aaae1c6fb0dfa3262ae0c831071956fe3a093d2ab7b0a4c14b8126ab770ebc94a55b986ea0f82adbc67b01a6119aadac53b0b66228444a9121257556ce4e089c500494c069808448a4f70fc493d55b18c1a1c3a20cc4a1083213529ead2fb27aa1a025ebc5a90e9a2f5c1d055af80fa4a62ad6c67b0eb156ae33d8f44a3df0dac8f74cd78df61bf466b55a984820d5aad3c62d056556961288360ab472c041b58c9cab43476c8918ff2ab3f23d40e7559d8dfa55e4acdd1810e61566637d8716ab2f062c8ce55958c6e4cb2ac9c7030e2d54a61d48cf4a97b52f4a948c14ab230f5485288410ac2563e869917aa5fb468c3ac51efa5fa14448f7558d8b1e4f94ac5d1a307ad562639c8778ab0f16fc79652c1889a03c40ff92c1092556163578778ab07) (q (ReplayFast.packedGroup 6 0x168c0ed8dcd0eee1d045c98b978a7616cc44e889f2152434c37981f697271a3c0658c9a8eef118c0658c8e8de7163c445845f0eb91a3e0658c9f0b1e118c26284b30ef6032c34783a91e5a1ddc79a8c97193a324c33993e52b1a1af429f94f68d1f11746558ca30ce618dc79995f31e61032e34783cf0f0e2e4c347836708c6010406586f317a245b45cd40cb879e1e14258836701965b2cb4f4b938d1e0f3cb2b87868de70d9c37e96cb2d1e2e72347c4630d1e2e5c3478b9308c6076c2c886f31a6a14ec2d990df113e0ea4854916315291bce2c88367079e1bf48f783a72c9e14ec2d986f323211a3e5c984630ef6400c5c686fd2d1e2e643478a3ca00701043bd8b9306ce118c0ed8591200659146ab8b6f1529400e3bd94189727118c5c99003172f2e5c5e4853b0b0616cc45488492d622e6a5cbc367079e163c37e91ef2d1e0e9c5cb853b0b664554379c8a10e7222543798732a0072e4c23190031a6a437cad6c3a919e5421627a90852215400e1e78b9308c61e341b385910dfa47bc1d3964f0a7616cc8c888a10e722254399871925c92e4e1b38463008215142ca877b09661314ad68b9317562e6c5e683a90e8a210c8014b9386ce1bf4b478b992cce2e4aad6c46300820d9c0ed8591283256b4b22c3a913ef5a344fb55ad9aae353480b8d44a833118c22e86fd2d1e3cdc9f18f33233319cc678446388c646642c794192c8a594cad6565f8cf6034c2a99692aca7163cb215645ac8a5064231919900820f3c3c2954d09620e745bd8a3911222dc21cec58f0b46076cb29871b075a1cecb44839d11ee1424854959d10c6596e22f81f6aca7076c53c8cc51566334ab22d41908c646642c783cf2cae56b4b21c1db1936439c65055ad96ea14ec2d9889d21b65a245bd5419a832118c5b4559d90ce434c83e965b0eb1506623191990b1e01040ed9419193614ec2d9889f2152566606b81f6aabf0f3c3c6541983b6163c2a2877b28321bb483f950102a60fbc0fa87e70fd621ac478907d0ce6327283ec58f20f950663bd81db0b1e506464e8a6b0ce603443ac9551a2fe07daa0cc58f0966131464e8c9719264efe339853f0c6e53dc3ac52f9919223b280bc4130c6e405a231c463079e4be49a4c5ad0f0d4be68cc91ef08c6163c37e95372ca60f3cb2b8a8d0dfa0d9c97e50178a7e16542a292f9202d118e8cc86fd06ce163c1e784630b5a14ec3f1c5b311422254b4a873288c7466437e83670b1e0f3c2318b8903b64cccaa98aff0a3614ac3f187eb11e256b2982c0eb05e91f8e0fb81f501a2054c7fd8a8688c746641b3877b08c62e2cb45959d061618dc51d84c51701118e020877b0a8a46648f783a706ce163c0ed93330fc6131425584632aa22a2469289f981a203c4226934903ed118e1b393330b1e27e433995792d165674185830711ca23bc3168a27150629748e4886d089a027c876846308224c124fcc1db1512349406880f103ee27e4a0047e38ef61bf41b3858f079e4efc34693310e32554468794190a7e2a2439980d10fc62352aa8c3672d161af4ace54198e32343c580853f2abe1ccc0a9916111a94efe9df86b31e694efe3bd86fd06ce4efc2c788d510e61cc4a0c86730c6e342487684ff0a1a5032a0ccd0f262a34929dfc5450b1e117485481f502a6539483f904d0c161c3c3739418a3df1bf41b3964523de0f529a3c3cf2aa54cce0ed818b0a8646828f7c8430a065a128cccc9f2332160c29d85b3113e42a42d683cf171a076c86f938103ee0eb40a9815b01a234f45818a8b2abe554a8cccc9f06ce010469a85450b2a2e340ed859101961dec69c8b6f151613142598d111a4e14fc31b87450826405e81b87e522cd2dbe2c880d1061607dc8f383d8819716440ed83cf0f0a595caa684b1019614fc4fb83ad1562366c559c0d1268e59ea4fcc7eb10f527de0ed854506ce400c85288411086144485488950e66597c0fa40cb86ce27e44fb80cb1b0d1d1631b853f112a4be428691368197032c28196728de71c64b2540418de601043888c990e031bf479b46f3808234ba0b0c3a72c95010638880410df63cda020c041193e14d4381964311962e6a020c0410b5a14ec2c185b3113a228486d889502c21bccb4496bd19320f3c37e87332d2a34c2379cd2f02c301042c1853b0b66227c80e85ad079e5adc8b9929102a65ae43c3816119265544295955282c30f3c2d6878d0b0614ec2d988a91092228444a83672d55010602081611931101e03a924e82c35b0c020816106ce5b2c69596c906ce34b4b338d0a82c3010469740cb8b22076c1b3871b075a4cccb39900321aa1bcc380818f032220fc42088430e8a436c85488950ed607d40fb87350c2605840654041ad861c4402081810a6a101c37d8ec115661f6485b815d15d62bc4571877b11062bb2559c4070df647bc55944078a6a4664b638cc315de0dbc0c59016808314d4b6180410df6101c3ec90b7193632843bd8c9311063272203c71100821becb61845d277e2dbc5ba83f11e765a64203860110fa3d0486d86372d122ddc3bd8b7aa77f162429a8367277e2e245c7877b2b272e04acc8b8a80835b0c8cc88cb19b6330c0208cdf274e220a020c8cb03b64e9c02040cb8196493a020ccc307e21534388845d1e765a643bd840910fa338c020804b20760eb40e781870401) (ReplayFast.packedGroup 6 0x16540a99675202d4ae63579330a3b3476c87a9226a02f035c73747558b26076c2d190a507aa142441f8841108642a4869959d112a07dc4fb87550de52e5e0ed85930ef612cc2628afb15ee405c5804041972e327c5cb91d900825a2447e90fd1936118e29d945280832e5c2318041079e362464a51ef8b1645ca8ecc463172e476466e85852c862dea8efc1db03ee440688081fea3b3118c0208b9723b233325cbc463079e2e5c3c34d7b8c761cc25cbc3cf08c636245cb84631af647661e78d89897a1e126bdc46300820d9cb658d1e954f2a9c6bd868f1b11432637d858b082614fc8ec873106c607440ea815300de45cc8648436a3b3162c29f88d511b6407481a91732376054c03781ce9aef23ac44a96a89947162c8754c79994635dc31d8c78994718e431b8c7088c7118c6518c9ea33b0dbc8044ca388c6328c8ce91d9191e1d0464d95c322a94766b528c8f03c658fc5708c9b0a9214ec2c294530fda227444f96b3207642a41b1916116d146d60a99380a33b328c23180412d4a32543bd84bf094a323c0f18c9d14d6325c8b1c30b01e254828b0c1db040207d489ac18720c9400e83491d89947328c1e38f2c99471d342318041079e328c89a86ed192a570c4c1897f0b32554c28d871f0e4243fc1ff86af0bce400c3c651359946118c1e78c9b0a761614a299553113e228438c90a9112a1ccc1b1836f15c2455498b856102a607d45b44ca38e9a118c2d4804119461bb464a95c3096e165c26f85452a0244343bd8c93094a0fbc2358153193a14fc31b8c970afa104c0ec843116d221642c99160a1d311ac834857ca12b008484a4d5587fe5402651c3a708c60104651853f192a1dec64e86371aaa0d8c1b783d115c2153425f8a6b094a325c20980f110f21a34998852b0e320754397806f2cd6236a6aac77b193a1cdc46f8849097e451c5354ca388c60104a278c948fc70c2c07883d9107e210c81d889513ee07fa231c4630fc6328c89a8d3499471f8c65190e90dda0ea42318d55008235243818d5317364e040a9815b221a152458850e999461f8cb478cf29a474b5c4504ca38fc6118c1b3804119461bb43818d2321d234d289ad0df171943a63a683cf1a3a27244e68d2f2aa6166428d87190e3e1c8487f913507fe34e487490a38bce400e33e8f2b88aa3c7615e86689a471c0c3768d1d1a5e44246884ca399461c6469183670a76477c3994d238fc6118c69a4ca388c64d1a3f1c46306ce0f3c37e8b712d1e0e9c3f18bbb194633ba5ddc719177633ba651d6bf22a92ea639c91548fc7118c1e787e30d6e1e323f1c04106ce118c37e968f17521f8c29f93470e321ccc46988d511ba472486990fd28a634cc65184c1094e2a1c9a98d22994715742a8917a8fc701041b384630dfa5a3c5d483cf0fc6554c38c84b91a662eee2c287768fc71f8c6864ba999d20f3c68c87e38a7616143f147778a764ed2231c4630eee2eec2a68ba9096e12fc2cb8f1d06ce344431b8ca31086225469787030e613c761b38d110e8a210c651c367228e2a2a43cc6c710f212525ddc77708c60d9c1e78ba917761c441bf8f2b0e0634ba5ddc4b706ce12fc6888a8b1606062cb2e4ba988c62e5e0208d1c8eef118c3bd8d388d1f062cb36446380821bf4b4784630d1e33a425b86b71e6e4d0c8028f310c6e339a347c77b19e1118e37e804108c61ddc3888b9717521a3c51d4b97897e2e0a3bbc46300821ddc5d48b970b2a15141b38b8110c228ea5d4c77b17152e5e25b8b829727062c5d98ba9148a129403e92e117752dc637e836707aa210c44a89f72b22155485249f78a064ae23bbc4bf08c601045c146c586021b12231c6fd0082118cb60468f86163c72231c59303b60d9c4fb836703b6164c231877b079e1a3c5b88777096e12ac68a8d1b01e20c2c1ec883f108240ec85481ff03ea061cb62477783b60d9c2c98463074e2dc43bd85950a8a1ddc2528d071a3621863a2830b2369126624c852c8eef076c1b387770a0614fc6878d09061603c41ec90a303fd1dde37e83670eee0c2c1ec883f108640ec8e488950e8a1ccc68485110a1a4b123bbc5930dfa0d9c6878d2501e2104c3bb868d26621c6439988d311aa472486984930aba45ea3bbc0f10dfa0d9c3bb84950a2221825b8c59306ce2ddc5b884b715012dde2528a8096e31dec536ca8914fe405c541468f86ce076c999859308c61dec2ca85450d1e2be458084b706162bdc1ec874510851dde078966909291a3e5168a31096e12945159017145d118e3bd84bf073b13142598d071a2a405c68d40cb96622c9480b8b2e80831a3c0658463008232b467183a90e361d1c8ce92930a0623f487e839d252e336a1cec4630196010465683a90d1e338c3a3929311ee42a40f183cf2cae29dc9f38b7880831a3c1e787870d1e032c2318041079e595c3c2954d09620e745b88a392d0e2daa347c0cb193e032c2c7868f0eee2dd429d85b3113e434cadf80cb19461dde347858f0196168c0ed87771b9a1d045cb8c9a8d1f1a3c06584630ef629b451c8b6b16ee0c2cac64a6d88c601043bd868f019629b41d4849d07ae29ac1858c9c893b076c2c7883f10821274854965b2b3929b65368cab06163c52347c0cb193e1a3c065858f17262dd429d85b3113e434cadf80cb1726328e2318b6a97330dbc8ed4b938b1e))) (q (ReplayFast.packedGroup 6 0x54c3e081cd14da0394a3189af119a39c2536c4c52a8e04e432789af18f2346c33a8f3c935f19ec06b8e708f830de43e084c5135e0394a318e72935f5754799867b119b19d468d47c18c9e1f047a08c790d0e56aa3e0c64f2baa3ccc79886518cf631e2027c04f170e013c065854d00820f3c46684b7097e129425e87850e9a34b46858a851a420c2c29f8637082603c443c87c1078e1a3462d877906f214ac98b81d502a601bc91391bb206a1f9a027c0410196153470083cf09be16540bc8b97097a12dc3c294ff29ca1d34200846b0afa013c0f581ed02f219440e881992a9519461bc8650809f07ac0f6817929ca11e423d84010a9a165488584b7097a129425f81fd0b2629b46a581d10332013cad98115134e58c44d7863701e23aaa6a5c351177f3ccc73782d51dfd29b60ec817929ca11ec25b84bd094a12fc2ca854d14da243c1b1804f03320742466cb972d922e5c1e787850196345c0ed8d2d15ae2a1433985930a9a168c26284b31a16348429f8637089a104ca7b926f0eba1a341e3855926621c64aca88c711992e5e0658041065a06841c281790b2a1534a72910b0c16582c0e6923920f62dda5c9cf211c623ae477f8f31028600ac2f8828f02d2420411c46518ca22d747984b779e4238c475c8313028600ac3e5c7d1104d032e06587cb06de5b2a3e5c0cb0f9612f43474b3785fe0f5a498c1db0b2607dc8b482028f9701040658b772d1223f43fa88f70e760eb41968b370f9624c42588ab7143e224455c493181961d8c1e796568f97434c85485a303b6164c0fb92270402080c3ae80af006214240c7819110c605a41f3845f0f9624c43c74b778b161beca9b4b3781961a3e3b18b248197032c25e80cb079e1e1459b84b70d1e2ad45c584bf170e1bec51d818b06de423c5c04b378d1e076c5bb8b3706de46948b78cec966f2ddc34784bf166e2bf45138af30df60c2c1d4958b24952cde2c981db14622cfc37d84a5166d2dde0ed868f096e2ddc1b7818b22de12fc6968d0b150a01f418591cb21252dde34784bf0b2612dc59384a515fa2c045138af715f61bec1858637082603c44698879115b0f1c38c88ac9547033c0fb468f95461a3c0c5836f097e12dc22e8b93147659745c0468f95460dbc2a184a5097e151425b859323b2054c83f86ed03b6062c1b78a6d0d1e59743f18d088d1f343c3478d2495472ad425284bf096e076c2c98aa31602289c57d8af316df0c2c078956c966f2cdc5878ab381e20ea4553d0eb272a080a551c4a5097e1d34580892d1252289c57b8afb061614fc31b80f1082621e41e3868d26621c6446986ed2a02355423584791e3a453a469c72f11a623548e490d3092615743ad404f83da41a48c9840111ea013a065c3cf01962a8c59a8785079e595c25884c3154d2a8e0658aa3160a2e3c1b7818b229634c2551cb6f019601041e796570962130c5598aa314922efc3478bac9547150c1b785950a8a07f48ec815320fe5394b0696750e16582c004800b022a2a8c8658a8c95472a8c9d78d7e9567163c55f8a3516762cb40ed8ab296df032c592c3cf0f09127633a8758819712740658b82893b1dec24e80cb164a2dbc1b78b8714761bec97e4b6f8196127459284c506de564c5c34b2fa8520382592c36f171619ccace8b0b90822c1e18083d893b30ff447a9429009f4494027449d956a032e0ed80cb093a27648b78d1693b3127457c4755a1e2080224ec77b093a0dbc0ed875513b2289c56bc6730b2603440fb8a938fce1fac43588f12af527663aa8673093a0dbc0658afd0df61d6447788852d320fc42628af68eab12741b78b00893b032c24e877b03b645bc3aa8d2d16de2a123aac1db22de34b43398755119b1314685863706021b223aac18b0b26230c46288cd207642a4846909300de477a24ec77b09391c5e0b4905d062d12760ed92e10196164c5808673093a1d5458586fb0e2e14d43ac940d160e239447788eb0a2240ec3f4889523be1cdc04e863915ad1d56b5991a327c9127658086730196164c57e85350df659343ac940d074e239438c850d23924cc4359868d21da2bea065c49d01960dbc57c439da45a4342065c49d0ef6032c2a2854323b2054c3bd818b03b641fc2c9839d0eaa12ac3768d1b15021f8c68a47558b2a151427a83ef099e2ddc68d91cf1a0d032e2ca85450b26076c59880cb145a0c2c1ec8841108642a43a29227164a054c255907f165e1bb43f140cb89661314065449d8ef62e5c3aa836f093a12ac58086732b3a1efc57d8a2701e2400224ec75506de2e5c3bd89d91526352c24e83d7144e0c2c5804d4b94522c3c18592d695270f1c79c49d986de0f4457b92c516011d565cb877b0b2a15142c981db00821d541d383a92666062c2a191d902a641fc27a86ed0e161c241f4901709564d4c8cc93d513b219cc99249d9952627646a595852cc54d4e2ca854502a613d41f783e920fe1c2438586ed0a861dec2c993530ce62dbca06890f0e324ae29a9ca891a4a03449f38465889a4b2c2325017a02e4cce5cb877b03b64b865808b6f144d2e5e3bd8593096613145cb836f25c23ce41e38af315f62bdcb518b009e731a1c33d8f38a5c32e5c1b7877b07a22c0433986871e314b5e5838b0f258b19cc31b959d2cf92e5e2628b97202f150c80b91d8a3331c648cc940ca02f) (q (ReplayFast.packedGroup 6 0x23c481d884912610e2e2a4910d0dda29b20a0c1db0e82234c91381410b2607dc018838b0d22209c37d87d0912305840278b88873b1bb44fb41618d1e013c1e78787009e0f3c0b0839d2702054c3f88585073a076c29d9453113e42a40fb938102a6058402088a91092228444a804f079e0f6444895530e324c5c399873506f21bec62d8307060a18ec6968a85135f131c685489182a614ec02083cf0a92554c38c93170e660de437684f9208221e61678efe8feb0c4c3e5c1430f950e76020853b28a6227c80e8585073a054c0bc9173170d0e760b0804f079e0e743f8c3630de74c5caa9439d82c214eca2988a91092013c02083cf07b2554c98b837905f22d620b0c041073a14eca2988a91092227c86990a9113a40ec2c2804f079e2df49c081530de633b437d875b0e721fc41b1836d262e314caa38a7b02c224c23f8c53b28a6227c86985850eb61ce44548849079e0f545dd81608de701041ce8b7d2702054c4cd899f03b614eca29889d20761524379836306da07340e88c53030e14a40ca81992a9202540ff802514f603ac078931f19d51bce1ce8b7d2702054c2c281db0a76514c44f90a903ee22a442488a1112a434c02783cf07aa0e9c37986ed17765afc3ad46f38a9244348858ce90ad60344b258a7b0e324c6404c87350136314c31d8ce68d1f013c02083cf0de61a3c0ed87f515fe34dc1b7818b0a8646948b791d9214a33bc6958153074e554c38c851b0d56164c0ed84050fe24c140ff47f18fde1fc4854889503ee1ccc06b86ed221a3462202c51b137a26ec15d82bd229e1c2c88684f91a32101430380e7135d1fd6347859303b61bcc29d9453113e42a40fb87f501ae033c57c84c1144d1fd62c981db0a76514c44f90a903ee22a442488a12242225444e903b2702054c1ce804f079e0dbc0c5916f07b2424c93f878700de477c5428a7b2aa6146c38c87330dda4434a31468f809e2e2455a868f171e14eca2988a122420dbc8ed8153009e14eca2988a1112a227c8698867079e554c28d87190e661bb437d8b87221a13e41f78b830cf641f2347c68f15691f8e38587c187fe13ea375c7090dd50e7629d94531152212444f90d3113a20c42c281e30fc50e2e0ed874111a6489c0a085932d661a4441f86ef10620c5c1c541418282050c1ce46f3809e557a347c36f234a2df226dc1532761032e44e889f21a61bca027c0410b46032c2a6804f0e365a2447b88f911fa42a480e88950fea136c34784bd0f82135c29a858b0df645cc275872f0e66054c1b1836d03a2061c3e98b59084e54ec5c047c18a9a1c6cb4488f7215223f43fa868f10f21f045d748798986153438d859502f2583447a81cf039a061c1b1957c8f8313242588a4111222ee2347c73b075a164c8b0836321a9136e347804f8196153402784db10f21f0425e8aa68f83136c02780cb0a9a1f0443ccb7d0df6162c875869111ca23bc1b1903b110a434489a91728f83136c02780cb00821f0455384a510f2078c1d48b851476458c5c54aa78082032c26d887903c60ea45c3854d0b2a05e4a72910b0c16582c0e781cd030e5a8243cc04f09b62df23e0c4c5097e1f0443c89a98b1e345a26dc04f0196153426d89a90df629b43bd8cf494db164c53649a9809e136c26484bd09b6032c02084b116ee5a9c68b48d38fd623c485488410fc220c42c981db0fc70ea43a0838d07ae0b1c3ae44db8b26076c065854d0082136c25b84bf094a234c37d89a914da14d437d81db2166054c53d8ce719d618dc20980f10fc643241b18187039a4d0494d49a9951233c45598d2491a7153425284bf0b26076c4d48aa702f2443437688d2954f2a146768b6f1a41234e2a684a5097e12dc2c988d314db0ea4875869111ca23bc1b1903b0fd24582469ca7b19da339c67594e50a7e18dc20980f107de234ca498511253526a66968a8919e234940bc910d075203c43768aa689b701040658a6d0df6076c26b859309b626a45cb8ad7172612acaa04b9799d22a041d490eb0616562a5c9c6fb15ae220c53f49a9951233c468d8b932d0e26962558d2489b714d437d81db2166054c2c99547098a12cc5c984db19d231641b6869089b71bec4418ce7134a26a426d8d08972714d46878cf12a5a346a536c1db019601045368b771a2e34b456b8a8496ef164c2a681a1065a16540bc94e52216182c37687092c1648e40e6832b06c61a445bb4a6d8b2621e626284b30f8233b468b8d2d1a165a8c69047c18a9a0684196859502f25524b06910b0c9e003447a91250e120cac5c9404f8f82013c3bd8b8e809f032c02787c10a9a0f3c53684b7097e1e14252874d170a2e2c5c08a3b0c6e4324209830b01e214acb4d887894db1f043438b83171619cc79947c1809e1bec29a80cb0a9a010470083cf03b642cc0a987c1096e165c25f84a5097a1e143a68dcf14da07440e68f23030e06540cc806f06da352c5cb8d5494db0de453683012ae935563278c5f286e315a5cbc095172d352e37d85350cea1d6447288eb20764a240ff8a7f01e234225cbc9c1138a400cad94a6d98be34946878a8905f25222466c2f905fe0c0453247c18082032c02785350df6076c85981530f8215340ed84c90962130c46681d1030e1dec68f8a8d1a52574c68948cd89920de43bd8a8d18c60c14aba47c189ce1bec34385352166) (ReplayFast.packedGroup 6 0x187432452fd8b0e4cf2955d06925560092970c7350e5e0cfc0fa52d782ba13ba96ac15d2161452e063914aa597003c010817ca58b3fc4073529b9c761a4c226841310ea4ba42ac87d2a513442c27d8547209949fe419838ca4df152499584f50802009291cc02d0bea08e289ed13d07a948b60a592278092060a8efc36f15fd476603782b2a39f0c041eb51cb8fda0f5a8d7c83d101d454e27a91532215469699c8846a333012412a47f182de1fc2536c53b14d945ce2a7817713b145a68b3910a94db20fc42390db21fa29b28b0c24b1e01452e09f80eb092544f642090a9238944d61b38c9aa2030eb4a9450c78dda58e2850c27b297141fe1c18f22a06f091c122839a9ad340d4451404f8082013c6814b1f80de054c0e64b1582a6551a027c04f097e1e34260804e903b14ec065d453113e42a4858404f808233e40658041103a013c37d84c5162a220c6804b15808233da027c04f008233f2434d6a911aa434cabc481d8992032a027c04119f2032c020804f0a7e131467b404f808220740658b15098a132425990a1009e33dc68086730c6e21a40bb960f163d21a62a2907f268a2c7a027c4b3099213142ca85452a9205e4a72960d07de23d40e6836319ee35a4a49886911d6013a6b4c5950a8a35a463684130c7640da58fcf4127c63cf258ac4c5099212cc850858f163e2c549df8b18a143163c2a286ed0dfa41fca8083ef218e05e46588cb9214232d2863c58f163e2c5458c90a18ce614fc31b844d218d032e0208cff0f1a032c0208cf9098e14ec2c28cfd0df649ec67b406580ca09b239bd2390049032e065878c8de7181c30290fe8197428402080cb0e6e0d8c67f81db103a010429d9453113a227c450903b2152225457a86f30a92026498881d502a6061c88094a6a193054c8584737819642840208cff103a010429d9453113a227c450903b2152225457a86f3013232442c981db0dfa07dc4fb91008de7131c64886fd18aa35ec67b40cb808233fc3c390a10e6e0d8c06590c902f21bca864c81d2191032e0208cf919ca14ec06594528e6f010467f853b28a622844258895103a010457a85492a9205e462a84c719ee18ec39b87350dda1434b4184f8a1e3010c0bf481d80822074681487b90f61fdc0ff481d903a12fc8785127acaa17f482e50f1a142076c02090f119f1441687a91da903b20740208cfea1e3035c33d90ed9ba6101496585529ba7164c6e950cb8b3215f2859d42d06a644226e9c67b080a37268bf875c903b37242d6878d098216b440e4dc98082340a40ecdd3070a42843c6853b28a6227481d818b23ba2284890889f2152161402085a321660dc440e84c719ed207629d9453113a1adc08b87870ec620746e484b50db633ec78b84130e52222240ec30d076620e440e508f835242c26e9c04119f24284020878d0a76514c8478ce50197488c065872b0db6374a847c53b28a6227c85481db1142448444e903b0b0a423a864c04115e942f637684f88197227c85481db0b461d040658e58a167076c847d105211d42860208b7ea11f076c0c581b329f207fa840d3831cb141762e98682a02f51ac3985003912a1cba6bdc3691af5400693590bd23dd3e2647790fd08c53ce615d82f49e3b17443414eab81fa04fa73ec6370e6138063358e7d059a0b4c7c44d7f8df6488a6aac093027d352e2c2912697771614ad04bafab8222725cbc05b00492dde29a939a94831bec441404f8b1e4b52020c3cf009e01043b183ad14822ddc6c48d1d171a076c2c89657151603445c9c3d723ce07da5bbca4100821d8c0278b2509920bfc5454b6f8b22459a59ec18b16052ace08d81f6954f4284a924a6d967a4a4a520c04112631d8c46fc3cf0f0d1fc60f595608fa30db463040418082013c69e87d10ef62e340ed87f11516033c46f84b71a22129469380f1082604943de87bf239242a4249855103ed237e5c68a8b019e34e468e88d38d0e039489e4891812a05d40e647f19a7212fc68e86870cee3c623e8c77b060234e2347c61d200910162c89598808301040a0c04f1a6901060278d3d0a76013c347804103c60ea42028587114e05043f6889d113e0f5c9c0836306da40ec854815318c2080c0fb931102362a2a020c68f009e1014679804106c60f3c34895528083013c2028cf30d1e0f3c02095528d2346d498b40418e32229c45488491142225429d804f00821cd48da931726320de4630863b1a22026c8d78a8a8d1f14ec02796b50d1e05045c6468f809e5ad429d83cf080a076c2c388a7113e22848548895160633cc0c5939d23ba22fc3a68d2f074e054cb25851b0e321ccc376910d2b323472202c04f171905061d4948e809f0f3c02781410ec61e1a0b0c58b0df643aa0a0c04f02c234dc0b0868f009e010444881db0282054c0bc838ba67e34aa0a0c89102c21a3c0278041065a0f3c0a087f100820cb4027868f02c222440a081db071634ac348840506f24c5c9a34691879e5a52202cc5d0df614d42c993eb0e66503446a88df215221240fb83d908c2553c1838d19098234ca1c5c041065a013c3478161112205044de89bb079e15241c58041079e1c2caa983c7262e453c1a382bd07350e2e8859553078e1014a1c41418b26076c0d0964f19de234c0fb814106c60db40e68c5d01322a1c0688d19071634ac37d924b11ca))))) (q (q (q (ReplayFast.packedGroup 6 0x75a947c53b251d46968d283d6a5074a0c2f340c181821de2b6ac21f0a9a598ca4b8212a4ef14ec93b9524a6ef4ddc3bc56d386de45b2b68d0a908095b2e87e88a6ad8f02e49c656c58cfe179a691c5390826348ab61c8f522a55afe2ca88f52c194c6e94b931b113943be10990ef04314db61f2936cad7b0ee416056b9abba13ec88584870a8e4bb212dcf2d070e3c3a035d65d04b501a6035826d00d214b283cd07904715ade06f80b704215ace77f8f1504e23c227e0cfc11d8e3dcc19c8f5a9f833f0476e83371dd53f061a083351f815ac6009800b01415aae36f83168bf317e41a08035047117c62f88238a29315048a456a7832e0754a8a96a3826644760f282109c7719cc2c9873b1c764474439534fa39240ec0ed934e88cb1644b1c950102a60fbc23281f082cf050c0b3441b88361122b34c01f0022038aafdc60b25d954f60048015030654f2a2bc14903dd480626289bca2831c1ca2b50a78482090c1bd82ac9e2714ec9004c4f8ac21d72434c6fd10d1264e29d92789323089c04d9140931f599c4c5d46f02492626856963892db3c4cb3449418e36328224fc21d032e1dfc1e18213093e146c38c8b691282336c4c989910b0e525c1b181b1189e1df49ef8cde92831dfc64d8b690b26127c38c877d1282263c4c4836303624f7c4b649898a76164c10e931702a616cc4c3d015243d250624f851b043a065c1e182130ada50544a09497262e0044a7f818292831d0424f8719043a065c1e182130ada0d8c46886fb128253fc4c4494196d2127c1b181b107861df42c9821d032e084c0ec9097282a14ec38c85b3113e2284854889503ea1cd40a98cc1263254f404b8024921714ec31b85b1214e1cba24fcc9f0efe326c24f94f72445127e10e81970786084c2bd87790aea15b484b94150efe16ac2a4959f0a5a127c83a85d10bc6262c4a089910e1e509429d910912165a6c4c3549783aa074402d803d292d38de27284df03053306afd8e370c7633029f6c197043a4fb2acfc54902ee567ab50c19728495a7e8a68494ad37163c068933b1cb1587e1aa961ead33014c014811901095a562f7823b07e6213c40343f58bf61fec42783f504715a3e8c99638ab5746fc0b288870fd607c27a1cf432b555a36281850f086d573eae782c0ad17150428781a7834e10da27bc54909ed27662a389d8ad131fac478909ead0f09e482356858cca0b02b41cfc11ee60cbc7e6567d84963bfab3dd67b21ba54923b5c73b075a076c3aa83d70a221daab3dc53b0b6d59de8e490db0499431e2c990a921a6487c86390eaace71f84472921f2496431e0a990c6acdb3fe4809924a9ec70d44aeb40a780be0a6c0534f539ea63d8c13e8f4aacd33bec77e82931e013b1676283391ecd3d0eb348f43059e3a72b34c2d505a23a12ad5cf6f2b563d0a789cf1305120a147944f139e2e0a3478953578c4e4d5a9a3d1c920764d1ab33c5830b694c6e2cf85832635574e0a4817ca8bb51741bf448f8a0a123c431424d892a093428692ac90f74b7c44e95d310f5598e0cb821f042d59760068009064e175413643f582be0fd2b2dc1e52a294f6e29d93daa01305748045379a6f20d6ab29c5870b6559360a9964583524a62b21d2e90aae4cb2b18c0e51ce1450e0729142abe7078c1d48202a5bf472481d93b489ff1fcc96f887709fe125243dc5b50b6e154443d55d5913e434ca5ec585289d517ea2f837ea2034404a5e54a78a62529a9dec533277954f62a7953ca65b14fc99653278a7e4c9a76dc4df1db501fe29f807ea577150c95d50e78b0a439a991c53f264542e629b90b8ab8b1614ae294528823104428692ef09411d9e0f190db20761d1c3b3487b8a0621eaae9c5550b6921ee078887b04994c0e07895d30b6a0e9c44e8779207647243469302a23f0eb488f55d38b6a081444e55cd878e4cc2479c56111cf239c420476b91e620fa3b2d03b21b61d943b5856129e557063068714ab570b4c73a55a9968e5696383849cab43180cacec04904b9565613482b2a247448c0d655938cba1a0a3e0d3c50f820972ac8c6ed093956361f683e90915562e39d875cab0b13942718326a267180c14e9132aafb1bb4457525d86ea56925ddc53d177508168e4903b01e20814101850f24b9507604f941caadb59dc57a53e586f24f92ab0c0f30d2e493a922c3f12489556e02295d8a83b153ca0e81d28f4b1e9415a554f8b0a45f2aa6c67b08cd4df6270937ca69b0db49a65379a6f20d5aaa0cfe71f2e0b1c7d8552d848e56a2047c08f204554a61b78af2aa431d042c294532a3f404c3ae54f987522dc2a7bd5c31a5e1c0c64f54a78b0213aaa44c4e509c60caaa27c741286f19d43ae541984ce556a89fc367227d4faeaa98786a7cb027c81153d581e24c1e8e4903b0ac215749835243880213d226dc53b0c6e16dc45084db24854efe08595cca76b03c498153b186e24f7a943c07d250d4c0e981850f09294ebe33a939b86061b228aed15d0e5d4e5637d872ea6a7160c2d9889d207647249a7c44d268f03c498352df8fe640ec43b889d25bd4d061b88c58a67f318431c8d38a2b71c0c8df915b0e61348e69185b0a67b18dca8f527fa4fe23da99cc5872676529a999d34f09dd22461bc8890a263148c0cc9130a63f097c982c68d05e5407e80f8ff886d318ec1b487348c3b) (q (ReplayFast.packedGroup 6 0x6ac0d6872b2d155c1e5c5807f1602161c29e85b3113e42a40f093e6ab5f01fc580853d1716166469c969b1a35439e8738d010dda0eec950852b2b5e34ec88786b32de556be3b18782a1cf34cc5448b8b00fe2c042c3853d0b662284890884b113e42a41e7823721ce54e467850e78dda2e2c03f8b0103c243e49f381531a3644242cc95af1a1d2c960ed90e68a1340ec9ac407f80fe2c94284487ba4d6436c43d554d85fe2a9a960c197246f0f14950520d85fe2e4a2b1c1db075a07dc3f0903b21b64d6428892688a131424b898a891716033c2b1450990be34ccb848d1b0b2e34e491b807f1a76340469c873b171614241d3929311ee434c92597068a131424680885f1a6608ac1f0456380fe34ec6808d391716164c906971a8a131424687853f1a0234e403f8d3b17160d8c1bb92191939142603f8d3b1a02217c6998d390e762e2c2c9920d0b4212dc68d850906c60ddc64e86fd2432427c27e88e5111611344d245099a02217c69984b71a365c4c544920d138227142558d25089a158c2848505258230041df96d48ac75c4c5448b8b01a201fc69d8d011a721cec2c9920d0b42158c435954cae37327437e9551213d5c66115854d06ee05e4b5f81ccae2f45fc0fc571390be34cc25f8d1b2e1301fc69d8d011a721cec9068dd3171547ae17d91eaad4702540e9520d9716076c0f08c012a3633c28f9c5ad0f05217e2d6878300ff01fc0cb885f1a020874a8d83c30efe084c6788d391a6615b47c4920ca363229c1b691b090bf2e2c42f8d330b0e01fc0cb89c1138a16d444f90a92e122a2410d96e319e243e40a992051a1e14e4b5181cd06c647cca4756a3832e086c87196a322b15c265c5885f1a66161c2da889f21525c24678971183c22a8ab84c2ff00fe065c1e492a101d62e2c42f8d330b0e033c4c555d185fe262e4c585b4a74b2a240678b8a815703ac08d80ab0431217e03f8197043e3ffc69c8cf1274a2e2c544821f0a9a065c4e089c50b72483447788f10fd2217c4248e59243e03440a98d1b03a2073c25b84a506c6343c69283d5237a0e9c62f8217282a02548bc520d9716164c925917d0dda1bec9068c9c9f7b3ef472c53a5897e346c03f84b31a4a11342cf8197043e438c5c58fff19e2078469c87410b2627044e2888d1a5a235c262949106c6343cb06853f02f232749d295d122f922363a084d70df622344778ca290f72e2c472967324961bec696407f980221ec680807f1a664c5e2df804093f3076c4fc52e1a69e1f8243dc07f0efe34ca03fcc0100fe21ec05651b5830e27dc1b181d090f70f0469c8463113a227c8e490d3236a327437e93dd23221d64678855d26621a343598d2510f654645448d0f09765c228dacb8b078234e4231889f21a6161c8da87790ad61ce43ad92378dda1bec906c4f71a5946d61bb8d39236a118c450884b0a761a343598d2510f62a2411389912a8e07346878c5f00de48328dacb8b2e22118a438d23702d102b62d6878c80ff300403f80ad1a5920be11a8040815b02b45448b8b03b634e440ec463113e42a45c584278b0e2a8a056cb8b015a054c40e8d38815b146c2958719015a34041138b8b262e073c1bb837b0136327462f8d0f0c764b82056c53b1716076c453889f114242a444a8871015a1ccc3768427221a5c4a213d1b5171502b61b1836703a605e464e407f8a761c64295851b1a721bec23192591142054c44a8b7706c64c5c0e9807f1512089c4388d0080ff146c295853b171630042d68d390df649640a9871908c6228444a8b7706c6074c98b872f03b6479464e966d19e21fc445487c7109622740ab927d006e135c2d181a1138626fc08b8235079e5c5c687807f084e317c1b98889011a025441781912b6602b43cd57178a3614ac1b181d300de2e2c9f28c5f05265c560678128ae27101468d5711913e42a48644871813602646878c5f06da21c2b87c09903a55c3614e82f2ae17040ca9c57098cf6346ab83c3b919e1229623d88a4a09f18341cd834b209d5b560cb96d48c3b180c30e561f8c1a587ab82c34921f55c0e0f4874d07920e82b80c3cb02261de42bb857b094214a410c56ff8b161bec8ab5585ab0a3fb4374857cadfb027c81056fba08243fab7cd03f0cba03a416056f7856a0acc1278267255543868708434adeb04640d656f389a24424269486f90de21ac3f588ed215f42bc0fb56ef816e03825f5d6ef17d55bc61238245074931b631b8d1097df010452748cd919a2fbc636830314bd2fbe17d82fd15392fae5f58beeaddf1bf43818c36addb39b408c8e2e97d71bec5f548e9833223a2b75d6eb1df541762e4905cadd73c341648e6cadd3579c94253cf8ee60bda9dcd3b9150910f621e806108454f362408686a263065489853b98df64ee2852c3ad03b61cec86a8511214929b653683d69ea33d449e793cd1f153d467aa8f6f058e3d42867c6fb2496433c8f756e783ce0842917d22f1dc55b96b728333067a3d6ab72cf61066e3ee2917d22f1f9947862c691e0adc7086c9125411844a5042a8bc197043e545a394c53f109644848dd872922915b86349969f258d1e9604a8175049e1e92a1bc593286d313e6278404adbf0f7c78a52e18a76076c2c385b3113e2284854889525c15b7606b867b1d395b6e23391290ebd5b668099296adaf056c9c241d78e82) (ReplayFast.packedGroup 6 0x164c0288d2d02ba14dc3d38d3328a6227444f88a1239242a480e90d32242471485881f503e213b43ae855f03ba077c01984611a3612a425d8d251a1e4a3462787930f6e03da627c053031a06b23d3cb8b00fe2c040288d2d02ba34e437d9171110e40743d388d5103a34043bf8d3900a234b45c5807f160245c444088eb0df646aa43ec87d23924c52544c10301f650a447a813e81833ffc1e4874d0a56030410a405180a2020454484bf1a352a2669c8b8b00a2164c22e867b01ae1a1c2348a88980344a43ae44698fce1fac43588f10eba1d642ae846895132e2c06b845d010210140f881db02a63004a72963904461314afd8e7080a32e2c69c859300fe2c04699853d00a2166468d9453113e42a4869867b189d271611083e0938310142b0969280a3014468d807f160234cc29e8d3928a6227c43390d31716164c33d80d72af5068e2c9815b2b69014603f8b011a662e2c69c8051193a056c544807f160210d45c5405180a2114c692845508ae15e42bb844b00fe2c04699853d171634e44e089c528a6227444f91c92152068c60091dd074e317ca1687831a1e546434687790a364cbc8a74c5fa1922e2a0d1c07f16022e2c6998d390a7a514c44f90a9010227044e28c5f02a6068c90f8cf10776499262fc07f160234cc69c853d28a622748e48081285a1e0c3c68d0f07860884946840181d608520d1c17b232649b407f821880a301fc5808b8b1a6634e429e94531142448444a889f2152406419684df0b2602040d185610e72471439d874103ee054c0aa81591a7633c4a1685a90f1a343c2be9207079e07a40f581ed18be30040d8818b24f2477405780512b66100412780932c0901464e189bf00a21c963c988370765068e03f8b01171634cc69c853d28a62284890884b112a227c86990a920320cb42ce859301021d6c3ae86ed2212343c8578153221613ec3c1878d0a360fbc1ff920718be06c48db8cf11cb212a494c8d250352068c20984310e4a1f4c1698deea36f27044e283bd22224ae2857cb8b1a72164c03f8b011a6614f4a29889f21a61d6c37691091a1e1d7433590a9113a472426f80811382271490f81f103ea42c467880c703b2157c600848b0b561004254857d1a4a1d34946878901d60eec1109028a03301fc5808d330a7a2e2c69c8c9d02b6514c544c89f215247148c8486f8b1a4b5a40ec36f13ee53a23efc8810ac2497a040c7df17164e94040901911a9020685780811a0201fc580836f103a1f7c5c58a8913ee47b48a4944d1a5a343c0a98d3929ca50b4255859310de0fbc68d90111a4942be3ef8b8b0fae406685490d31a72164c8574081810233c45c581e10fbe2a2469c85932496269647787e9154502064d2881d17161f7c0408c0120321fbc8698d390b26427c3bf8d3aa03320745c58a8900fe2c040ed818b26c6129469249a597162a2403f8b010fbe020460090d91a5a076c0c5881d1a3603444d28d0f0a8201f480c85950a8a054cb5f96752cc126965448b8b1a3616440408c01103a27e44d250b981a24d3c3de9364810320743ef8b8b00fe2c0454482252256061c69c8593010234b40ae853709de42e4443807d0fd6343c25b91b71a35020640e877f1a760894895851d1a7206741dd81e9042a503c03f8b01171627044e28595254e3274040971322f25c6e0bd89d8ae272a245c58d1b01a2165403f8b011382271468784cf00fa04248c996bf2cea3872040c59500fe2c0425b8d0f010256e462f55af819e07c2a0bc0c90f1e21341fb481d9a661f7c5448d3922aa158440e52b583b62a8a91bc1db27cd46ae3ee8d3aa1cf054c0f847df971601fc5808a890fbe30040c581db21ce48dc6998587086a227444f903b215246ac0ff5237951201fc58090e700fa343c3ef8c010dda48dc68d91092b5d48de5c581db00fe2c0406892371a5a21ec3f084ab269e349291bcb8b03b65404b1c83ef02a6462cb8d89a4a1cf2e2c3ef8c0103b601fc580818b0dda2a24b898d2d21ce346c91b95012c720fbc0a992b523161f5cb8d81ad1a4a1504b8e523795122e2c8738d1b01a216443ef8c0103b601fc5808d3323aa10d2873ca890fbe3004b898d2d00fe2c040c586ed171644246878541246e06b40a9963921ce34cc4259416a46f2a243ef8c011716076c03f8b0103161f54890903b11424d8c21a92371a495c4e5c581db00fe2c040c5815d0a6e06b43ea87d7224240ec85488a126c6462c21a8d251a3648de2528d3290f716340ae81f28fbf56bc3ef887b02261bb4b7950e78dda01fc58091090b325c4a43dc6ed2a0258e40a983ef0fbe2e2c54493a503e25c6c0898d248fbf1bb45c5807f16022a2487395af2a0258e41f781530a8621ec67881e9282234041b7923703e2034468d9109094a343c692807d08261f7c0d5523780fe2c0443d8cf103d25044680963902a61f94890923729d121eea809639009621ec6808d3900fe2c041b78b8b03c258e40a9950107de164c90f92212e3601f4692971d8956343a43dc9c1138a08943bf90291a7634e41d3887aae371f9c43587e5109601fc5808b8b2e0e346c8848d0f0a8201f484c57078b2203448085237830e48da873d0e72b5f34b437d8d38a1cf34cc5448b8b00fe2c042c3853d0b662284890884b0dda439c67895af2e0e346c88497139a1e01f4b84d29902a6))) (q (ReplayFast.packedGroup 6 0x1dec2618a172da624da182ce93098e0c140f085892a4a23dc85481e122da0db44bc890927ce12f44bb45899d26131c182859f142e12f4abd8a1d1a3e16245084305a306161c93b891f12f60c148d85183acf6255a070c72913460044011801f00320384900954b0a760044011801f003207844538587113a227c81d90a903ea054c9f79183241e24b44c194f5240a4f944af818721a14fbe2c381e1114e227c85481f502a6434c04089b9285a26b4a9389cca4031ca490080e092d7086c0cb896a9b77113450040e18e5226c49c18913137a0204b3080110bba007c2e784b7135a27342c981e108ba034433993d901c21a046dd53838022008c00f80192a9640d63f989129fb34e0c9074e0b8b26487c3f588f121d5328e31b89aa92d70f2c9f7488d84364fba394c729111a1e32401c6fb13711ca6446962f134626c41f4801100460204a76872909ce5394a80817d06aa0d4c1968803291624841b78fc89007200c1b79582900707841f494f112763db47e48fd91c16164c01c85fb06da4f6440183f68e530204b1785e10b9e1c34651872929e224d449d86fb2a991ca6394863713f64d5c4f9472986de1ca4507920f23d21f92394d63f06de4d5c4f9896b1e62088c542903500fa451c2888729108555362df8f409947522c4908953129a0dbc37d959b194553b6abd94eca7b31d042cf844d27b153b64d5853f0c6e27344dc854d0b4a0044011801f00321d0437d858b242616fc38c80411c7a065c4af52218b4a5c82446c9a313625c9c4d592212cc116262c4844d11194886264877b097a488448b8a0707565532910c4bd122616440f083e927ce1f843f390db10d65494b8394ed29ca054c910957b127948861b7807d24414b362268591080a035c9665727935626f4b9396610a724a5cb95c89f21525ca60f08404ae4f26b44de96d10a7259840f085870b6e227c85490f903ee054c06783e9123a488c6bf86ed28862a12b92c3cb02060bd2b91c59929fd460637d8b772302492ab90c1972e3f1534b19571d8df62792b89c0c71cb14a4ea7293c72a01484e3ad90d3242549ee29f863708264a4a8eac0cf23a93b26298927a9d8b24ec03e89fa9d873b247618333066e3b12b72c26d05dd5a0eb729682ada313044d6568d877e51b2b32c0110046007c00c895eacc30044011801f0032552ab02c233008157ee2a484f4aba316ac0f4937ca4b714ec0a9925aaaf71654a7f4f678a9255ea764cec31d920cc419a8f66a3cb14cc8f25237a15248da9efc53923754b3e5578c3f01e2366234fc1d9259d1a763c988368b871a742e1869ea343150c1b591a0a20b44140f8539582760392994d6d1113d4c362c393df0a2222fa7b1c43502b64ca2228c2a51ec51056209841508a121962cf844d11162192954c5330c6e4e52949d30d2375387608d8e1ca2ef0ddc42b4d1ba4d61bec954485782f245da3cfc5870e8e4a4c86e85b48a27167c20984d70b120fc43cf88890a26219c42b88771a35474e8f191d2ab6f14fc90c55b59c7209ec7a6544b877e189611085ab02065c2c9d49425289615d40f3851d0a5601a42e9862505820bd2a25c22102065c2c9d482ef05ee079c91552a3848a090c08183bf05dd42ee111970aa06b0dbc46d48dd88261a4ca2592a291b701f431b913711b6237481a908d217556ce1398fa29e173c2cb33501581a2599c80a81f0aaf705e427c5535832e086c88d54018e761c6c22692c70d265004974486590ca119a9ecd3d92a4d53a60cb810304215136a9a9401acca23da553c3ab154d4d5e1b790188803113438d873b0b424a9497488f711f61414431887703b21004a00509982ba21fa68dd09900de346a92ac58d0a82495427652e183b6462e970918aa5b744949e2514580fa4b6a804c36f2011415e82b9356a287045c8a14f0ba02a4f9a77bcf0b051a3bda86bd0d705e943d690790f522894c3e113930e833f0064011819f1c794f4e7bf82891ef107fe0ff889d0a0616ca9d2c04b081140260ed853720114d962a485ab032e4fb4acf963322f14d3e00f802303de4df28d0c1db03164682997c3332d554b5e3d68082a49b11ec9264473808e11ca95cc47b01c94ab60e59636945b184c31e8a2d116d4a6611e80b100a61e3a932c54921fd497e2e68feca4673c3c1638f14a0e700dc83951ed8c064dca45dc05d037a02821fac8b911760fd43d78086a36f03947374ab79e1e0b2477f47158bb61c52516c8090475287e51680d301ae287a516ca2d019e2ada8d5c0e51df3452c78a4e6babda1a22734cef91cd60b0c7344ef9859e0b1477c514b9cde0b147874f0d8bb61a22736cf0d01ca39b2786d14b05a60b34786514b9e220b1478c4e6d9cda39c41638e6aa25b08a402751299086212c89090bbad1a4522857d179116942b64488024a033057485d50118e7242b26f7d04109f134eeb8489f69a73431c4204765875a1d923f9c58703c2033ca52424d8fee23fc3f9887701e21a4c12640778a8e02a2038c07700e121f643e93bc9a6701348964d2d846e08d40cb92a09a4b01f40914d1b882611348a590109a1f026409f4d0188261252678c44d2b6d327629a86fb0e3648ca62fc12d05e92e2e2c993d296034ab4a8c49c38b0e033cae844ed82ba13b24dfc233009d1e9e110970a8103020408b807f16022e2c4e189bf1a72) (q (ReplayFast.packedGroup 6 0x16acb1985bd112d25ce209969f2549225e88d9664869b59942d58197069a5c7c055c0ab13790d36b32834d01560f2484d89bc869b59940cb80ab0b5603842ee85cf13ae153471e947d24410d1643a88f911b902aeb3280ab069a0d12278c36320c90d36a8d8e92868b3a4c1a285b7261e0d161a28221077607a41f48011003e037c1a692a10a3a4d3c2788f430c9a15ac8ba8897069613e2326d0ff06aa13d2278c5dd0b9e1b64341434d80220d1411083bb03d2007c06f834d07d213c4a1c839b082e4f2a278c3e900221784011963b064e05f41d2856b09f5105e1a4834b09f50d361a282df07be0d1410680eb04420d342d685ab07d2004401184172ba21d341cc96330f061934278963b02fa13ea326c0110032028c36d82b289e300442e7825923a613c41ab44178a7626c42bf85990b66227445491c90f8e4b7c20b89ab1226518c692434587760fa4895851d0c9a4d3c83d84f921fe45d41a283e08c9b0eec3d3834d0022006405185d70b9e0f843ce826d0c9a25cc12c8898869b3a4c0f493a9069933c61f483eb026611221a6c34d0dda0fa40088023003e0064678854726d933c61a685b793721bec4e6434d9d2614ec4d8930f0a8e4d3c1a689210b0e1e9c48285b7113e219c869893b19e24044499434d877607a41a693a90a8e4e0c83dc3e9004641ec27a835386a60f8283dd17520f60f821a6c547077607a429d85ab13620fa41109383069a50b427a857f0b66227c43389cd122633c44d6434d82a60d341a98355073e1d34b198187128a14ec21a88bf1142274c1b8889522421c6c4b981ad0e5e01bc86053838a8e0fa40088023003e00649b6d10909f2054caa58913202a26b29a7c3e90022008c0be963b09f14c3e49689b90a76251492cc15d24b102ae0559664911b065c44640ab81563a4a96fc9472a262522055c0ab269149ee39d937a926f24dc4f940ab928a02ac3a695d10afe14ec2d9889f24f6434c43389cd125a26e4b7197231226597c4d6527b8b5a0684920c3c903d2554c902c52b21dd02ae3a695d10afe14ec2d9889f203a02ac8b889cc8157268c496874d2ba216b4273859b08ba15fc1e481e91362065cb71821901d6481437d89010156244a902c9c31239480637d8758a35b1cec8aa51a786f64c3a8c1c71b234e1f728a8c32722e9439613682f68407076c10150c58136408a85cc8a90f8e048a39fcd2d2a71105e4999513125d02ae29885b51152212444f90d3203a22748e484eb115e1d6c3ac80370ac2157439f873d0be653bc055928d0926105c9b6501187d2166487f90112ba140d633a89cc96031a4c5804e9381c2267a700c6831e8525de862889e929b0ddc7b2487789d23ba227fc1e9282107fe2c381db01e213fc96f81fe81c30384b3045898b0e46b2070c58910ee161c29d894d0b66227c86990a901c2513c2c381e1127646b450740e1936221dc070894d0b12161c29d85b3113e434c7008e932a4e25dc4994e939c023a4a75fc371261938062c3853b0b66227c85481e11d7e24ec0fa85990b0e14ec2d988a1109638044fd863727be06a426d4ebf8b0e14ec2d9889f1bd3434ca27458990ee40d44d888771bd221dc2c3853b0b66227c85485889bd3161c29d85b3113e0fa474990b91bd13a4e2c3853b0b66227c85481e1080a28126f4cd7f13fd16262a4858703c207d40a9858892bf1d1c95b494d92be020243bc9bd12be02044af80e113620044011801f003237a443b8e930a8625344a5877f12a60fa4a8086ed12ae1c6c96388f9112a50fc3978949096e522a4a6c9cd1bd20fa44dc94e52a0223ee0a986ed1c1521de2cf957b129a283c0f085930efe284434992c7280223e447d89ff109621dc46484bf096e2a1493d89f29d270fa449a892129ca54040f081530dda24ec925859321c937a607089b11bd23a4c3a086fb1d7e248492588e521b64adc3bf893c9d7f139c2f085cf1d261c3437d87410a6a257c07089b10bba175ca618ebf0efe1ad44ab869322a206949208f47044a24fa75fc87f0efe255a749c01109ce008c6f4817f12be03844a9893b02ba1dfc50ec9b10bba175c35a8a1d0d2616fc75f4de99bd216342c589529bd3273427385e10b9e0384386895f136237a43bf86fb045626c42ee85d70d6a255c3498f469bd31bec3a085e10a9a135c2d283850bba078492593d911ca436c95b877f0ea6281cb198597032e4d3a4afce9312be03844d89661270637a449d858703c214ec1f48d7f2446118c49a86ed113e42a485c81f51266054ca214de99bd210d2700c15302ba50b45074de98982460c4bbc587113e42a48c690d3113a14ec1c2859f07d2177400f8a050e82488c6bf8e59243e1bb43ae89ff018e054c27c854713e2104c279897703620b041698e01059a37a439381a51111460e2c3889f21520784acc50b9a1a642a42c381e10e82396498d875d08c238124afd6611d2603843be90b913a60044011801f003247fc4af50b981c25a8485c4e939d2626f285cce93270626f281ac9cd2e4635fc4dc4ebb878651b2749c78101c1284e4a68a8513e601f485c497b82ba3aea4bcca0d0df6286249bc6fb13f51ca62b58778860b24642628a1281c31ca44d189b101c20c14b3084c7206916261f484f90dda488c4e643058022008c00f80192a9626f42c4877b0609242637d92128b13) (ReplayFast.packedGroup 6 0x7842c389b3136e0f8c5fe83a90fda0f54453889d113e40ec85490d12be643e40fb818f032202bc01887970f9e0d9c0b443e387c625ac69843e38b0e49da0ffca850e820f8c0ff8afd111a0f2c9a441ff8e820f8c67e85850a7a514c44f90a9170e07840ff81f687c7040c4da89b9077e08849d48625170e03ec0ec8093027e374c06e8d1686a70f2c35981132e021db49bb4305abaa10d20ffc4350b0e227c454884921a634bc3a0875d06de0b4c1ec41f38d66065c1e581132e0208640cfc52724cd033644f90a9019e3962055d191193102760c180250332235a03ac58d019a058c0f94051acc202ac028807503b6229c44f90a9134616b40fe8041046a02743c640e185f246c203fc3792e1d01d64e680511346598403a807f1a4a24b480c89b880ff02acb30859300a201d403f81db07d25394a8081530dda07d43f2889522422074496407f83fa58144f34075937a26c4055966100a244b448989cd0b2627e44d689cd097a01fc25e85e10b9e55ec38684b72c5e26e44d586fb12e50146055966113620c14028807503fe03844e681db044e0d4cb1d8983114e227c85483e9203e464439d91c5033e28421a9d63b0b3e285450b898d0b261ceca9186fd1416427c6ea972311ca36ec44541ff80a20ddc03a8305137a274c4e680e1251e089ca8140e1acc20c144de853b139a014405581db03fa26c42f0801f0b9e006408a891301e24d4c4d697230e1a26e437d89130022007c06f80cf1cb901d60288e93077a03844a680512cc201d4055963b07d2260c80f89b92702067e2a488e281c31df4b3080751d26014405589b1114e228444a889f21a622742c3853b0e9a076c48981ff26a64c0c9ea871900fe27344d6915d2e46200a03cc6ed0df63d9c5424075860a26f2028c9b101565984182807500f224b44de818b114e227c854899301e2076c0288913013b1014b684075860a598403a80798b6e187c49689b924b226f203ac6b7060a3a4c05581fd00ea08c403c8547269e0cb4070809d2c6903867498547269e0cb418280ab03fa08c41f4801107d6006422480a1013b06c4afe40798d6e134a03ace9308020d4c1de85a90bba1adc05581fd0bae173c03a86472c6a151cadc8135097604ec340819f0ee60bdc14e8f4280eb3a4c1a983bd0b5202ac0fe83e907d6175c00c80750a8e33c4224809d04da4f3c0cf4075936202acb30830519460d4c3b183cf01c2152c4de88a71142212c44e853b03b61fdc8e4903b0b3e0f8c4d589cd125a240420984370316352c44488d900f201d41d984dd01e61a723fbc8a71142448444e903b0b0e14ec1f185110e4e264c9ac83b3125a240491a91db01ea03cc41b802b02aa1e4a2a5c3530a960c1465185dd0d6e0fa41f685cf1e82132c09d85990d06122a2a5ce932cc20c1465189bd0dda0ef429d88a71142228c44a88c90e5e1c64998868d206a1b02200c6b7060a0fa400880232c7605f49a784fb0a8e16642654353860a1adc3c143059d260fa42f085cf08020c1411683b906a50c162f085cf08020fa438694e502a655ec37687810efe17742eb86b52cc202ac00c81fd003e04542d681db1362004418284b70146152c48a8919123e14fc31b83450e36400a2a5c0f10fee152c12686931d8a38aa2a5c9390a9627d23fbc9fd127a152e29f92e2849b03c4b70824d0a1e4d8a182d6610156076c4d884cf0a96062c182936325c21fdc5028921140e23fc95243058b3e0c1448e8917123e24be2c994008a97076c482918b126510064e6877f136202ac200892f0df600640fe801f0f02131408a854b0b4a17742f085d70b9e1c8c35a819f045612dc7568f4712421a040788f450ce62462497c3e92a0226e2200c3e92a0226e44e680ab2cc226c420086fb04563cda200c3e92a020044011817f080224bc49b89f302ba4364760822d122910061f49501080225ec3c08b270022008c0bf89792c5e18dc49d89ff126a062c25f9145150924ee37d893b02ba4b8c75e822d123925ee00883e92a02008c0bf897b0f0258bc4cf893b1432057431b8ef2933f00441f49501004605fcb1789731272062c0ae92491de210bc779497b87d254043c08a0d2c5e25ce31b954c88030fa4a808b27080226e400883e92a02008c0bf83f124ea3cec77880d1045a0574482440188ba0044011817f07d225cc37d83f1080224ec116897a92e711742ee85cf141e24d4509822d0f021a044bc962f22d50d4e386870f06a653924abc6fb0e6124865018693140d225e0678124869b18e417e86c6815703844cf834d0155100649d891d12a6283c50289fb1d8a104c1f89254869b40444d89665069a225c4eb851d03d239b43bf83bb282203ac8328921080212dc0408957143a24f44b9892e92af255c4a389738d2625ca50ec9d30d2625cc84c89f292430044011817f1276254c50c8a0f02ba2872200c08120f624f449089330d26164c200507b8022008c00f801913a6552c84c89b8a0cb0fa4a80907b269d39b673689a2a02339b43c089a29cdb39b41a690649cdb59941a6889713ae14ac0f485dd0b9e0f243a69331042a57443bd85970d025c2c1738e6c93af275c832874d2021419649689cd13a60dbc2a183e90022008c00f80192a964d5c8c196591371225eb3288970e9a3ffc808c5bb2ba134961b7892c93af08944d14897acca)))) (q (q (ReplayFast.packedGroup 6 0x227c869875b0df6329c731817702e24c4a733cb69019b033445341c98e9a02ac4bd877117c602acac38e6717c21ce40ed8c9b22aa229ca7b81c9113d399e0558b6897c73ab43a680ab079e15ec6478c9b16d22b8421a81e1113a227c81d90a921e616245f08c99079643bc28e8ebc92f741c4b528be28f97050c01887cb2d5507262a48ebc815739fc055897b0e921ce42b5836716e21bf41ea884121a645ec2c585931cda3c6c0e081c9210a399a78dc3cf01560d9c1bf8e6c9de745640e74e7f815639fa6a8c6fd22f623bc475908d112a4aea59fcbc31b3a3544b6b8b3e9d9315148424e6796a6087c8aa8bc09cc715248424e0b8b260784b8b924a81570e9c4bd87490af61ce42b58e671cc602ac460923b169a1bf48aa95231c162ffc5fe81530a9a4212460c3cf06fe5aec79140ab879e25ec3a48e630e723b240558f1b06fe5aec77940ab91821bf405581651c1502ae0558d2a9e3725ec3a4856b0a9242140e083671de71bf47e6870f2b621814778cf6129d63f2a764c97b1cce1ce4756821f04522d34527859306ce1bf44738ec58ef60202756c3cf06fe5aecac148c1971223045c348e791ce451a749c1872745398e3a683a71cce2fcc3a6897b16fa3a4c57985931d5a1bb47318f6319dd398e749874d15e60d941e78e629d5b1d341e7897b1d262bcc1b2837f0dfa3f32749c74d0af61ce40cb8213043e3ab2733c3670e9a0ea45be81db12f61d242b58e6715e63a4c67391e519da152484281db0b261ce40a981f50fd623c48bd4ebd8b261ce42b590a921a607d4905875a9d271d341d487391d263ab68c88cee9d27153c0ed859307521d3439c856b098a1deca9f8081228e210485490d323c207d43ad920b19d9399e3a683a923422df24bdce6712f6300c3a695ac92f72e347338c0303b625ec58190df1a6a232c6978e7f0a9a0d9c3a4856b210a07047364e7f8ee23cb24bdc15b12f539b63b88fc49cd31824302833c9ccf0f2c7338b8d079e39b473f837f160615ec7348d3506ca560a734c3cf0b5a39a48774e7f843e086c69a87f3151539b63a68cf29ccf1d34679857b171a399c7348771042539a60c3819716060d947af4e678af60f3c69a83670ee2084c0cb8e6386fe560a730c0990569392e339951d2a4d391ea7992689c870f149894daf838a02a2639c5fd0cba1b5434145738ae6391a426c0572c8d15ce6d7884d1c960b146f585750ae6137c28f85210a2a398472e90411b86383430484e11c0e0964315800b007e58246d6841b05ba10bc1cf8c7309d2390a730ce5d04a236bc72582c51bd6138c26f851f0a42138431582990e1a36bc7068dff0e56385a6d7cdaf1cbb0b4c7084daf8dae0b1444dd3871bd521361698e11109a09ec1378e4728e636b2426cde5109a226c3108ddb0512383244dc84d04de09b402f8ddb050e36b2426c26f1cba37641628deb1cba138442682d31b5d213673182c51bd639742708dc305220a540188e111c2e37fc706834305be39846fe8dbf1c0e08fc0a180af00a60f94274878f109a226a731c3511b5a0a446ff4e6189be10fc82444e1848a138c270865d0c12179a72ec6211cba0a547064e5d9b5a17241378dde9c9f09f491f4e4b858a37ac72382d31c221b2c9c34e47859e376a32bc6572509390e1a58e169c7f16fc3c64e2b89be13949134dd58c363752509c42f1425375627184e10bfa4dba6e4c053023a02126ddc4df09ca00f46dd4b978076138427280b5172d36ee0df817e9a4b370c0d48dac9a1f185ca58869ba35e1a6a680cd011a1e3a741638e7e9a1f340416982c51f2934067d68e85059a3e2a678d04d2c3e43fa651c36d17a92f5e1b181d2964f22548909206867b48bca508ec7067a3baa1cac3951ff92ace0a5817e943b39a4b754a1983d24daa50bd0dd2549225e37d969c8a170c0c44b448f8a16123a337c2210cdd284e0179694942300a4a604a0d8a624962503c08d283127fe1138d0e89db14dc27649fd8a8a5afa2c1c5831d9100e62fd803893f304bc452486f8a6e21ba2fbc5f720e5029e01f80a688b712cc0284451807e1142062c0c508b527d625a805093e7129402849d78d2a55824e9c59924dd26c629f9286935b168494d499f87ca4e424c6c535248925ee2a1919c92f314d499942ab8556558a3e0c5990f810da629f836892e758a4b13493d83da2f5a1fbc5952ce900e601c83f69277125c8a68d0092730abc0e282b090d71644435855f0aba37249f3486b8b22034423396cf10d61584476875c926b03442c790a921a64f9c0f8856102a62622499c1e30b0a472a490c197292203ea48fc03b2669246601d80b929ad2406024834f04a9238e2cc924291b32364471900b05260a4472148e391b238fc7bc82951efd236646c88e304f609f472748e391b2391c1418fa291b309e4140827f1c95207646c881d1ea609e41408f5691b323649e98285051a3df246ccf4b1e920a4c7a7481d84e209dcad947158b961c52401c2450016007c05f90288fef095c12a85cb00160b023f6ce631cce0ccc73047978cf658c22ebcf1b0bae1aec35e8f3c8baf3c6435c8f168b6f13e42cd454b8b9a48c226ecfff0a56443a0ffc3a90fda229c1eb889d113e40ec8548ab32be505a60ff816908031fcc54241ff886a227481d90f317fa1fcc0ff8d2e87c71accb80416995fa) (q (ReplayFast.packedGroup 6 0x37b67d08ed306623e6a6dbcdf71bda0b146db50dd80360034073501b801e00840c14f1982ca46fc80d81fa9e073c0c05c8bbe9e2302e4a6a4d55a2f240a2312c62502063552781d2331e223c0c78c50d98076039a788d2331e213c0e1618f02a18300ec48f96b6a173044c0285099807e0a6c12a508da5b643fa83dc587294941de006814f20ed41ce1818080a0e3006c00680dea0cb033c5464f5980163d6281ac0b9212140ae0df803d02f937c61698df0a033172c2e6923d058140463069372a01700fc12a4fff819e56aa7fec36b02b6150c8824fa383620ad235ac5c92539175e35a85d69f2b3c6cae993e09e530c0c53b4f0786a2519a77ec3bd0c921e8439093309def180c32446b18d621c84ae6427384e63bdc78342739dfa3ca41398f009dfb09dc1408efc9eff3c8c71882971e611d260e881952a891b8e3a486e30ef13df6644863718e9042608484589ef30e6c9f983a09ec723bc3f481f09e930cb41bb81b101513d1e11380910399023e0cc808e926724cc5ea4c5782ca13ba629c585263a549a499c1fd16b2317462981db1e8e1d0423192231afe227444f8c5b106242a472c921f18ae02047a48c55075224cc7abc2c507193d268fe877d18c5315e23188a12242212c376853b1e963164884859918ae13dc7af8ad49e8f3d247a38c5c9e93310c6308c5316b22f542c9917d11ca436cadd8c630efe53e462a4f479886318429d86fd2b8a314a79ed5270e8a23aa770c67308613b3606791ea9d870deca2281cc9ccf161c5518b371386076473345399142225444f901d0a72529c217872e9ccf03ac9294b1fa1723fe2360d2bd238e1b024c6cb1f131934ce2c996cc9953449412a486d81a21fa443692b327cd303e2c980d10ce610c49f34c0186f20d6a5f1c58724123fe2559c18115660d625d4c3792d4524e627c921512712cfe38c850d24c12ba62c99262943354048159638924b406c9de44338a82212c89092d10865248e1e48a188c53020c31494b88a0b0a0c0149650859348cc7388f1105923c0a218c55f0ac23004233441583c22b5a059c70b221502ae2bd873917c6399c059841501560d4c8c884310e722f8c5d480b3082a3b32055c41501662ea46078e6717c61ce40558ecd2dae10c68d08bfe870f18dc7a240ab80a21dbc2188749288e02cc1c380ab07823b845d4874b0e9a15ac192850519520f7cb418609270e34cc2f382f104d257d2282c18128be418476144318af602ac1e08431042a1db43a68749064a303c9eb825a88631db43a68749064a1dbc2bd80ab2752105405983c11dc22ea47338be3181e1d2c2b583df0a0a08649eb9567086256c47a84431ade6060421845058a3a083417a82c11e3642143888f5708634d2c33a8b3e882b1dfc05540b397522b845f18e67181e02ac5d480b3082a057464c4415882a1dfc9c28f78882b433c57440b39e8e2ea47338be3181e078479e80b315c6151c7a440b397522f8c6078e671dc22bb429d8f4b15ca2494491859d03c2164c2bd85770e7215ac2d88637113a227c45090a921a6212c875875d0df21bbc335866d2e26122c1f784310a1e1414209888b15ce10541a980b313262b0279ecee11cce2f8c60780810b2610d444f90d303c242a490f815321d62284890884b1e7a151c2b58f6319250e1e4bf8ba912522f8c60780ab17524b2c73383c1048a1744123874902b61c3c37e83869ef32baca618cd49ec7591426d4f5fac9a136a7abd5111f7d3d4e0f085932aa2492a776c5452875096e12d8f208a13090c12282f08a07140c2844ee18efa02aa766d19115fd0e1e7768ecd070e3b827a7c00925853d16acd924a97532f8c7338c0f01563d3c5d4856b0efe1d247a98f451cc53d4e6958165219d2ea65f18ba91e9f2f8c7338c0f1e8e07842c987490e7215ac8aa8463113e42a40fa81531cc653da7a5d6d92a4d3d1e7a380aa9e8b164c0a98f45243d3d262c985b51d7a227a7a3c77f19353cf675e94049e37002c94f41b981320ac415a81b920ad3b26ad896128157399c5f18c0f01563b2464885930e9215ac8be952311de1fa490f81531cc633f2764ce6717c6303c0f0859301561ce479e8ec91e3607d47a2c7eb11e245f2764cf3d1cce2f8c60780ab0e9215ac2c9917d2a4623bc3f4918d243e2c6c0a98ec89e7b02ac6484f1b82b6464458e4d4f9e365a0a607c0ab181e1d346724c0f981e1d346474c0f97c6399c2c987490e9a15ec39c856b17523cf475d877f181e1bf40ed875b11de1fa444291bf1a9e459c7314f3d9752164c3a687390dfa1d6c47788eb211a225479e815b25753cf63bf8b0c9aef1bf46bb954e9e3707047e04e679cce3c6c5c44f3b8d1a54c278dc77f01562dfa733cb6917c62ea637e8ba8995315ec2b58213282a1474a1d4ca786d6057c3818ee697c72e342bd8ca719523aec5f14ca99952399c6014e7f8c0217fc87f4e67994e327c7338e6da152227c4534e678e9215ac0ed90b123c2054c7318d2e99532f8c3bf8d34994f02ac6818b030efe327c69a874d0b0e5014854918d19e52f8e0558d02930b161c8cf41c98d560202055c0ab193e26142bd81c917c61dc491d821b0156329c7338a6a994f07245f1857b0ee248ec10f80ab193526162bd81c906a601445f181970ee248ec10f856b01561d343a48739130a2dac654859308c6) (ReplayFast.packedGroup 6 0x27dc39a8d0b094620d437786f90c26348434a888e80e714f4a2988a12242225444f90d321522e1c4dc83cf17fa062c8ee927901d61c7469883b30efa20d404080730cea42c43ac81530dda1b02039c18b0a7a49e44d989b718b65804903930d0366342c0ac815500e6128c3c880f31a411c765fe818b0a7a2e1c93c9453113e434c38e8081094e348407884c115091c7639d9437170d1c5e5518561286d1b0635892310772444492e86af21ad1a3e11095b88cdb0c6c12791791c8618d679c926c8c672e1c57e8d2f03463262317c1d921dd032645487c71d9901c61b791471086448444a884121a642a42c9874111ce1bbc87c8e590eba05640aa80c90cda18bc37c956f0a221c7403890928c5f18cc3178433a49e01c40c69092850b451c42287c310864484185807d050a45240d58129086618d40c4818d02b2505a2acc303019e3a222abc5590aad075e0f081d70b26492c90f8e5923861f2a328c1430e2d189e952836f237223fa1b4c3d509e2487a142c07d22520f620a3c7411ba5027626285450b2a12fc04e8147034e0da20dcc651191219dc63d41478b2a15140a394290f0212fc0dbc6871e85051e25f87810d0e12fc7a892471e85027604e85950f021dfc22d84b3097e151426284df0b4a06c4b158147034e06e41429639143205cc2e68e7f1f463a9c1578627036e079c9d44285834e1c2cb059602837308b426285450b2a12fc0a381a70f0202740d8877f0966137c2d294e52a021c24b0183e103720efc0db41b98c4e1a3c15741a7a09a19320a3c4c5097e15142ca809d03621e040dc86c12c1a0a143bf84b309be16940d382af0e8a189c0a3817c8c4f415c31387228e8b15142ca86c12c1a137c2d285cd0bb6286499b8f94834f131425f85450b2a02740d8878103721b04b0682850966137c2d2904d034e3b22142c4bf098a5c643ab85450b2a1e043bf84c5097e5c640dc923f013a12cc1b4828506c648243a28ce3199a33843398c308e8b06e42ca923f0102327c2a2859506d21f94a1f92c7197e1d1447c47e59896331c3398b6e850b08b426285450b2a12fcb8c83690f0206e404e828512da3132142c22d098a12fc3bf85950f0212cc04e9719247e06e42a28369050a16843f28ccb18f232fc663871b0e760d1434984132c85155e2ab92e88fcb08b426284bf0efe16543c084b3013a5c6491f81b90a8a0da41428c970a8a50fc9ad8cc2850b334c9f48ce3199a33146708c510ce614fc7e78f75050a0a2c42d4757898a12fc3c081b906f6398482692928d834494973409d8f020204654809d0fca1bf425984bf098a1b0431b8d09287e341a360c71b0e761b043498d150b1e1d5c47588950e5e14fc6844ca98fca1c6c04e86fd098a12fc25986731a0e345429f863720060d12618cc6316df18e47da8e57050e3dd23f2c09d0efe12fc3f286731a3d1f9611684c5097e16543c0832d037248fc3bf96811a25124e04595ee837316542a293451cfe286204ec4bf1a3a027425f832d037216543c084c5247e124c8898f4289270fdc7a141b9896616542a284c509be169482691251d9253940d3d5010bb61b947ca409d8f0213142a284bf09660cb426f85a5013a469c8f2852b02ee583cb0a81b8813b027411684b30efe151426281a7191a32049ad8c74834f13142ca84bf065a1e0404e923f0c72069a1b4d12519e2575c94441a7898a1e0432786772bc9027611685950f0213142a284bf0efe12cc3f281a7065a490c22d8dab1b0a36446cb853f082611346bc8c3d179a30c45a28d7d0d1a0ee41b4849301d60bd415d809d0c9e3224654863b22c102768d3837b23ca06540bb809c86d308b42ca878109661dfc6d58545098a361425f8d910e3614fc3f281a71af230f45e68c31168a076c4398875215222541b48c8916de47926bec44d082614fc38d85a1262a4ba443a8559112a1f4c1b48187234e32226bcc22d2e1530c60ad836b03b6476c3eb90a903f51f962ca87810efe12cc25f8545098a0e1461887e5247930c625f85950f020e14259877f098a48f41168781098a151425f877f0966069c0f080811af208b43c084c50a8a1dfc22d84bf0966069c040832d248634f431b853f240630c46be8b332ad62ce2921c5d12c8228626bec92107b65a9a618cc2b2ad630c23f2c08103c21f946bccd871af235f42d087470b22355e4af844d28991f960ad836b03c21d143f28d5703f636526abc3451a4d069e6ac8d451aae35346a4871b0a7e18dc1a2935b082626b44258745034e2c4291fc54527c61bcc50c523d97a22f345d58b9b176a55ac5de52358a9a087c0cb81cea46309141239066a45f0c9c7e04fa5848209147a84f99848e09047e04ed19da23e9419c8f98a44f01442d3937ca4434374990520b9ee63ec41678e9ea41315240e196c2a3d7137ca1492c4a3cb089c1bd9310a3c351c41ba9374a39709b48e3c0090026039a8cfc0550c2a50228cec5190a3618aa8c5c2c51f2514162178504a2d7188403251679c4a0bc28aeceff1e1e0b0c78a514d854e53428a2cfa11d220b4c7e550638636418a882d60717fd436605c90d8a1e702e4b5e50479ec23e3c1618fa09d0f3ddc1618f7a8f2b1e5441b4e77a0a2411a712c6ad00a21a8a710cfb11d3e0b147cb4e1f9c3e09f413d8e249c3f387c14a8e7a9bef388473b82831d0d))) (q (ReplayFast.packedGroup 6 0x8441d381e5098a0f4c1b189b52a290f4e1e9883f1086436c44a9525226e360a142c4bf1a2e0c1c5ec896b096632141428c7e978b051c4d68bfd15270264114854d032e040c91a9309042204fc1bc81e5264126b60ed912d150a0c2c67683a922c60f5c6908841215212944d6498f90be01c40a38c4b15262f14542830b01a205a4695898f01d64b045fe4bc5828e05a4a9a8bfc9527312c0ed8d2b2652229a39fc3c90e7d26b69f38d1692d3051c1198147009e2ff2142c7470b42355a038cafd010234bc42f836f028e25a44d68a851276451c42090a9181e0a1454980709687164c38b4a9386de451c42090a9181e345c3c2836f228e210c0f4884b06a6348428684b71a1501c64d68a8519da26dc4d98070935b26b43c24a0b9a6242945fe4a0999da5b4c69849ad8966348425f8d170ce626b485d8bfd03b64b324d6cced2c7e2ff411184b30796040c69084bf042e085468b852b098a15ec3bc8f3b1a1525a60a3878c92cf051c0b4cced02d234aa42fc14719f920ce854883310bd0a1668b8a8512ce25a425b8285184524ee0fe822f008114362a1807d231d10562c9944f0613468c583424d8a1a4b620a3cb87082a051ca8d8bfd061209340ed8d170b2216d444f90a903ee035c68b4797a46e227a184c797061124be1bb886b87723d92184c415049a345c435892f0f3a0ddc1848d2f01021e7420a8377049a345c4d68673127526b612684c51a5e020432787111a2e19ccaff86872b863fa249dcd17150a1a1c8a1492f882a051c435950e91a706640ea486b845634aa184cd9d1b3e33544348c82828f33b41848415028e1fccb508a848f4f05d47a3430986121e5e3c08d2a86130204676824d1a2e1e5c5428415028e0c241268d17082a34bc5e3811327d90c2606881e1032e1644184877f1b4a19cc54981f902a6526c3ce8377190a21a466c430983c23c2c06881e1043a16446d08d9f1412282c75d86732a4e07940f38a9311da07e446481531d860c246414797828e5a8420a41479a5e09345e28d17028e33b220acb8712761e0449d824d1a2e21ac1128415150a03443d38da31a2e1a1c3cb47a7849a1054435893b044a2a1468b80d111a5105620a87a710d72bf46978081125e2a14126886b1a2d24be4d6893b125e1314611492f927609344d68b431a62020461a8d17125e13146c0492f83b6168c4974b438efe24ea4d6c93b0efe08b420a824d1a2e2d0c4d68c35896634824d6c9ad186e38ec61a49ad8a82062c040871b13592d0e1dc8da51872062c5a195b9276e487220ac93b0f0224ec697824d1a2e314420a84b319da093468b8081178f07842d085912802348220aca8519da10540404bc583b607846064bc38ef6369249dc93b170d2ee620c84d0974f1f9444f486b8ce621aa49dcafd1a5610d444f824d1a2e1f9469748bf82a622fa2bbc5770af20e7a3f2d0d321522702126c24d189a1e0425b87e50efe2ff427f80eb094a34bc69893b70e76342c0408c791a4109366268781096e1dfc25f8a85094a09345e18bc5178e2e9c5dc8d150e761c6c078893a849b2a146988d2f03b602041268d209a2b1a4c2528bb89a13164c37e9212997f164c95a86fd2d112d0e65f8b428fcb1f946764d07897a02023f2cc4d0fca33c63c08080997f468466c4761a86e4be43b04ca9877e598a628c77f1a611f9662687e518a212fc5424c5186063c523f2cb87189a08b41128a850606326462881e10efe1f9462d8da499330f747d34c798d2624ea62dc593134a50da628c3af17f9313622e8c4b964a34aa618c3bf07c12c960398b86884f50548bc82168803033c906407380e610040b441ff83c2161c0ff440180e610043be96cb11de2c92200c073084e100247cd0a92e21109e03984272d4223e25b7c09b2a11109e039842715fa10d444f90d3164b161c040944f1a5d286638d93b0884f01cc68b8afd086a227c85484c1084e2a124b6c435113e42a4213c1e1084d23e65fe91ff1a61217e86981d68fcb1d1c3a08da48e3b0f7c796416982d233f2039cb8700e633b2319c197212e42b2039c0730c661c743f2475786f2093c3ab485b8606262a3f2c5ad19fa2ff488c9535078a34b43c48a848f9719f4b62478981d6270a3abc09505591d161b383d88e3b01cc31981fd0b5a33f436295530a3614ac38c8d2f0a76229c02088a1270208d444a8153227e326403f80e118b51b166988b251a5d1b068e780808c6718cc039463589420142319d51b0c6a2ff42c38d31114e227c85490d30efa217c3198d31077a253469794f70939114e22986b325ea573231ad51b17fa161c69784630e764a3c44f9191074e42a464c83771eca18ce95a8a848c5f0e9c31781f481e7475c28893b080e7345c3198afd00e633b42d68d2f170e33f421a88a3119203cc0f483c521de14ac31a80810f12443c34686c48c6b14ac914878681e733f42d6823300822ff206dc0db23ed01ce6768afd0a7a34bc5c3858528a6227c85490d300e607a49d48a8501e634c43be8717010103ce03981e927522a141dc853d28a6227c86990a90b0a26d45c389b90e7603cc3ce80cf286e427c0f880810dda054c1b0925d06b6093c18d831d262645e4351863481e701cc0f493a9150a07f41e78c5b0ec614f4a2988a12242225444e90db136626dc952928f276e475cb0092070762) (q (ReplayFast.packedGroup 6 0x12c469d8d1f19ea2a340ee8d289a770dbc2a1859519ea431c47d88d510b21f5c5468d1300fa34ec8a441dd81a20772351d02d0d46428a436ca8d078a07a42588e610e720dbc4364f75944e3ce639d886daafe033c4364f2b8f2e29e20d7d3432c2206ba6cfca4f1b3e2a32604c36717c127f68a388611082431c60448c78dfa2ba2430c5950a8a2182364d57b13923ce44e4874d061605e4a7283ef0b2a13dc384870b0dda55ec2a28d110c6e4c8c46386c70d921a3433584071d26453c79589fc9ec718dc9934f0586c6256c7828ca29e77164c1ec884121522ba40fa86fd03b62f8279cc59502f2539427b87090e1615142208e938d620f1c20385e70a560af40e98347073510762ca91732af61694b1c8e632c821c7c373841d1d253c1635884070bce14ac293845503a6403c04690689de70d9c5354e439c865492770c8fb15ed3b365128a3514560d9cadb4ec99e863af690a929296172c2c5fc4e93a0d23682699c7310d7e1d623cbc36f0dfa1e5c0ad856115d234cc46a89f69cc3165426f85a50afa03141d04e5788f254026f4d26d1b01115e1e281e90b2a1d34ae896f108ad368e3a081e118b5115e1e2911703d216542a284df0b4a1d346d1857d11c6115c936931302e637a2721d0db2ce538ee4b58784818307a40604de98636495a6d1d43d1b412a260818d2d151136863a683c7073d238e0bd88e283bb07747a9486d93122102423c0d10b22451c4208847215221b26cfc59303b60eb485b873b0dda58e40a9909c90db21b496981f09313164c85490d321ce26226bcc21b032e438c46b854902f213dc5ed834724ad312e625957e97b7065c10d90e31de52d0e2e785e1168521d685492b490e71aacb9247f5a22a1de23eac0310fe91d560cb821b1ff51c161d487548def146c2958d5721dd1b1608183cb042a15b454446978dda2f6a34ac17711c514061cd93fd074112565f68985159d108e88884078d5e57321b2c6c517f907763768464835f108c81940d58b2a07a42d58a6b150229fc5418a27121a24440ad83650a8211342098501074e06bc075928d092a21cc43a86950d2e42a45749121115607c438286f70356077c0ee80d5080d06be2ca92a1200e061c77681af0dda2ba43eb44958e761254b3b88730faa35e40d7851125d136762c98ce115ae33326cbc7e5150136060f483c51b01360eb3390151e16360c44f81530ac20fbc86990bd0eb5360e0688ff72ccd3606b7893129afb40b49414d7989be157c2258ebd0af90ff61fe84f895af03447708ad69aaf15b40ec91688a0344f486a83d50a2214048e04d51843653a2585c7e51615238690a88e087f70fec27c48fba85a23ec8844d4599ea26146504d2d848609141774d21a0a61a0a68ac0731a552a4e0cb82290a9a2a4c80d8ffa9a17014407e4a938a9a065c549810306fa596c1084cd99d2631fa66ad399191d23fe06888fe968738941f6938900a12a9606b8aa4938749c46c349258dda59e247fc92503e1188e34a86970c4523164e18a34917b542c7d447df833202240ea436991ee23fc854884906d117c62c687de86130c2c33a80cf168650dc1848c5b117a1efc46288ed02ca205416d93af051a17c245ec0cf1ec650da3efc8bd0fbe21ba628c16518a117c606786c90a1617c40944c8582264b02641c24304820ab2277d3bb09dd0c26184943698ff07a41e290ee98a31c1c5744c4d843e0f2cb3180eb03e601445e296d502ea0d8c91a83d900de59ac4224c4b8fca210261ac21f244917c62c6856103ba1d7447788ed0fd220540f882d705b6058c94c87f90be101fe28d852b00fd308e28d8ba8981f0c2c0404ba982ea2ea25a1d0a921a62d0a5ecc05100492f1e1e79240978b0f2c592941500a23552592c3cb07c6044c295821695fb3ae479784e91e6d2826504910e954f0f2c17b4a0b87960bd2504c3c90a564a824dbc3c903d20e924daced31d8e0b4477449b39e0a3c5c1418e2e86bb11bc23f857c8043091c0078021048205fc1ae46af8d66014435749af94b21f6452649ad85163d524c7c1532af925a68bf875892cf0f5c6f48840927724cc643487d82ca504a3f3cd4d1a8a21f46a44433861e10ae166838e821f4d740878024850b049c142877b15fa217c215836f141634ba215cafd10be0a142158d2f21762a1469889b7136610ca215c42b10bd1e5e2c9815b1aa1189e2c9957f23ce5c42219c36f0a86460c37c86ef0e36164cabf80cf05fe210442186272152434c44a912103ee07c4ac5956f03ba077c0ac86710c2610ca215ca0915f90a1657e885f050a1e5c6958b250c3e049c0a38967078a07a48778187114e228444a93b72ade4484849836f1152212444f90a9113a167420283d90ab60bfc4448a85085626ba3cbc285028e49040b44285850a25a45fe814712750a164b48a85028e2c6c6b68c19164a1e5c7fa4127810201c6038898f024e217c142911717f90a160a3912d150a0a145428d2f07a61f9c3f588c911e219d43ac872b275d0f4e2c992b4850b0c2c1ec88412152434c5a18d2e824f263c42f8071050a2a14676830b028e26b45538bfd1a620f2c0f98051024e0f641b189b52da9049eb3180eb1082211485487c3024e01bc91a8153243e34ba142c147135a2f1467684bf1a2e1644114854d03c20a145fe819712d6040c446845b276e) (ReplayFast.packedGroup 6 0x4b499a477586c65a0a3b5c2e327ad1cc61f58b428e0b1d344db46c986ee1e9a095c12b123d195e365865689db163427646c5828e2e8234ac5490d291a96023924c8ac71a9435086a900a2179a0eec73b0b260eb493588f721a61d740ee82d30ed5149664196f68a1b08749b245078a7e5c22248c0f513ad11a6299849088cb11748a144578b1e11a220ec3790f490fd681b92aa806b00d41fa4387850628b20eec5930ac5035629291308183181473540178b7e0f3c00b80d5009e0e1c0ee80c11805077660495491945030600b80c1079e16fc06a804f0992131425f81dc870f005c06083cf0b7e035402784c9098a12fc7f48c0303bb16542a28bf317ee020479e8bf881ab143400bc3cf01aa005c099c4c91c75005e06a819703ba16fc00b836310ae3bca00bc1dd0b7e165406a81972b3e0f3c0998785002e246c5e240178b7e0354abd83cf02661e1400b80c103ba164c1c384b7095629ec5408a8314d602040f0867327b21bf427e850728190e1e2df80d52af60f3c0998785002e03040ee8a7b14fe29ac04086fd070d04ce0ee85bf0b2a03540cb959f0a8a12f4261877b22a605e45458a7f151a56dc53540d583ba16fc2a283cf01aa0dbc494892d144e1324362878481ab16fc2a283cf01aa1324259878500a204cc4e486c482670f3c2df80d509921e1406084b300a216542a2841d218e2104099441d80a2266c362413387aa0e9c54440d583ba2a2c75681dd0b7e0f3c06a87850b2a15144878b25178a238cb8d84ce81ab03040ee877b14f6390c69d8a34818307742df83cf01aa0dbc0608bef009e30246519549158503061b783630a8a0f3c06081972a2e4c2442b81331de503062ca85a509be107451380c12cad035606a84570b7e0f3c232804f180511960ee8a8a88af07742df85950b4a137c1e7841d01823e543c240d58b7e077402080d508ca115c58580808a1b16fc0ee8bee88cb13243bd8d9e88af12fc5f740d5a22e07742df85950b4a137c1e7841d01821e142588051098613242d284df0b2a030406a84571eea150c48791832a72043437681072d1d115e4368a3481ab151476680d51e55107625e84570f090b2631c8f7c83bb1434232957b079e16fc164878503ba045c20e836306ce33cc0408c9f03c20c2c00b88571806061c382450d883a0d9c1e782c90f0a11940ee80810d92327a232c1dd2d6a107620e84b708ca07744308d1088cb0b24040441d859207742ca85451a3a211c04043cd9c4e5bb408e8e1c8593045c2df85950a8a12f426186d90592069c20e439d81722cba164c6d9097a045c108c0e51d91077608b85bf0b2a0f3c020839d059255ec1088785079a13dc0bc86ed29ca0fbc00b8465096e12aca9d81dd19462162232cbf3249623ac040949317ed005e0bc94e50b2a15142d284df032e48d4acf885708820de4052801711d2016c3ba9028879b16fc108839d0082164c1e68465096e12ac0ee8ad710b20d9c5f441dd985230440ee8c2e88cb0104604850c879b0f3c2df82110f0a0b242ca81972b3e0f2c5e2824704820914b20825b27565142108c39d0b7e0f3c3bd8211079a440479642118b7e130c25e82c92af6045c2ca81972b3e58340bc817124863c548bc82111d525bbc08d8e6e85930e742df8041059211943988fcf06de020442cc59315ae451c69c8c0a8e6316fc1ce82c908ca010425b8ac306de14364fe808088cb010425e84c30ef6143460242c99d5a0e7408b85bf0b2a15141e784650f0a1cc459284cf2e362f142e8801d048209142ef8681165e0b22398c4650a8a12dc4718bc512520dbc0408861134d119625e84c309621dec232850d9c86045c2ca8ce915e6571c673893506de150c42c4465822e34ec68f8b3b03ba2c4a1cec5bf008216541e7839d0ec61e1425e84c30db6119488b850d09ee05e479c870b29ca0d8ca4e8ca28a1b119488b85bf079e0e743b18785098601046048bf72b6e2f82232c5bf079e0e743b187851d5a16542a284bd0986069c36c8117083b03945df439d8b7e01042c985950a8a0f3c1ce957b222e107427b81790e161c24a7284650f0a020456b850d2c16258c749450d873a55ec20e91170b7e01040bc859509ee1bb4385870908ca0f3c3c280810e9a53943f885450b4a137c25b869508d63c142be850d10c207b444a896113a61e8c39844658ef6301220ec39d222e16fc2328bfb079e16fc3c291170082045c6048c33083a054c040859315ae451c64a88c7108130ce3c291172af616542a284cf24863e9c35995cd0a56149c38f959f2a8642140b88025011a0444a0c4bfb8b7e12dc1e787850e9a445cabd804118123e9c04080411812151434a84b70b2a169426f830b1e7621840a9896129ca4cac8744465808212f43bd8d1f17e20d9c625439d8b7e0e7423283cf0b7e1e1422b80410b26020456b8bf88a1b210cabf4465879e16fc3c2845700823fa41e785bf0f0a129425b845700823ed4abf8843109602045fb850d17f50e7602084bd098612c43bd8d1f126a034446a87d71fee2b4c6198c2706de11941ce91489fef1dec25e811710da2c1242cd18310b21f5cb844fa786fa3e9a7f4c36f1585115e2ca85a509be115c0604fcf8b262b3c56b8aca9f6b2b3c4308ac89f4f1e8cb0b4f9589922a2a6a6c0f1094e3532730c6e71cc521d62c988749a77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c0a9910d1a39237600b88de918f005c67748c5802e34da461c61704ca46bc34c4737a9221cda456c2c3058a3bfc9ba8e6e90db1cac7d54861819e2a92423c7fd0e2248447d847fd81ca166476d47c5914e227c854858721f2054c8698017079e058491181690dda45923c4c59909ed1c0645388a9109246c43a28c428c9339fc324455b8b2645f2234d10d2099100620083cf002e11a4119870088d31e2423487c5002e11a4586878923be45b2234c7890e361d8c2d08401002e0f3c63f818708d214ec453889f114242a42ad878a8fa71ceca1b455b898e2bdc25a8afb08261f4c2ad84050fcd1e263fe878908d2229c44f88a921a621245839529297a2c0a3fec4010f1211a4453889f2152020457997290fcf130457c4789802e0f3c9208b048803100435b852d802e557a200c40108d2229c44f90a90b0e14b45138aa303b62b0a296c4690b0e49dc5798a27002e0f3c11b84690f1254e2200c4010a5a2b0a200c017079e08dc2348587114e227c85487e7160a0f2c3fe86ab118214242008f15178a093c77f8af3059e4e823feca312e222c3a3f3c017079e08dca9c80eb248223123e2c58724ee2bca380c04f15851b0e1e7859f84662302296c01709d70f3c0fe960488d3005c57f4401879e309483f43698b1a164468b41898c6e14b2099d66321725b52038c64f1e6218e431b8c76802f01c409983ad03ba005c1e78369225a06221b4c07102660eb40ed81dd002e34bc2c68401151506261429009160504ce0998c03079e01c43b181891b12595c10f81970a9a04cc00b8d2f06d20d8c3e881d115163474b7e815311fe34421b4c0710266062488b916d19e506260998c030266062485d807116065b4c6794189802e0a140998a8b05fe06220c6c26922cd04ce03883cf031a0da409982290b2611a490b851119462c546044469802e2ff21b4c18d00e20da439d85930e36005c23483631946293c5fe85350df65bfc28887dd24260f440a988ef0c5a1f1444284eb07de50745fb842f2e2911a690b8bfc86d315340388017032e087c88b859308d20d8c0e881530a2233b4a9283ab06d1144629a86fb09dd11a690b916d19d9070656c8adc831b01c400b8285242e5bfc1e8957480e30f3c0c6886d031a01c41e785110266300a0c6c071038216340c681db0ff906360388c030a221c043618071031a070425982230796040c25f8215042e07642bd81870a56211c26287790d1a11a40ae836f21ea1f9a234cb4516722cac599859f0c6e11a2361c3cf10c21b0c436d12d0a21218636181db00e207042c687fd9606057487b853502ba2e62361c0710a2242ec601451180e206345454071831a07041e780710a221ff489686c30b1a54fc53d80810602259a361c77b151918ce7a988e510623d5a288c1c1031a1bec03887fd079e44b4546877b03b61634040867506021d6447788eb11da1fa444a88c903ee518c25b8a7f0c6e4aa445686c280e307040c687010ffa01c431984bf04521dec4b585108c6701c452786fb079630d410f81f30ef6598ca0a8051021a020453d816111d622549a6890f14d618cc52e47fd8e0207049ab818d144e1bec25f877b0102131457b888315f11c060c683cf2cae2a32288c6fb17f202045f0957711de23ac442889523de4d340a9954717a90c2633a896907a5063698b81c10a220634601830906163b12184c071031227246268c9e83132c0c4e38188831b14440e0818d061221843bd80811b462fca0c6c1c10a221dec607877b070a1bec2c6853500e202043808675019e1d640c688ef11da0edc3f48885102a20dc0f884eb05b61ff40b185fb0471218637d8017043e1decb608c0f043e065c61a854d010221844cd8c4c90c31bec2c68741219e13c4473470186da47349a643098ef64d5c37d858d010224ac33a83090eb215844d245119a7a1c040e083cf0f0a1bec60284bd1a3e03447a9911719e906365c988f307ad06261b7815d0b1a14d48f883d90a2206240c6884110864bc4854901d224247a437f81f109da06ac217899e8e03070469e9357160907060e080170ef6049a0e0c0171a6101c600b8071119607040ee8d2e8383005c03888cb2d92049a038c8610e02005c35b8071237e22044758367255e1c6429a81c1065a21b446189af097e300cabc8bf89187153419685a5079e065c71e8a932b4a2a2a436c8610e021adc19680170e2201c4381816503023baa430c1c106ce005c38d92af150a13240934701802e230c430832d0e221c0410f8f3690c30cb438186fd1786335a380c0170e0216348df93ff11021584475917b10d91c0646381268383005c1b381c10e364abc1429581065a1c4446e821f10c21c046a948dd86ce1c6c9578bfc90c3005c1b3871b255e445c14241c190c2230c1b3832d002e1c4446e81650e063bac79b81c11f99237619688dd002e345c06888e9181a2fac7a98c3691d3005c093832d0e22087c79b86fd1785237646e858d237e4ffcad588810ac203444758d1f22f630d461548dd802e049c88b88c78ef630e2461c367065a005c1e78181050a0594381871106fe3b9a430c0171ffe2182436cc3d0ef63102430c4bd024d21664468a7a8a5b1a4c36388c3087b472486d88dc80cf137c2e985df0bb61c8c2968067087a1cda423c4c90ef628cc54a96d315611e9e10d89208f4b) (ReplayFast.packedGroup 6 0x14b400b8401024a03e4070837903ba0f3c0b1938102a602ccaa9807f026102ce0ee88a7113e42a400b81250166058c1d690d3079e34f402089c1046a130468f416381c2005c200812501f202cc1c281dd114e228444a889f21a642a42c3853b079e23743b195530e32080c4ae895918060edc5fe89c1106e538c900939724fa1bec42881630be619c439e872f0c620fca101c52b06f205e442b807f80fe08d2070c52d03ba229c10181db113e42a40928017105e038420284c118b1080e0ee8125060d02ce05981dd114e22a442486c0816703e41b681dd114e22a4424889f21a642a444e903b0b0e04942008017079e0f5c05981db0402080c9c081f7030e054c08d8633013201fc3b484c12aa60d9420282d324023472059c1dd114e22a442480f906da227c86990a9024a100400b83cf1806256c94789c1166e30145fc8633078e554c059807f24b62ff21b6c1dd114e22a4424889f2152227481d8587024a0f541eb8ca303b60804101938103ee063c0c88031015e0b4c1b680f9065a0774453889f21a61f444b78971240221c2059c54902f21664886807f01661c242b1933082630774348840081f30774453889d01f2227c86990a9106204940988c8f12f6075c64f413181f207744538131115221244508895113e434c29d812506ce437c3a283a7220256b4055913f0e021c649728080826303e40ee88a7115221240928c0907aa25ec0ee88a7113e434c0928bf32a9e300a07cc13104de077445388a910922284425889f2152227481d85870a7610041c581db270207dc0a980310a020eb488f87652ae6437c53683d504021d0c08d80af12fa26041b181870a1e063c0c88a6b218a1e4464987ab0f6a020c07c84371a4617bc2484501802e0f3c280878c8e031bf4699450183ba229c44f90a907164e040a9889d207604c4450889521a614ec0928401002e0f3c2808ca1193e554c020851b0e3208d404c87c306c61ccc37694f7221a270464a450183ba0e2c9c08153114e227c854858703b607dc45088950a76005c1e783670a02554c28d87190e6644fc37694f7221a035c68e450183ba229c45488490e8a227c854858703b607dc8698d3d0dfa0b4c3ac438b83ba14ec0928c0907162f8490c8c028717077445388a91092049460483d5074e228444a889f2152161c29d8017079e301405595530a361c6438f87330dda2fac6ab8da12de20c9c7f684f9221a008c38f86b10156437490a8501057a179c3038f42826304c40ee81250fde0eb4183c0e117a904c60ee88a70e02228444a853b002e0f3c0988081060e31846318c432aa61c6489f413183ba0f3c1c58017024a229c44e903b105e013c3f783a72702054c1be84010f0e554c35886ab0a361f0c098808921c91fbe45388a91092437c1ea836d18851f0e0e981870a564d641d396ac8c670f3c11a8bee87170e2c0ee88a7115221240928c0907aa0e9c1e7837d1142225444f90a90b0e14ec20080170f0e554c3588f230a3614ac38c871f0ee61ccc3768beb1aae36841938fed002a074c136813105ed0e2e0ee81251812229c454884907b20bfc0708a4a83bb005c1c587c303ba34d21c5c845002e1f0c42c88c51a6a005c092882f03b610041c58cef07521d0441f83d52d2e02643f78d2b0df618cc0b047ef875210042738769030e434441987ee8717005c1e795530a560e2c4234859802e04943e1882f03b621142008d371a6a216467783a907ae20fe41f8841106242a486981d690b3005c69a83cf2aa614ac42c838b813201fc3b48153071521661e780171a6a5a5c1ec88412152434c3c680170982270468c41d782c2075a422c125002e23143e1882f108a21642964845802e593c4224859802e0f3c89a95530e3234d42c98c9b0dfa130468c84c71a1a14fc33d940c908f0be462e482f879e20ba422cc9b16e234d23e1c017024a2ffa0a0c14117fd04960928017126105a672481191d6504962008125108a237c4238169079625ac453889f2152005c1e787c310b22a2c3e294631cb1237e0b4896b01c22972423c16912d6038452e896b1de607cc02883cb114e228444a853b032e005c1e788df2e06248c81b911b2582554c3c682df057a146c38c871f229e1ccc7f686430dda24e49dc4845914e227c85480e10b0e05a44228c63151a086c6a891b32a8d21165468ca123ea437a0b4c8a71152212444f90a9032e399a092c401002e23144b58a870802231442382ff019e005c1e781250f86211469a816919de1bec7a94845879e005c3e1837903e601441e581970a9205e43b48ba92a5a023445a8d3519de03ac7de47c383e601440cb87f10e9a554c6118d80824b005c1e79697024a21143e1878c908b0bfc067801707b2210446390a92e2239649fc47c38d56005cb4b812505fe033c1e581970b56137c2a487c30af60864083810d2d0a58dc17847c38a9225ac4734125a58203ac17f80cf07b221143e1812491cf16ac47348478802231417f80cf002e211a473c7fd1d09211e1e5896b0b560f3c3c680ab0d561de4742851b108d237e1e5896b114e227c86988df14d629ecaa78a8a91bf02ac453889f203a005c1e788e7237e05a42a488de91cf14ec64f8c8f0f8a5a6c64a48df914e22a442488a1112a227c85485870a760d9c8a380810d561de438c8733227e1bb467981e121f2)) (q (ReplayFast.packedGroup 6 0x14b6067845715a21cec4c488f7256e129456644578f022d1425b8b290a7e568c90c43d988ae01fc89680171b120f6465b87110a59156e2ad86750cee35922adcd750cf6358a22bc45700fd140600b850088af0f6400b8cb70e22115c79b452d802e039474f8501819e035c54c4457802e087c5f28c1f2a463062200cf4327961bcc82243d99d7a1e1426484bd0db20b6e0728f42807b00f416d8d368613193c1258f6c85b7009c296840105b6338c1ec962d14f20c243c08ce085b7100438881470456076c0b2870308ae1e0478c82db156212fc6ca42db8a0212fc16d8d928a030b6c5574457822e033c7608e7320e24c82200c1db013a1e0422b8ce314f233841e9840118b61f84252855d268e334a22bc5950f020274115854d03b6156c22b8ab1155e1bf42c98675093a23bc47587e9112a07e4b54815314d21404731963906f6176c96d92851eb9115e22b8dab0aa2366c2528d950d0e19dc232455183b603c428587bd0f7e4d1c85485511545115e04e83d308ae158c07286871b2619d4738456387a61fac47887e10b26027425285630cea0c2479986ed1cad158e0fe8d99259e1bf4983875a8ab70274832452d95e2009c5a486fd0a5a051c8df88810f0223acad4452d813a1e0451a8309168d115e33d8456807b00f466e8af117e2005c65e951b195e338c0cb822b07b229e4067852d028e1c44b1690cf1d3e054c86092348a5b005c65e8997032e08ac4ca859505ad00f601e8d3686db525c10b403d804e00f40a38d3d0f02020416dd5a511de22148df403d8a5a009c2ca82db045655ec01e8c411436065c16bd59f06d900f62ca8781013a15142d2803d182a296c61f86fd0ab6033c33a83031c1623b40a988151cc658e416b85cd0bb61b9496d82b70d061ff416542db804e02742a285950a5a2c4c51a80cf16921bf42ad87811c1623b45a38153102a19d41819639210a0b6caf686e7066a4a147df452d804e14b42b181470e0e0594582951b23de2204475849d0f0230fa2b1c0270a5a0274582951b0f02296c61f86fd019e19d4181849d11d623b444a881511925aa416d93af17be0924316863706f60ad404f8c268a5b3104a8d8b4889d714b42754557931a4ef2296c3db0e39143664c8f148a031524730910a89d73c8c1ee8fc48923005c67b44378f0205942c6871b0e062a2c0408979098a31b2213c73b0e36144429a86fb02a6484c8f28cc0882b1c6c0eb427380be09ca200c7811b390f6625f809d098a1e046668147198a290467043d78c763d121eac2250b2a3bb41df9414876f005c64843a995ae33e21c5c6fd02b62ba446a87d725750db61df8426868b18dc29f871b18f20d1420981891096047421b4365802e3392188c71b0d260c44209855686231c6c2d08637068a104c99643078e0618dc4bc420383ba2ffc57f968d0ada07944dd850d028e34dc69a8c9b03ff164c0b2851083bb005c67f41d78a7e18dc6844163ad1a32a41df856d03ca044c3c0952b026614341b1837b028e058ca3593a7193e3d146474163828e16340b2851102834cfc8ad403d845615342d281972d1a32a41df9633212e15b42ba81e5022604343c0952b02660094286836306f6051c3889637194205943818eeb009200f46318e3522b504962a494ff292d02ce37e804a80ff005c57a404b8b26455a013cd05002f009c00b807f034213aa013c04b00fe0dbc45388a910920f6417f807f06de229c4548849160e0204453889f004e293c60187e509822fe2025c01717fe009e013804b00fe0dbc00b80b3114e438444f88a9074e42a442483d911ba0bfcaaf86ab0a1205046798a8b2e5204920a0c8a71142225403f836f21c20e9c2a181a126ae0a140eb8140816701fc1b781a1002e080c0598d3503c2189c20a8741150e02046e984c11a3104c674880e19f420b3c7b0404b80fe0f3c0d0801718fe14ac9f5402780fe068400b83cf004e23742cf804b0262058c647404b80fe068400b8bc6804f005c64d807f02b60c1c3b183cf03fe0dbc0d0801706fe23040708ee3046e0f2c87d8117020607747e28fb91d6a40ac0be823f1c9a009c021804b00a63a447e380af07ca03dc3db87b90f2620e418883b6860f07fc101c07f002e231cb698d3683ff237400b8c9b00fe068400b83cf0f2e490461d416380fe161c453889f215243e40a981a1241e0a142a1836f291e2614b6983851a8a327c0b186ed244507760cd81e521dd050603f836f21c20e9c453889f2152161c0d08017079e050437b964a83af1bb4384870b0e66455435787192b1102ce1e78cef248202ca0a0c07f0342005c1e7856b0af60504877416380fe068400b83cf12f6461c1e5816321de147429587292215058e2b6857b2bb6442a0a0c07f06de14740c388bf221504c6453889f2152161c03f836f0342005c1e793a321be056c0c3862e81c3005c03f81a10d8502ce1e78233028101fe07081dd114e227c85480b321a62274418801700fe0ea40eb97292abe04962608d1c80ff0774059807f114e227c86981250802300c3e295bf17f103e662980808167038403f81dd114e227c8548587002e02cc0ed81f701ae33a4260955e81c30774092801701c203e40ff863281f30774453889f2152161c07081252e22293a070c07f03ba229c44f90a90b0e02cc0ed8aa314f502ce0928bf300ff) (q (ReplayFast.packedGroup 6 0x3bfc1688f328ab30fac31a4551884a102a27fc42f09fd14de30b869b29710fce122902d2d09099609d8f328003185431e88b711722024427826500020fca232c60d1c49111e22384648a5b00a405796992cde0362289c1c5046d119636884648a231b3497d44ff805e17bc6e49407296d111645d80a5088a58da277c03b0272378a275c6b92969119630d82a910b910f630392ec886f14cc289442796fe54bc5be44158df6566a1eccc170ce6307a1eac3d5176619ec5e643d58cea19dc5da416382c6369c33b8d8c87172b2cadd8b08866f17342ed868285b71c6c39d890885ab005c2c885931ac908462c691ef110e22043f588eb03f215849cb41d78a9a075a0eecd410df6350a0ebc197243506de0be95d32bed06be9198f3281c308c401ecf1510f239ba013c03d004e038464d41638cea19ec6c540e1835e058c01e80270f0606dc0eb8da906d613ac1d380e11e2a077402184c11cde035c6c641dd942a0684965815b02fa03ec0a58c3b1e4246147fe833705a63bfcb0e8f3281c30dac1ef822118763ff406380e12c3a45120ebc38b007906de0d7803d02b6075a0b1c1af007a056c01381a102c606dc06781d71e364ac473783df06d63a420ebceb907be0dac77141af807a0774013c1a10422009c116809d03024fdc0a3402784221e0401381a105aa06040a387110a6e16340ae8eeb03ae06bc66b42d58342084416d8f1b25623af43c085bf0a8a165477f8e6f05aa2adc99283078cba1bcc34142db9d7a15142ca87810b4a58e484295ed0dca4a1476d8f428423009c1db41af86063b4a013c1a1035e060401381470e22517c65341af82b6068475e80270f02027416d8211013a3af425284b7060e3c6c7a792b1279206bca80838188f23d0a108c09d0f023af4108838105b71a1c16d4381813a3af418383d51e364ac4af682c1250a0b2a108c2250a8a4d3c2ca9095287a3af40f483bb09fe503c895839b073e3bb40ce83e110060b7c99b8025070239fc47a82b0804f08440134307a9ca11e44da421182b6068400b837f0f0a0dac77184c91e364ac474880cf254e2a7a0ebd3b914f213bc53b41b7a54e2aaa0b1c38b1b51019e00b8c54807b00f40338c9a8167402c12a8049039900f60db821103ae058c033803d13761c6c059836306f64abc62e81470496152418883db060e44147b440b3844e0f841d380b31a690c46a3388e104a90c1e2a485ab032e58cc3d3421183ae058c033803d15fe0c440a383071376084468c83d91eca0d8c1bd8d3518ba4864434853f0102131c68643d98a920f640ff856b0ada109c20a8782884f48549b99011291a1734b2484f8882b1b6474e867b1a690f661ed85490f06131c20a90dd084e15ac2b683d9072202e4b4195ed2d790f667a883d90745109e8e3947909be50a48a980e720d202ec05c8ddd208e3d4496295850de64cdc3ba44159cea3a4419793cb07223a321ecc327068b173478643118b1a05942888d34860f019c06b8d190423019c0eb820389821e0a0ebc067150e019c69a8067007a075c033820283ff152490a92db24c9075e65f8c9a836f019c57f416383ba019e01e83d900ce058c115854d036e07fc0eb814706d208442628781060e109c6658cc326b612cc6684307884e337a108c0e504221adca2c86870ab203943888a712772035c752421184221e0466f421184561e043438cc914ea19ec23241ff836e08ac2a684bf096e129468381ff19860c4466841ff8e7650dc47288ef21b61fa41e992b714e506de0db88cb028d06de0db81d78456027475e878101ca1a1c5df41b79a0e08ac2a684a5096e12fc0db81d715520c4455041d7894a154469341b7896e12fc39d943711de1fa41e9873b082a29fa0c4d1d10245058e57081630312051c0c087110f020d120c4c163013a039450f87810d0e115c74e416383b6058c9ff814682c702743c08163096e12940c48551197e2ce20c4ca3314561c6c39d81d682c72d1465f8a3080cf08440338163031206dc0a387110d6e1a1ca2c93a71fcd06de3c08cdf0e221e043438cd7275a33220c4c16300ce06240a38711086e045c067870301ca3a7a0c4c1ff028d058e03384bf096e12940db816303121ceca1b88e5087a08ac0cb92ff192d058e0db878117da546c0b141b7828e341c0db8165096e1634688871b060d06de0b2887e80cf3af404e806701ca1e040db41899e52330c0c48cd0887b10f452640678f020204033822b0a9a129425b8d110622349a033c09d0f0212dc25280810e7650dc47290db00ce10f495b8a54887b1ceca1b88ed11921d849d786930c6e3082033c73b286e239411584a5013a065c97f8a830456065cabd86750d2a15342528781013a1694067968d1952079c0f2933500ce45e478e8e9c8423084421e445788ae2d1433d8b30887b051c2c681810e2210f43c0834515de2b9457694590e761c6c06b8a4126a22b8c2558ae6868b1a1c2c6816516820d1477a84578cea19dc599443d828e16343c084b7087a2bbc5768ae30e761c6c37d85350c6e484a21ec1470e2206040b28b411dd50d162888b44842302741a287810d0e08421a2c09d0f0210f45778a2515da1cec25b84a515c60d14573443d813a115c2968a330dfa1f7425b84a511ca28ac21e8a2e8a5b115c3c0852d044a12dc25283d5268657b49a292850bad) (ReplayFast.packedGroup 6 0x142c09480eb00de03cc1ba8cf32e061b1c50440f38b0e03ca481c11714e91b1e34682e12b4e1b1a421c7f306091a3e3768360860b210c21a889f23e60f0c2d5868f060a29ec35881e912460c745458913121e434c80e90a922e2049c26f8d97286e16648e2897b1af91a3e347944a860b0c145454843a3e60f0c547868f120a28cc481853b0cea514c421889f0a5a28a485490d3238a1ac40f489230eb2054c3a8831d0dda49742f348df89ba237cb81484392d228ca3eec593108514b62c28994837b0dec0de4445816e1f7208cc1190a590a7e14f844495af139c5a04acbad7655b255ec12f0f6d13fe14a84fe89d717ac2754939828e24e2348c29b0d2110f6243843c8e63179439845178a2e537a312c3bf0c492abe2ca923e9553006c83b45558506467a218c55508612a9670f8df695473a1c7a64aa18b262a8a54ec435114244844258895113e407444e853d0b3a18dc89b968b085103ce0798c60952b044c02891788ea31d449b34a93a79658247a14a8fa896289a53cc15d1d7e318a53bc7170fa62a3253acb030e2e289a539c1970a36149c5d49179140e42ba538d729136910a626b815d09da222421481ac94db22341d38d3f1abe55a4a114a61a3fe33ca47cd597180523a62c38435113e23e4545479f962223a43cf8abc94b74cecb88436d832e0db491d49e7929e005c4f34a1b943633fa52ac585132a455433d878918151216242847294a7076c4d34a2d843a28b2528c9a71519292e9ef8d691fe5024e19682212546040ca2587312052024c12786db1f4528de2988a36948b306c00b8b54947b15b48c44a3782ba261a518d0a925a928be0ed89ba930f261ca294a2d832e45da512c19710ad286e00b8b8893fb304452887171825275676b8fb309d23eda4ddc67513761d6486180728e0b091c122870513a9275e122938b1169274e26091c69383430ca5e47db8b0a1f6a4dfc56d0a3a2a224ddc67501ae43b24dbc435141a227c6b787e500e526d628380728b13594c44f90d3297a0202283c1e10b11136603e850687cf0f9c26c8842842b0f2c10a82170af614acb2549b1adc649024d7c2ff23491d7e33d858f0ebd154e33d80d70b2616cc44f886721a6154c5c549a983fa26fa3c4c6ed0df61e220c2c15302f242c40c281468e2f164c38b47898f12051a4d3c59323aa118a4d2c599028d0ff62a383fc933f163c9ec49978cea02024cad51f08c52636182808093132e9c23143fb8a8e0fea4bdc1530fc716643f1496f80fa2254425912112dd1c5e453889f2152434c38b49799ebe06a4897890a92e3118c911807d1142212c890850692df141c4d849699f1252f24b3c3f11b09236eb388cb890df19ec75248438e82078444548418e761d1c5cd406180c255fa2a1c1e31721150660f801716ad093603e854106de09320d5c15d0a86212c8908881237606ac395886e849b451c46d8637049a210a051c58b135101762a288f500ba028a030c8791081017602e80612065258eb7f8b8692c318dc5c048dd8df623724aec15306c6075a4adc01716f9256600b89489273306400b8b52926b2a3c00b8a3c9263294c00b8a36925328ec490c01714f9247eb128b02923753ec3a08b9c804317442f1870d004124260ed8c06882b105442348ff8b964fc2479c2df11310a3e7178f17051e3bea476c74724fd23a658883af15a1239e869884691c30ebc5be48df85ce507a46ed4fd22e12356a0a8d54899f238c26742db8e3614d437d82db28661ae4a0648cb875e2fd21d4c593075229f2463c0171701231600b8b68918713dc5c343ad802e0eb2460c3ef10ce434c83e48bf802e2e0a45cc7811a05221639d871b2b1e44fa43fc041002e2d3243cd0d32d2521c600b8a3a90d3005c5c7485d802e2ad242cc0cf02ba0842424c01717190eb61d68b4c8d8b0a1436248478b164e5a2f8c6fb0be121162c586fb0a6a46a241fc58b0a6a0b6a419c1fd046520be0c5853d24f120560068043245d1fbe2e487ee9007017cb1b47ef8ba61a223eed07103dd1f5e7c88ecb09d23e5a3e8ce791d36388c5098e988f8b0c741cf47c3833644723dfc01327251ef6afc91748f73376c6fa82cf1b691ede05a92be8c6318c46fa45d79cca3a642748e9e8b2339941988e8c84eb09d42c88f7a837b017c0de92ac852f175c7d58fa1052e39222cfc59f1eaa39241478faa8f6b08cc799462f8012004c06f41698c5e05a23d0c65311851e5e75b82c71d611e4682890a08c2f185c78a4775948a005c54e4765826e3cca3b0c15122b109d62c882751ea9021602a80848e8b2bf40a347439cf23a4413f8e228e7b065c10c4729846e085238ec235035d1c1e30190548e0334946ff45598bc20fb43578558864b518419246d194c231c403e8ada8d9b57e40e7432f865e3d6c1988ec6865f0cbc19d8edc84eb09d4724416982d23a12232c24108c91b0e30187a08d8349b410c469b8f3a0dd43e046178c2e3aa2349c3990dd20caa348c03f29b118d64998b6480c70454031905a810b00a404246338df6051a318c5731b6918be3178e23023638a2317c11d023e396a031c0630229189e70b8e0709d2370a30bc11d1c61175e2eb8e5105223f222ebc295052639322d0c2d11fbd111602f803b027211122cfc59f1c720a547b6459f85120a1c7284591ab6a0a1c1388e408ac7)))) (q (q (ReplayFast.packedGroup 6 0x7442a4814702ca35fc67143b180fe08741bb8c30871333cc8cb8c8e870732849ee8d3c833b215c0e68109002a55146ef85cd06564de20adc3bf11a90486679900119e904260e8854f014a003401f95448127091c2e882410bc61c341ac407f821201fc00b809315e904260908093833a024c03fc15b00fe10d444f90a92b5e068c545409382121df40498c9f01021c5c1c142158a361c7c8424109833a10d410a815b0212227c854807f2b5e2a2a10ac1090126327a084c19d034608540848093194206740498385086a227c869889d21b607f400b928f254a0ec441d898112fa161c4c4909f192a19b42538c96842b067421a889f21a601fc53b8080821306740848215033a024c4b68c8e842b08541c1c07f012629aa10ac19d00fe261453d419d833a1df4040807f14e90676582819d232e2c0a0eec8a70357239c44f40f382ca2f8a03fc1ab01e6024c2d68017159601fc4c293a3030e31fc672407f81e601fa0d5c093076e03ce0d580f304425c2c08440f384425c2c0798221164a0e0c049822101e60f0ca0a83230efa06ac21a889f28ba14f410a838903ba32ac66495a303c21d046e5931a871351742c3859d195a332c48f81e1089a3c7c7928dcb0712218a0eec53d042a323c64a81e103b90e0e079877d0102024c0d58c9f08ba10d444f90a90706323c47d89b4870710d422e88a12242212c44f90a9191e324c4da9223243e16647af421599a2333c6528f4b198d06ae110970b01e6088459281aa83bb267c27e8f4a835701440ce88430b0e051c0d58ad7110223ac58190eb15e503ce07980930b5a005c10a81dd130a33945658cd8842b03cc03f41dd81260edc079c09303ba0884b8580f283bb47cc25a8051033a210c0a384c70982059457b927115f106ae2c385ad028e187c56b8c56833b024c570412181260eda084c985034633ca079d3a903b210d444f90a90b0e03cc8c688ab19e503ce4c18c8f193e210c51b81468127048404985ad2482005c0498d0302420f2c0498109033a10d444f90d3215214f42c385ad01e608dc0d582150fb61d7437692330dee1daa079c093024203cc3558109086a2274418853d020621cc55382b706ca07844c395c50e820e3c48181530dda0c3c1c1829906bd06ae2b08741154224d20cec435113e42a400b8a7103ba26da090c09326910426049807e81e716b43c6809381260dd407983bf0242271439885870b5a0eec21a88e91516227c45480cf10ce1f1c67981e9246206740728d1d021212b432284671a4d0426ae4812301d60424266419d81e6024c1ba83bf246207a421a88a90f8e22844e2812115161cc42c384a71a4e12e4ae48d11024606ac52580eb028e18b495085990abe14740ce928a88cf1134233866b1e86340412782bb0d8203ac16f91d902450426950852903d21cc435681090db21b041278f428abf0dd41968fa30566094413486a3205a1f121ddc1211605077e3be8d3c812703cc1df809302422c0c21a88a122422a2c2c38c6109e60bec03d90cd1a22077c0a9815d1a3a50b40a3430586e231820efcff528de51a2090c0f30d3e0eec090837503d24ea43be873108c6227444f91c9215240741829171028e1d4454687e5019e2a8468f81f10abe1584253815303be34a4a16868d2a32344a3a8c463113a436c398838503fa005c39d928f254a0ec4346883b03be118c44e90db254a1cec44f8d97122224342539155150619b637c86ef0c450c16079869f077604841ba8463113e42a40f4875127521df43989037106a19b451a80cf1022455418281f10d4e1bb412881530bce0c741ad466d870a19b2408c463113e42a40f48751206e033c8aa830503e21bb4128824f02a60d6c18d831d152a57842f3466d88c6227486d92a5251e227c0fe8017124e24ac1d887e51076455457c86f90dde129c3118afa83bf10d444f90a90a7a40dc0f480cf0fb607c4376815306c219b41ad41218d3e07a49d480f30efa0eec4088435024210d444f901d22e2051c0f493a9077640dc1c2873b03be1cc4b6f852d05a20b4c1ef88d51dfe011473741df83fa10d438d873b0a7644ec450889f002e1f948aa852d0dda19c442881df0761214652e8a81164e442453f48358ac21cec4d38a34902303cc34f877d03d24ea40fe8385276614ec00b8b05144e2b5439d82fb131244ecb6f91550a5a0ec433881de8feb410420b4121914244846318a8d00f6475c0c381208d3f03cc3be80f30fea241467a8463113a436c0fe80170e764a3c95283b1107645544ce89990df21bbc3118ceb1312129c67442b9849e0d820efc835102220dc4288463113e42a40678aa103e20c140ef905f20820ae474c96c71f21048645487c7113e42a40678aa105f61a7c09049058e82161c21a889f21a61d74840890305a65b7a481c5870e8210d444f90d30eba2274418853d130e054c84087db0dda0784219c43306b51fd657980f30e620cb40f087f506c606c429d93b308c635fc4508147112a1cd44218a271e162b5457c863b1dc1210e11083bf284a26fc9d447f58e82078429d8463244614b44c3889d113e1bb40a9883121520d6c2198e5881e703cc04046c7852a5b7a347c26905c21fd2285c70b02f60d82182c58703ee07c42b081530d1e4552079d1f3060a229c45088a9114644843e388c91086240c38b80cf0606) (q (ReplayFast.packedGroup 6 0x7cc18a8d7f15150c560a38227030a47944c8864f1e6235fc99f407183e601c40a3807f062a10466bf8a58862b0f044a641f3828e3f646bf8b02824701fc6bf812280e3051c03881f319aa01c418a8cf4835b3fe44509121113e4074854889d2076076c298815d141a062c940887b09da3afc0d643d78c6e283454e872723d10c5618a8080876f062c2144315828e01c40f98ff9113a40ec0ed831506ee0edc53d809b044e40840c392f31ec90ede0a38ff9113a2284425889f203a29ec1bb871b21b647241138ce71602155c67584a919d10c560a3807103e60cb41db84250a623fe44509121113e4074854889d2076076c2c3899d13322bcc0ae8a0d03164a0450c887b09da06b637881ad189e02bcb4c80330f52207c3c78145862a05121dbc14700e21c6c5798a9d19cd07ce0b28071828e01c40f9837d80fe407c5f0407186fa0edc8ff8a8d23fe0204113818523ca264403843bb87e25a4479343b780fe30141be814700fe293c29885870e360ddc7b283a728450df61be8147071747fc7ec8d7f16910df60f0814700fe0df48558ad286fb07840a3807f06fa42ac510437d828e01fc7fc889f21520df42838ace86fb07842c387470b3a051c26b8ff9113a222c22588a11096225444f901d2152436c03f85070e8e1c6c4af8acd095e12a40828ac907161044b489136848733540a341f3a3fe03cc65041ab80fe12520b2c07f17e5048e7ec8ad081ff29846ac407f80fe0594642810f002e340c03f81230a92161c0d582430b6a22748e4810f02ca16b408b837d0e7e03ac07f83bb002e07cc25c82d719f103fe121816502460df407f80ab03d2137c08785ab002e1574225844d0afa166465991911ac907ce9468cf681ff01fc1be81f3021e048c03f837d0b5a0594b71873f2e0602fc07581970e9a1fc40f480ff002e1c141dd85ab00a214ec453889d23920e2412183b718de0f5c25c855318cd0f5e26f8c65251a544c22590cb19f10ede03f837d021e16b40b296e30e7e03ac453889d23921d341e481ab04862cfc45487c71142212c44a853b0b0e46f424883b70dda1cbcade8776876f01fc091837d02ca065c3a687f100a205e41fe8d80871315243b48ba92861090e00b810f19f506ae087812300fe0df42d681652dc61cfc075874d03d2005c1dd85ab153e2a6c29d88a7113a47241db8a970972154c54c412380fe0df40f9816500fe0df40878017024632dc1c485ad2dc61cfc075874d079233f445388a90f8e228444a889f203a22748e4853b06fa043c03f8017115e46fca53824302a632ec1f78b3f16ee1cbc1b1862d2b7a3114a0e81ab1961048e087801719fa059403f819706fa043c2d696e30e7e03ac1c4812307761aa488784a70a3603fc00b87050fe21d340f4859b244e466c5d488a7113e407438c83d718de319c44b84ad19ed0f5e45388a90f8e228444a80171a06005c5bb8cf901a247e2091c37d02ca01fc3f88389021e16b4b71873f01d6065c1e480ff002e1c142c38051114e228445488950f8e554c38c8a73019e262c09182fb00de31a463794db0a72538c5bb815306c6408c67b41aba51a15740d543bb80fe0e24087837d0b5a0594b71873f01d6161c067885b01010ede26f928d2a26112c8658a98857305d415c4243802e090a1d8c41f140d0e260b2807f021e005ca9a8a7c86fb16b408787868357161c0d585b283bb1cec0ee42d78b0e360a121ccb510fa35aa0b2c017021e339407fc7f3021e03fc49041098212073207fc165098e14ec0b2810f002e12d416b80ff048609144ed89df13c64a5c44e91c92a264c54075930481ff01fc10d8165076212d402883890a9214ec0cb90e303c2043c2c388d706fa1d5404c81530e6e03fc09f80c70b664bdc44f43b180fe065c10d8389292215240878179076247ec8a943b1843628941b181792a92152400b85992e4644346bc86ed13b625d41eb89ea8713059426382d700fe25ac1c4810f002e33f403f853b070a043c2c38017111a29b4ab48cf9074e572ca118cbc8713043c00b89a100fe25ac16b853b00fe065c10d90e302ca0e140878587002e3544ab481e513ea45641c4815302ea03ec1d38a6d19f2508c9388d70871301fc08780170436551c0e6836319fa005c68180170e82537420a42d78982059600b810f02ca01fc2d6810f12d61e2a0b2c7f314f9049612391e2821f043c092807f2a36059480f8147133608740cb8ebb0ada567c5e24165821e01fca8d83b1191d05061bb83e0821f04943be807f043a065c09283c3042e05941bb849f06f60d8c0758ebb03ca15ec2b685870a7605040a394ff2b3e229c9ee889d13924cfc8e4810f1e262cfc6934141a28205020b2c07f043a04941e183e08193161c06485b0824b049403f83b12a360e2467a412583c201fc1d891f3043a065c2c388a7113e42a40fa81530e625a342b6812501e6051c731959f0bc6056a092d1f30e62229c45088950a760ec403f812506c62504399968d0ada08740cb897f05ae53da092c3b100fe546c10e81970b0e0494b4681d9114e227c85490d303ea054c0e88549028e05946568caf0e76211a092c07f076208740cb858703c20edc03f968d0ada4fb41df81e1043a065c2c38747114e1c6c44e889f21b642a424b81f50d1a1424092814702ca35fc64f43b7914e227c85481f502a6) (ReplayFast.packedGroup 6 0xce03f8031028a2b143be803280630514018805901eb47fc0ef405981fe00c60ab84351142448444e8831207643f44c281e1028a1adc29d85870b3a1d049119081130e0f9c29686f90dde00c40aa812323fe062c94082cd015e0e3c11f8317104e20a43cc879b107a03d4029805900ae170c33881b30b8e1c9c39586188247008429d8157130e054c91186ed0b0e23ec4c2807f0b5a048c1878bf709e624cc0d8835b17c1055e0a2807f02ae1e7c3be8b4882af14ec01084e70e82594c9ee9223130e14b444f86ef2152055c72c41458322063c0888a7b114e2284890884b113e42a401085990b0e12ec6738145010106460888af2831f01fc5f981118a7600840889653113e2284854884b224206140c7808103223444864942c832316642c38145828a42c20c7cb03030b14ec2c4415780621d0444e883103c20b34328838e822301fc0888c02828b18dc26d853b12f1044629d80210b3201fc0a281ab114e4f7447d81112445051629d802100fe23ec91189870dda054c091830f06b60dd432787a307be3cc2091c1e10b0e229c44f90a903ee22744188741085614b2088c98711422b045f3884b22423d7a085ce1923250326ae28697130d025e6478af300eb25dc21a40718ece323a019c1f3162500860a380212732063a010c071193e051c2988587004216cc44f90a907a600cc038c0070efa00840a3818f03b614c42c385b3113e42a403a889d00e20514003874d077a1d8c09187f106ee0e1400b89cb0102271c4e681851a4e1acc998852b0e32032468884a31a3a22c40a99023011e025c1fa40c9939a1fc41bb8587121603243768c61057204441fa40078042051c2988587028a0ddc03891f30b66227c854818f03b601d491883b902461fc44e58d3d138e27349e881dd18c2107410080cf1a224ce40ab80071a4e1ab4088810b0049001e44e91c920764ed49a380f126c6113c58f81910a72001c37f86f10c4507760a2812323e60ddc01081470a62161c2d9818f11521f1c450884b03ba03242568d1083bb349c07891bd1a22033c8fc81dc82170aec08582f484031fc404f864505660ad4292826904a240b20eec117019e0bec74184b901c9063e07f8123831e1df401081470a62161c2d9889f21520f4c0a385310b0e16cc44f807f024630120c7c0810e2e00820c2d03b040a4d1c9b1844f076606440c7869c80e301c40c28cf280e3080407f814700fe01c40c281dd0efa3052121c07f1542158452a4185828e14c42c38a5b004101c601081470a62161c2d9889f215201c20a2c185028e3fe42988021028a2c0c100c14700423fe443a889e83e747fc57941459142448444f90a9113a40ec0ed815d03164a04b7a887a80e3045c03f85872e2227f2010c147004201c40a2807f203e29320a2d39900e200845354071828e01c49cc8145028e00840f9877d194107ce7fc889f0246327a0a2c071028e4e640a380711ff2227c85490b1028a051c7fc88a110962254010815323ca07cc1b193a7202d07ce0a98227039a026c11387110a62054c8f281cd00de07cc66b84e90df6330c164843883e7193c6608f40828b051c03880211ff2227c5188ae080e3051c010837c806701fc5f0402180421df40a38033151a3fe40a2889e80670084038877d125e051c0f9832d070a08040198d3c8403051c0f98ff91142448444f901d113a14c42ce871b02462c0c1db84c71a2107ce3be81470a6201fc2c3892f0b66227c80e81f315a645c462041f3828e077407f41ad8b9e1562010c147004206b40408a8b0df628ba0d6c02103e505160918a8a822304441d8402180e224bc038814704023fe4450889500420d8c1ba940b01022b54581863912ad0086040807101e6090c10081471ff2227c80e88a1065a0e1418a802122e20f5c4e389cb035900863a68021028e3fe444f90a9125a051458143159ff2228458289cf13a20c520a2c1db216226ec0a98144848702040a382010486051c7fc889f203a0d340c59171060a4e721a6c3bd028e3fe445188c9114222542988ad5160618e437d872f0e324cc4346834c848729e45824201925e06160a3807f15860574a718c02828b1bb4045c3b906b649741b0831d0636093c1fa80fd0116099c29282f705de186c9b440ff80fe300a079c76323e500ce7fc88a12242227c80e90a9113a40ec0ed8531002e273c4e88b0502ba47740c58a0d250221ec2768c4f07661bd401980af106e208c0a2879280e303cc3be807081e703cc0b2824301e6051c0b280ff14f5048e86985870df6427a07fc0ff1ff2227486d903b03b6048c1bb822707c20e9c7238cf482473fe444f901d26f61cec8b88b1281e7048c0798146824701c43be838b024601c40a3820123fe061437d8ab084030ddc0f081470d92089c1f083a71ff247fc44e889f114240ec80e884b0402061c287915f0822361c2608d9508120eea208cff9113e42a444e883103c21d0472c8f571e290e2e0918071028e1df41c541f380fe293a091c0710efa051c03f81230822051c03f8c0300fe0ddc11383e1074e346c6024185a3fe59b45584071828e01c40c2901f191d061603881f302ca29ec6798081044e01fc2d6818523ca2644499864f0c723cc218ac3d7035907ce0f98071028e076c8558af283e70594038c14700e203ce07993a72cda327a038c071028e))) (q (ReplayFast.packedGroup 6 0x28641780eb13ea076c6a583a7206e161c7f9889f004203f40648153014202a436782b3056a0b84128839b063a3892054d03705ee0bd4134826705760af48ca831d06361a4c2f3870b011502863f284c12681019603280210b0e02841b180a900de3d2407e80f4815316b4010803100ca01fc11880a1077256e40ed80a901f242cc32789a71e6228ac31d8a22815316b4010803100ca02841b185871fe620bc5dd889f01d6054c05491f3019a114ca1740cd8b5a1352054c5ad00fe08c401090b301ca0f346cb40a180620ee42d6807f00ca08c4adc8021021601bc05496b10a8e06d43c186b1022203347378599221250b447180cf0c920d540508273144504461dc95b903b600842c38ff301fa032444f8153215250b42029340821716b403f8065046200c41dc95b92462076c01084df0f061d343589063021603342cc893d0222193c7bf89a7144504462cc854707f25c6c83a86490891042e79185871fe6227c854908f1c61019601883b900c903e61ef80cc8197076c2c380f880cb019406583752dbe161c1b1806f01fa00841ef80cd0b6a227c09c90a91cde42c416781531dfe1f8c6ef40ffa06e1d3404b906307e903f629e818b0b5d032e03283750196193c07e96df07be38c47988295038103f60ed85871fe620bc44f80eb215203e61ef910281970084018806523e6032c07ac3df2166033634384571e65032e81b80970e9a16a40108363105e2eec075815301960f7c09f40cba85a418c2a391c723d60fd48ba834707f9032629e818b22463fca034c34908d213e2032c031004216b41dc923107c21e0c032806900e31c248884069a462025c35883b900d20aec15e85e70e160944085925c80d3025c3a690630d62137ca1c893d1d4e149403482f1055a0944357406984ce0a748c9802506c2276480240658b5a1e0c04b874d00ca0af4034917500e24cc437586af0e160d6c1ac81532082032c32640718a36453c3858070812f014408281ac80d316b43c18065012e0c7415e82bb0d62179c38580c906c2054c034859907fe43fc065c52f0195032618e86b1057a179c38582bb0e9a418c01982530a32147401280fd027a01b204bc397057a0aec358874d0b52137c170826d2b9a006428d914f0e1600cc1b0809721fe11cc1ff8400812f1664034c68721223d0a032c5ad0f061d3483186b109be50e41cd893d063a1fd403282ef05e2040408286af0a162f62032c5ad0f0616a426f806505ea1dcc35780690e1614bc1b081532672031c9e54071adf60d62019c3491bdd00c601980311a3a01c4b9588a680e333cc019c03301ea01c403f93dd17c100ce07a874103c201c4018853b244614b423189870dda227444f8153106242a472c803306ee10ca019c5ad0a76261c231889f215239642ce889d02a6488c37687410a5a01fc04b803308c2117c3ee8dcd1c0a0f7c11884c724a1025e07c803280e301c48fe80c900624f741c18c9518a61df404040718042025c2a480cd019200c403f846319d2227444f88a12152225403890b102a603fc16b8a7a81ff1bf42d684c719ce35ec8f28932812f032404b40cd819200c46748c8f08c6227c8699579010103260ed803101fe03348fe818501920444785877d151904468fe877d1a3d03261bb802102f2152411389910e92050482683a71ece1bb406440cd81fe0334231889d207604440ed8f0b14f504461bb8021044e215c0c3818e81ff00c407f80f50efa263407c8af881ff00c407a874123fa14b433d8d1e81eb2624066c03119d1032692595c50a06239203ac67308c6227c85490d321621d643768074812f05940ed809680eb054c46084f8806701fc5fc4031819233cc066877d019200c40ed80330042323c03a8af30a92229c37e889f11422ba404088951096054ca168f6319cd033606680c919e5033606480cd232e33d2066c0c90066323a064c0c90efa0332064c0210222152406480310b0e03d4a1681531cda43e207ac8a7114202046888895109618dc0ab9380819b00c401991ff070500c60b2807f180600c40918020806300cc01880210b3201fc47d93dd17ce25c45604033828a033407f803301fe033407a814481ff033403f80310fe6304a066c0cd0062294c010859909ee1bb491188a7113e42a412140cd8062051406680ff01ea2c440c58d4d132503fe06680fe828b051401081910b3213dc3768179285a152427a83ef114e228404094931a2106460a280310042166407f8191167a264c07884a31a4d064601088a711422c0c040896f1a21051601080cd0a92016404088a7114200842a481790b3213dca1684f507de1bb4a498ce6819b00c408b807f0b5a08c4064816515e610d48ee818b11420e9c89091d72b7224ca064c0cd006303246798145019200c40d58a7b0a76594c44e819100e2465c3be8cf483570514064803114f614ecb2988a11096225444f90a90042152425d90b10102339c0a98f628323089c29d96531142225444e903b004215243c48179236a063e9ac83a7028105160b280c9804200c42a4853b028a47fc0648a8b03be14ecb2988a11096225444f90a900421524064858709760204688863721f2055e0a99326828b01fc60180210062048e2a480598a760322019ca610efa3562018c033006201640a2407180e21df4657405982ca4774260877d2bd5) (q (ReplayFast.packedGroup 6 0x3d4436d82dd10390ab636c8f4282230cb408841b3982e005c5a8406780ce2d620cec599288e13ea0c1c183033a3eec19c8fd0833b060c19f83311f85063e84c82df027d060e77a8edf06663b92092c0810cee19d468e410faae2351c33a8d488213495c54a40fd88622192079c24504824f2a071c24504824f2c7a885d10bbe1a24243897f0bc6511c7cc92cb04e6406a066c011048a4e2a04bd38f04aa0114680409380422da2028c1cf039a06541ed91508047479425f809d2442340200fc2b32b420ab200cc0812a362df400f821d16d20064011837b16b235dc5c640238022153c4a1818e803f004410e802302b628b40a383772a5a263c092401981e616b400c801f021d008e00481972a360ddc44881750d92042200fc1972a36007c1bb889102ea1b240ce401f8022065c75d856d2b3e051c1e182172a360034007800b06460334388927302a63f0476180450fee4e3c68040198022007c00c81972a3606841e18ebb212e085ca0a856d019a0c8c011854903fe01441bd80fd16ba0c22028c01106da59040d940238022060c3888f991f823b0c12a401f802228b41bb801f0786024c46a401f802200664aa815a8023008c00f8019002208d44d18017008224fa008c7310021007e2048010803327d4008c01100460144259878c8023173c00885dd0d0200641f4801f01c653947f5809681c71e34011c011004617742e7868928f2025c50a894f2dba280204bc01907d24a4c7a1401180a2004400f80e3012d008e4e680231289025e00c80510bba173c04b402380a2004400f802328f2038e25480de8047006402885dd0b9e008c04bc59907fd008e03f80110bba173c3448f4304ba01ecb6e896480330fc404b801700a212ac4a3809713e6038c1fe83f1002e0044011801f00320b344a8888312950ff64ac83f1812e01441f485dd0b9e0ff44f78a0f08021a2450287812a1a116c48e966901a63a8425583f113f50ff61fe86332e3a0ff604b805109620ff404b85e10b9e1c342ee845b08021a0450189170606541c7db440193e6025a1fec45d0bc2173c38685dd01c61a04a838fe681c7102404bc051012e038c1fe841113de27944f086fb0b06277425684008823005c16683fd12b2100402884ad01c626ac2c189b887fb0ff4200c0970f190b360088023003e00644a986fb1295038e4f380978822253c07184290bca025c3c140e38852107c20880e30b0a01442518951120e0b344a340e38852007c00880e30bba173c3418411080110a620f841113ea014425683fd0852051c9488948885317842e7870d0022177400f8915126e0ff4071868913e2034c437441f92a6104601089bc881312c40284401920e2544837894887ff5634253868287fb129c028422981ca08a478a43ef825a02d4958938d06bd0fb69198f331e1e22b478a43eb820a04fa1b5c36b0dfa23421d7c3af11da4a521f3c2bb1bd10f261e488de87af0b1c7c98f970e563e3a1ddd00b04aa4e3c85a804507750ec61ef83b08777340409f82df13662a941698f32876f14ec99c43b18ac65b7a1c5c73b0a590e0e7a1908b1ea10df609e844880d30d2c034434da082193218ac60320710b5e90a908c859f166437942cd8cea0c0c99e428f851e1cec2c288e1059314ec9fa939e8573009c5ba428f97a22dec5ce8bad0b0a45f480994948487139ca71824281eb03d45c742738b324992121cd9513863692082c1051a1508fe4b38d90840b12fc2a68c7518f632249ad84b31901032e80080cb123508060188b6883e728ec03f8a8683bf2ad403f8afe821f34dc0878b8e831f08740c741dd9a6a00c45c641c196f2008466d41b3ad0643ec19e41ad811a234a0d5c1ab0a52107c45a41ab88b212842bc86c083230efc0c5418f877e0db20c5c93b006218d20c2c3c10f05028e5b38b6516be2d8c05186fb0ce654120b2c74d20d20e820abc8f3027d05162c691710df61d0497541238062009a088c77f01f1042e1bd8c5c81fb2ad41bd8b5881f316b401340f5875e2d32066c49f16d5028614780a11c5a0a5478040cb976e2f3c3398bd0819317341934015802a0c9a054ca17114d02861478289050e38ca04acc5d00422d6203dc07b00ca0ddc01080310efa0ee449780a1012a05e4a9685491ece0d841ad83e9040201a2050c1790a9200cc04ac6ed03b646b4528407b80ca008401885ad23e61d342d48549125e1ff449783bd06ee05e4a9687f100f602543b4852b26621acca1740958e9a0254046809f07ea173c1f585e107da0144b9186af293101ee35883bd06ee05e4a96854900661c2438586af080e14ac0e98ddf1bb20bc415e8e0080670d84019835a80cb019403d81db0efa2c1405089a7144d02860ed873b1ba61f9a03dc5871fe6227c85488a101420d8c07e83750a7a01943be80a900f60f4c52e407b912a0d8c03d93c10d8e1cd2054c5871fe6227c854836301fa01bc41780eb0195028601881db0b5a352c1d39037105e03ac032802100fe161c1f0823113ea028403781370192054c06680a90d4e1b2c7a18d0104a20aec1f990631d4d03362c3806f0192054c07e8ff3113e434c3f293410fc6377c1b089251e8502862d6806500fe076c6a583a707c208c401885871fe6227c85480a11f4207dc16782c505a63d847c78fcb0982527a050c0a10b0e3fcc44f90a9211d) (ReplayFast.packedGroup 6 0x8b404e80190f3a193c78b801f059a02740a382fd107e2f3200fc019003e008c04e879d18c1008e00f822d000e12fc01187810d0e2d1422b9622804702740a384bf003e006404e879d0f02057426286870c9e012c1f480232082240417e823f1ddd012e31c863b1b09008e76a890107d1007e00c809d028e001c00f804b00a2008c0ae8b0480471bec8f7888711021fac47580231a3d014604e879d096e1e04327808105fa18e47d5404b813a1e740a3800715be057437d9171110e22043f588eb004612fc63e402383f615843af401f813a006405181468033007c04e8147003234f43c080810cea001c37d88dd093a4ecc47588952552131459640198f02020404e8147003e08b41f083a700320efc01183b902ba23e40904023800e2c0a00fc22d07c21e0404e8147171e02045c68019874e19d42c5967e800f0044113801923ca02648538153003e008c3c0877d000e0ae436495492b7205bc0a383a71d56012c06382111a69001e00c837b10d6007c10082270032008c3be91e502a65524adc892f000e051c1d384c70982090a025cbc920022f2a011c01906f6089c01183e1074e47940a983c10096153426284bf013a12cc8d38147030e014406593d117562ef421b8bb480a3004400c804b0a9a469c0ca84bf0d0e479404e84c5274a0dec11381ad013216942d6802307c20f041d380db214e009c1b486c9020a3aac0128f11017602dc2dc8f510afa044439c82f3053a0284087805104510286063815303c208a40fc87e110620e3416380519fca3f7c75b8e5309fe3f6a025c01906f6061200fc32d2d42007c3c0877d0046131c091832d17122d341478b8c804700641bd886a803f00641bd809923ca0cb400f822707c20f0416e8783097e1a1c011401980a202040508c610096028400c837716b2310c37e849d2d9623ba025c01906ee012c04e8711028e014425f8687098a193c05080b3193e311c6249139010102ce32787031fce06e47f1404b8032028408540199eca0ee402584bf0031012e05081908033014404e804b0031028e1b1884480a31304028878101420252028c0510182028c2a4822701661b240bc80330e160962051c2271e062efc05190911e8d03060288227098e15243c080a102823d1c0e8935f032e062c27c892f018105061a281791fda0044028854902f2038c0b8951502ee1fbc11387df0f0202840c59069028200441d1902f0ad61bca0a0d247028101460088227098e15243c080a106ee038c0a6805126be0f6c1a287a7288e062c27c9265038605c4afc856b0ada0e9492383ea80a300440a6854906ee038c3c080a1044e0034048817717b6062c2a4834500a2398a0a6c0110a920ddc18880e30f02089c7a88f43017243648e390dd01ce424439b8bdb008e50a40ab84f92bda0534879917481473c0c0738bbe8033089c1f083a70142051c00c877f014500660508b61003221ac0c5404b844e0f841d380a1098a12fc04e877f028e012c1028c8c80971bec0258c8b18fa290463b41578142062a0a0c22707c20ab49e18fef0166340418489fe8223089c1f082e50d0e089c0d740db8a2a148c0ea40d580220592050c14104de028432780d5097641b206ac2c905020ddc13780a1216a3d0c05c81412c420b041138141050202841bb826f0c9e131404d87830a9e152c1de80d50f7a014206ac01101420504137822705020ddc85a864f098a026c3c18efd0bfe18043a683bd1e86153c2a580e31cfe051ca9e80db20d20354366839e81b73d0c40a80dd0086020417e945913a90286164828106ee050413782270142466480587f704aa4e3c98c8045031e0ee409f8aa505ce4cc43c184c501b63eac1698fde81b709bc66081110599028600882c905020ddc071814104de055c05c80db29a6028404d915909ca06f41f48cc1049651ec7a643e99eda16847d540a1844e02820abc2c905020ddc0a082272902055c137809b2cfa3302166c26f16b9036e00882c905020ddc0718141211202e416680890122456483484e507d20e6419080db1bae2aa206dc09b087a072c0e1837704de036c6ec85650b9213d43898dc5028d0b36137889909021a148e542c985020ddc0a0826f012e37749e58f51059a0b242cf80db80220ddc071814104de02240de8dd909ca036c34242c984de0a041bb809702824f2c7a882c9059b120483642c984de0a041bb8097154651eca41428184de089c16480b30d9209643048603059a0a021ddc2c71eed0c2605f96bc8503236409c914505020a4c13c8e7b05a63e1a140cfab05023dea166c2c904de089c05986c904b217243018dd9052d0b2611383e102820b247a88f4301725af42e585d3017209bc16e881d0c962dbc0e684bb21210b260a08687097e0616113818507c105061378227061205043648377059a09642e4860907760b241e1826d13a63402164c22707760c240a083770efa09bc16686c904b2180c2e586092c3618348208f67074e1e0446c8de101360ff468084c1207e5af40a3859b018615f470b955d07e2054c5c482438b02090c42082c887fb0c24113814106ee09bc16686c904b2180c09c88d887e3051c00386fb1a690eee497830984de089c1dd83090db20ec21f4c01103861d821e1c5c90b960b04009826c86db441401880f581ea2df2184c26f044e02cc1f082cd8db2))))) (q (q (q (ReplayFast.packedGroup 6 0x114e26f8a8508660114155844f084a148c20f92dd05f61824a3885111b7e37249f282f30d2236b2219c44f29190ebe31882ab89be14542298e2b055600fc9e2825527860e9404f83af03a20a2c14280c8875f0ebc22c84571b620cfc6de42ab8a2a147c22486031c56114c27184df0a46097485a82ab20461c4c26f86270e0210ca22cc3af1b8e0cfc70d44578cd60b4c1d78dc1067e37ea229c51f0a2a114c8f6844888a7113c09c80e4889f12e42b88567089e122c21b889a889f120425d844bad8e107a21ec4371bd510e66de8db30e5636e221bcdb5058a37d2219c1471636005c55d443184d2573a215c33f1cc9109e1628f9087fb21845d880d3148504c690594810e560f7c09843fba29614321fbc25d06ea09621f6c1f9028d0f9e36c8686875b0f7417a43ab804e0ca47e0434d86be3f04013417982f257ea190cf510db24f2c9e68f5085b70b0c69042cd86c20cf401342c389121a1a12bc14f065507fe7eb82c31f8906c6b42857c8247148c28f84e507f901b628c851d00d90386304804904b103264628b6c804f0d343c08026812f1974b5e409384aa095c00680c8804f048c0708027242a025c0ff839b287220940d88093075506c61a681b107ce0f82049d265012507fe1a680e103fd009e070834d03fe0b340708f510d964f2c0918027022e0e6c17882f52cba1eda166c0e1069a3d4436586d52796048c013811701c606c4aac82af00be00ec05d83b9031a0e6c7bc82f50642043c96e41ff87ba0fb2091c34d0efa048a0bec48101c90386013811702fa5b1c1a6877d02fa4854070812307720eac049854903fe16648ba949f104a0a2c0f1d25f2b3905f60708027022e1b647a183ab0706039434a809282470d340918b688127024c1a640e1859a009c08b817d01c205f41a683ad03620f9c0d5937107c105f601381172d8e0d341d681b1059a009c08b8231242a045c1f086db05c60ee41e682db007e55949e2825d00361efc0be83fb03c50f9e16694bf004d0eb601382cd18860bec08b82311e290eae1a6877d05710b361668c9a869b23146484027918a3244535877d16d2009c0038ae1086a327c44f87e500950b0e3958fd280bb165402e4011848a004207fc3c701fd05de0228176831b17640c6402f805e0b0a080c101284d037678380dc85af0d3416b41a3848a068a00cc77f00310e760228abc81f7418c07d4177865a2052030c177034e2124030839d0756005c4b143ab8ec6005c1e783a72136109a1cec3ad0e7610ac1d5926a82ef018421580171092163c2188177073a1bec29a888516d60f9ca9b8b4a87cf153410f819721360e9c1f3439d8b1e005c5b98b950dfa42fca9b83a7213624e20bbc39d022e018425e86d909860fdc0bb8ebd07050fdea7283f7209a3d0a218c42b10921ceca9283ab90f223da1cec42b1092018400b839d099228e21cec58f079e1bf485f953707561324498911712690186030885c834f15142ca84bd09921b6426181a71ea20e747a1406190921cec2158017099228ec1b780608857005c25e8b828853357403e8b18883f37ac208cdf5058e3842204cd01271a3d420c6c5d50b920632200c2bb00490ffe42488b887fb01b401243f5869258721f9cff1271903e63bd80f887e3376c70882d11be90fae02d80cc87cf3274278900087b7394c72482d11c710f5e03c8a46878301fc5ad43bf80aa201485043a381760e8a1dec63f2b290ebe6d98df11c05068e30d81a2874b0a94805436786ce0e3667f838980fe2dfa1bdc0a12d5d0dde374875280e7005c0398d6c86d7169c24c434588fa4032191c0a12b990c4600b8b848613414c303868885cb005c55f42dbac120b7400593c3055d0b3603f8b6882b7182483540b384820b3411083bf02b602cc31242cd89821e12164c355104a495a161c5ef085e1552156c6d305e509fe13f8f7a851f573c178428b89f2078a140c62f01be02ec05c83a084975b9c01242439bd637d41618dda847f0fa42409480845b55543eb82c710ee3f6a114d07109764372113c64d05ad08463108ef6840b0c4c4158372839b0734aa083d704033f2c3958fde83f718bc99a96e483f33884aaa85d7058a3b2c2748f9083c707440a341cdaa8221b47d040dda78e18346ef81cc8167037405941d5829e0e5caa2832283a355542eb82d31dd23f6c2748fe6837b078c1d741b99e8604ec0d5408783520a2c6fc808683573ccc77f82d11e29068e3318050802300441f3419180224efa0c7c0110355056e008815a81170044045418580220e220b8c01113ad0596008868e82bb0044539415780220fca0a6c0110d8105060088bda824300445444111802235e2087c0110f95042e0089312820b004475340fb8022149206dc01107e9032e008866e8183004432f40bb802241a2059c01101f5028e0089192814300448a7409d8022445203dc0112059019600888b480a300442f3402580220092025c01f00470064101401f8032001c00f8b351b1e2edc6ca81a300fe333403d8c2c803f347400f80191a31007e00f871b0e760dac003805100962d4493d8023028d012e003871b0e760dac028804b004101465c180651929012e5fc80238022210a00fc00715f1006600f8b8f0f02007c04e80190f3a008c1b1814716c6012c5b24023898a1e04011404b8b160b6a011c01f059a) (q (ReplayFast.packedGroup 6 0x1e0a0f7cf511a02533ca68860d0399038e7d68fdf0d7a3f92059ce9b23163eaa04bc35f01c5012e3be804a8033074c1b081d303fe02e412281ab1b9e0114a46938d000e02cc6e881ef00320f84b5e80970cca199c11490f102920d72114c59902e60e54a3b401981724e340038019291a0d3c0c0820283df074c0ff81ab291a01140f7869b07ee410412a8f070fc61d120f7cdd103a607fc05c81ab291a01146e783e12d7a172c2ed866504ba07bc1ad83910656053c1ae41ef83a606ac0ff80b907c25af42e594cf0cca176c2e98dd1048a5234022938d0166373c135845507260b740f782b304521b6c8024097812e5af47f781aa84d707fc48c81d283ff074c1b081ae83a7040401e84731df104067998f1505a639ba065c3492459018e080814f00da018c0228247016e00942bd83e703a60fd49ba947123c218bc059808b03dd02ce06580b28203018c03683e703a60fd424496b9090e18240a3862703fe0b6c3be8781020107fe2d285a9020301b41f381d300c60fd424496b9028e01140809335025a07fa080c06d07ce074c031810126ea51c48f083f5048e42241cc808b2d8d04063c186cb020107fe1f3848715f90406031806d07ce074c1fa84892d72121c1d6874480c7018c1ee848507ce120c1a3810109c60c7437481ff1ba25be2080c063020207fe1ee83a707f504061c8841680c701b41a3834307c21214820804d07ce120c1a481d3048e07fc830815b066e41749c386591b6e10f4184814f065607b405d81e900c61dfc998851b221a412404781010461018e21e8db707c21e0c3918019094a16f403182f483ff01b41a3848507ce120c0e9877d0daa1e04365867d04d60c6c1bb948903fe36dc18483b1817a0bd20ffd48906865be42d581fe863701b41a384850efa1b543c086cb04d60f9c123831d021e410415d818c84d70f9c33e834307c24104026824707620c7418d810f004a1084135862b056614ac046810500b64a8411843b187ce0ddcb0494891b6e11c40a783b103dd121603683e7068e0db41a481d3028e07e4239c6d9270d105e195801b2c110db62cc841683ff0db40ff4347868e119e36c8336868f01b4a0d93c283a74f1c373834b2b8248540ce406d80da074c9e58f4303ab197436c928483a701b40ea846703a60d1ca244467835607569ca84811ea2534c1f881d507320e5c1ae445588aa119a0eac4811ea202e41f894d307be01b4373903f210e420cb4281d508cf172c2be85990e190ec610482f483a70f849b8832080db0ec49e5806d07325a1400d869280db01b41f384670762532c3dc8344839f001c0da92b1039e0f7c0e94467864215ec2b785750ada0e5cb7c43b180da0d8624083e6837306e47f3406d876201b2192c74d2d0906e67b982d11f6101b67a8832507220f841cb83991e8602e41f894d3048e06e40a58043256242440128007026e04b422e84851566166487f851b00da0b84998804a867b3bc414889ac83730f841f894d31e8606e42b4847309f616fc0a3833d06c2136c23381c083730d8419e83f129a615f41f085bb193612cc5b4807f037208c2259cf4307e2534c003835d01c90c967a88f43210e176c19242739e3609cc7ac4023804640d2184c4710611078625981e1121112ce2a18b4e867300a40414211853a08420c1c18306720b4c2598ed086730ce43f644db804e020225ac061149100460f483c520c600441d041b79fca0b447b84181830202e484885990086574c71b80ab2bbe0f1c0db44b389660cfc1988f9e89673b641998ece86730ce474783311d290ce619f83391d150b2e05f80b5059512b630290890cae0c8a255cf2f1e6a38c47988f1509fe3aa2254c2f320960bba02fc05b00be0bbc91582f6893f19643a944999f420ccc7cd44978692074c24ac29b1bb10f562ad801707a912462df955288d3049c5c344678cea1bec7f341ad8fe20de40d6889101b5115e280845688b70cbc1ab802688b335840788c1688af28fc0698b9e88a75b1c38e444f8cf61b42224ce9d0cf61f4221cc245057a0c8a21bc87114bd10ce3a68786859b4ac4166441186b2009a1e0c235078231aa207cfdf14263f6a1fbc04507ed0cbe197963c84ff392413f8fa0875f3ea47248fab14263dea1aac05b004908ae26f8deb083e103c21b4123845e131411940e185ba340201bc03709be4164070822b08f636d2070c03709be11e482c40b1802e2ed201bc0b1006e048c07082ab845636d2091c5210a2a0aac01b834f06aa048c28f8449016210dc6f5844f04a20a6c21c822b08b21382115ce5d1be9048e15580b1086e37ac01b834f0092113c120857109c6137c27285230c06068c12c8645024605fcb7e8e3f045613440c88bb88247137c27284c50f1a001c0bf40b1806e012422782410a3e1454058841f2ab602e40978139024611241cec29d29a102c601b844f0a3e145405884491b7604e4aad91aa816300dc070844f04823754322829d1e7e0e7417940379bea0aac229834b08ae10cc6f583af082209045cb823d28e2532414d8dc31c0e38346fe8dbf1bca00dc1f2814301622134727443388660aaa22cc5110c55115e1558457086710cc31844578556114c28a851f089215cc30682411b6a107ca678dd5073a5c32229ce171bea381c1d784251b86189c2fb803710aa1ec4229813b1b9d) (ReplayFast.packedGroup 6 0x3d440769487271903b605a82ee81bb0f7c7e5801907ba3f5403c8f851f5a09e4015876f0efe1d8c1e78e111c2a3a7468082e71d6e046ca57880b101220b441c8819076a0ecc18681fd070a40fc91580c30afa037400380ed171234d457f80d7028a269468c40ed870a00c44b48b8c81bb08c40d08373150e4f74545407981ba01e4015876f0032384470a82e11ea211fc09d83f280f301e406ec2e11a0101e69ca801880973d4420882f480570d1c3c180238efa1adc1e78cf107be00647d68fcb07ba008c0258e5300f203747a194c91fbe0a4c015829b1f0a185473b40dd9f5a04ac0da803b01720e0ca648fdf05de0a4c14d802a80f3012c729802300f200641ee80cf1d3a04ac0da80b92aad012e01180791f5a0374067811d1d3a3adc07286db13f202d422e840f0096102206ec3df1f963eb4148806f004601e400c8fa50d6e33c43be8e150056037474e80e501da008403f80310b3208c41de854906c21ff4113860f00f503b65558aad0b26562c47787e903e207dc72c81a903b62a44513951b14ad037601186b719e22a1c0638d0107be3f2c7d68291004601e400c86b719e20f3c03f823103420c3440d87ad14220ce475b805500970b7c7c2402b94d2299c1c58a628047008c35b80191f5a0f7c7e580790492037415b802b1d3a035c025402b822e0f3c063812d026e0b6475b8e53102e014c14887e9061a07c440d802b03524b5a06ec019019704ec680402387be1df40368f511e86008c22d40798efa2e3c35b8cf1171a0e2c5c44073819601cc00b80ef1e8601e475e8cb70e2202861148fe680f3032c0778f4301da01cc0aa82bd0d620f1c3bd80f30a9a1d3403c80510142444424881ad01b901e600b82510c1e18344668fb11d0a033c03c40ef802e03b403980cb02aa0af43bd854d0e9a16a40778687075a564c88387b9059e482c0ac8397068901e603c8a9e82b332dc1af835903860de42cf94da82ab15343a68d0127961dec1e386b1066e056c1d0839b0ef20bc40f58327068614ac24b40efa93e12f49c340cb8b521d3403980ed0a9a1ff40728597097a049c06581550172037c958804701de0fc4b74862681df16a43a680ed00e6055405c80df008e03bc95881b50a9a1ff40728597097a049c065862f002e05640bb81b90d6a1c4420e849104da233438f845d0e1a17fc1d74177996e107446688bc82b303bc05c92b10b521d3403980ed0a9a1ff40728597097a049c065801708ea5ba432e8397220e12dc6a7835f11b632dc7f141558a9a1ff40728597097a049c06593fb0c5e005c7a88243066e516c24384752dd202ec0aa841d02ee136c53783032aa90556466955481974fec31796c7271a01141d18ff101962094115862681df01cc07285970e9a16a40be80ef2d8e4e3420f8ff081df05f40d5407381e21d342d4823501de03949fd8dcf00e6055424484750cfe19f47f8837b271a0e4c210415581de18bc83880f10e9a0f1c06d804507ed01ce077862f20e203c411a80730e9a0f1c06d8045035501ce07780e508ba03c411a8dcf27f603b43a685a9066e1224a2d84871fe257ec0da80732632101c3028afc81df1e3407882351df203c4aa9871f0e4200f611a80ef007a0404087949e81e303b400b8c35071903be1208245143903b607781fd045e03b400b80f10b2e115c8db40f181de03b400b874d0b5203c428a85450d8a340c0ed81fd02aa033c11783d31cde1fac072945b1fe2037c47884bd008e2bf4ac8808082ab005c513916f153d03c607781fd045e03b400b877b01e2289c54f8155234229ba078c0ef01da1d341e3903701e1055600b8a27153e1dd433a93250be21a1c9e68479150a39bca80864d075a2ada078c1fd045e033c07883d501ca1a1c73840f1819e07f41178017094a12dc737862f050252a401d8ea91c6203c421440ef81de16fc07640ef81da005c3a685a9079224c45638541019e216449c8e6f0a8a1ff2076c929019e005c11b83c90e9a16a40768a45158e150429e85870b6626246e78e6f113e305c8548aa103b20d72076c0171252076c0768b21134e2c72076c929019e005c11b83850ec6129c4f689e91ae614f400b9339105e47740aa815901da03bc39244a783b6033c00b8aa11cde1f84854878d01ca40ec44f95e3086a129c6b34041879e08dc02081f31261080e101839b0cba40dc3049387293e0dec239c4bd0f0d080e1cd81d507be11cc1ac41d5a78e080c0ea93ca807b08d401e44ad817202dc6ee824308e9080e9e3820306411216110801884071814122865d075a1a2425680b9256212f4101448382764572210c23522b9105e3cb8eb28823011499a440ba3da4dd47ef8fab058e3e4cb6391ed02763cc2166c2cd1ea10fde11a81aa859b3d0c05c83f129a64ac41a6907101ca12f416683f708fe02e40d8843306b90b361668f4287f75a0c20842cd9ea202e416683df87be00621fbc39706570cac2ed82c084af16a481f82570af9061e0c38bd713ed0d5601d80b506a90dfe0e2837e87eb11ec02395d881d30b04af8903f01d10eb6302959287230c0c9dc81b886ef033c74e4361870650a47a143478b7e006218ec4c5097e102a07dc2b304d20ad4128807b01f5060e1ad8183004d0c6e4b0808086130a946ef41b1a07e06c2135c04b0cf608047f342299f620b4c74f41ff8c7e))) (q (ReplayFast.packedGroup 6 0x394a014c0051fca0b9c00180051fca4c9436994031a0211ec7ed82eb1f0a02d47d682ed0936134c212845d00563e940148fdf081e17bc13e8e5300020d54a51830b03360794a0a90ef013e0f02014c003000a3f9499286d3280611bc23f849b09a600ac7088e150c3610ec2218f33046a0824106900f206100160578e531f5a001408f8e9d023a3adc02a804500064cd2002c02b0106000c21b8003005629f47d683010056000c00286db0ee900167d680051f960f447ea80af1ca6000c7ef82b305d23adc27f8fdb25720382002c0af1ca63eb404180550d1a032c15382991fbe038c7c2802f21421e447ed8807101a005c3d987cd0f5e05dc09692151d3a1174196834f0052021406c8ee9084a001482484e702d5032e0418003005610da057c02b00aa02bc68080cb000600fc99a40cb815e015498f804b1f0902be02a8fad0d1a53247ef80e3015e0a947e580cb0e563f9a065c055007e0adca648fdf054a3f2c14d8f8501963adc05f805b019a184c00193c7278a3ba4196834b1f7e495cb4394a3100e203c171848d104220f47ea85c306260f4446540cb8c26020c02a82491c1e384c7278057100e202c40788091042224c41e88190e563f9c9e393c51dd20cb41a58fbf02860c4c18b85c10b8a1b84a5b8d0f0d321cb420981bd019622243e4881311fa0b64a92811b0619032e0d28192815f1a3402a94c91fbe00fc7d680830006096412a85cb0bd218347f38f33015e3adc0658f851c9e203c10088931b5e1094a5b40cb80960152057c05b019a57a416f82e30fe2573a041c26f1f5a020c05780ef1ca502be02a80831f5a09bc00180af0d223e1413e80ca815f02bc7e581cb04de000c02a8083008a22ec7d68e111c2a03747ef827d10063e1206ec26f00aa534404140af9f5a0a4c14882791fbe037472940839f5a02bc72980831f960a4c13c8fdf01bb0a8c7c2408380aa02bc72980831d6e3eb474e811b08a23a747d6826f0006377c480904105f2402c0e88a850fc600ac22b40af9f5a09bc02a829504f63f7c7c2860326c20962041c0831ca63eb4137829504f63f7c8b58f848107015413780831f5a09041aa80af019753447ef40af800609bc01f95e9032a016c052854f1c22385413e96371f09020e02a8fad1a020b7c7c2827d015d01567b780550106032c729805b1e8609bc7088e1509de3f7c13b828d01ba3e12065c2871f59020e7a88f4301062464729408381063e14799805505963d0c7a88fad1ede000c7088e15005a428440388a525621fec7ed8ee90bf217ec7f38239065a0cd47df862f019608249ca907106ba0e6482140cb9e86000ca54802b07ee12949ca408380aa0b7c7a840559d6e3eb40658e53023a3dbc143802d00a63d0c7a880b9000605140d0805501063e143d587fb07ea03b47ed8fcb0bf608e419d80f6828b3adc7d680cb1ca604747b78287005a014c7a18f510172000c51383f51fb617ec27f8fdf028a3f2c0768f8529560efc83c8807084a213c9588fdb00063ba40af8a850072539422e86db09a9051600181a901ef4ac477440ed9f5a3adc0658e531e86000c7a883f51fb613fc7ef811d1ede0a1c15080ed0db62992076c0030d6e0f7c46640dd853e3f2a065cf4300f300ec1c1800381da3eb403c8f85000609ec13e8e53015f53247ef400382aa3adc02b80031fca52c440687af0f7606b407180cb29a2051405740cb85520994057ce5302aa3adc08b8e9d027e02bc508802b0b7e03dc0d0883280f301e400180e3035901e606e82108007000c7c28f3305c2032a001cf3302aa3adc7d68057027a394c13d94ad00f204ec7a186031d3a04f472980291f5a09ec30d81551d6e015c06e81171b92020c2128707054e3f2c0d48ee92b3a180c13d81551d6e015c06e93c706923f9c7df8261100e203441087af265e000ca428dc8835b037404041779fbe00bc7ed847b025a410203ccf331fbe01e409e8e5280f33eb40aa8eb71c9e20343dd87af04fa015c08b8f3302763a747a180af2d32141450880f7084a3f6c0d081fd209a12fc03c405584f60154314415986460b0206ec0dd1fb6051472986db1fbe1b4c7d68fe509fe3adc0aac1351e6503be14a82871fbe53447b740dd84ca03748208f4281db09947a140dd81ba1b6c7ef40dd81da3d0c3b2862d01ba3adc0768f431ea202e47d684c11ca60ac41708fe509fe3f6c02380e681bb03b406e8f4281db130435b8117028a394c36d8fdf01da0a640968f8481db051472980ed1a023eb4260862d05660b7c75b84c7209a1b4c0774145827a3cca076c0ed0eca394a076c14501da3f6a0a2c4c1286903b636d8fdf1f5a04bc75b86d301d904b60378fdf04de097c30a802f04760acc7ed880f209a4854449842506a218f42f68fe681df3f6c076c4ff1fc903760968f3280f300ac3da404b807e125414d85c904b100ae1e7802300320f74015876300f2012c74e8d011e8602047ea8fad1fca0c0c17e80e3042253247c28e5304c6202c40688390f5e0ecc0428385084a23fcae7404b80320f7403c80dd0096037400c83dd00f2317a06ec079005600641ee80b9064a1de428d852b039e1dfc7d6802301020c0c09d81f3046101e6015876300320f747ea83df1f963eb41e780791f0a09e406e80ed01720b9c9158eb7070a52bc3ca83b281db037400c83dd00f2) (q (ReplayFast.packedGroup 6 0x3840318d010732032c00c80f5023601a404582210046093c008403387fa01fca32402381260d0c8a28d0106960d24006904100660db428e854700ee4a8416f802307fa287c03f837116b1008e0118e230e86113a045c0e101ea046c0348093068600343be80631a020e6400c834b06920904118808b20820db400f867b005501a60498343001a032c1a5824100d1046e07a80e10196024c1a58343001a090408d80699ece152482080690c8a027c07d411b81260d0c00680631a020e648a2801906960d241208b8d1a6a01fc1188b0301160c1207ac0e100c6024c1a48143023503863c180e10ee6018c049834b0692090400684230d66183c145811b06da151c26540e18f0600340318d010732032c049834b069209043bc851b057a0c8c307828a8127024c0a39215001a04b407a80cb01c103d636c80f4825b485481381e300c6074207ad2152c3a4e1c830871503f1024e096802b028a0f7c8a2882503c6024c01380a1067e03d41698ed2812700340968d01028a0e64065801907be485441280930516146c28e85490a8e1e0c3bc82e1062a0b9c15992a1027a08c20a2c12d0196485400680e1a2ea15dc24583df228a00ac00d8125004e038419893c71da60b4c732412da42a0f9cb0e84670339046e0a3902703a103de169800481eb10ac05040ed81da136a077d061270e196432d8db7087a15f2071c72b00610376002867700621afc1d740cd8cea0012018ce9b05a63eaa006c0310032038c066800d1a0201143d280cb2aad00c60668030801b038c00c80dd019a0034018c0810236077200dce8d05a63e6a006c00d004e038c065801b0b9609441e186d3051d006e0668019019603bc3be800d004e0f7c8a2801b01c604b40188b7d01ea2e3c1108841171a14ec0f995c528a61bec39386ed113a051c07b90db25dd04b65c48019019a032c077877d220a088469a800d004e0f7c8a280e3150e033c6778f530df61cac37681471d361b3c07bcfa50306474c0248173152a0bdc14d8168803740fc07180cb00320334459948900360cac34980c3017204b4018802b01de03dc3be91051a6a16ac0a2867b0afa166468c41458c66028207bc0cd025a00c407b8080825b04b406680e300360cac061869329121a2c81f85170afa16645c6802b0cf62e0a096c12d019a038c459970500360cac05c814703a2050e82484b920b104b60668081171a046e33a802a8037038c00c801b01bb04ecb63401ba912053c06e811b019a006c07188b30196006401580ef01422e34040867b0efa1bec5c180f5028e16ac2cc81b08237033400d8019019600c401580ef01021df488285ab043a06c469a867b03be34642f889a481bb033400d80e30d165a1418f94890d6e1e0c12b80dd0b3200ac33b867502c600c45da40dd819a051c06e80f7805619d469a40ef805632641698e9681c7033407b802b00da0f7c00680e3006203ba07bcf511e86421c33285db0172534c1f8801907be010c9589091000e0884a2b81b108aa166455940ef88b60d5c04080ed8cea336a071c0cd00563d447a180b900da0f7c00680e32562116c1ab80810cea2de2071c0cd1ea23d0c05c908700da3e9400c83df001a04dc11083db067a062c5b48e1906b20d5c05195e6801b03341ef8019001a3d447a1806d065e02e409d92b0801b0f7c015832d242a003412e93c50b9a038cb0c83292032006c680954101ce03a611687c1028d038e196800d04ba172c9e280e1210e550424c82c71f1e0ccc7c640e1a28a028424c833305a63a32006c32d0016003402280491a02451416085db065237b4169859081b30cbc0ea9682819b033436c80d881bb00c45be89c11719036606c90610cb2056c06583e70f061de4b74851b0b3211e411340d980c60f7c06c80dd0c12564c19b83e706b648540ce83ec81bb1824ac980d920c219640ad8241009210f46db80cb00320f9c1a2814901ba088410e820902fe063cb7940dd81960ec4a2b40d98c12564c0ad806300324dcc1f780cb05e9033619083e708fa5824061908929961ee481f865d00c60f7c2be80cd075a0cdc1ac80ab093d03361ef877d01d20fea065c3dd003102d69e584811ea102be1b28b7c812f091c04b402f815e1dec01740af8d6e33c2042c09d0f0d01de2a48076810751ec7d582711ed901e60b7810a80ab3d0c7a880550ef60fc43be807901060f2c1fb40838d5602e419285a905ee1de428d852b0c5e58da03cc6ab1ea23d0c05c83250efa0fc4166877b0b520b7c17187790a360fdc3fe80e52bce0d740f4828e80ab16a47a186ab1ea202e402a82df05c60b3419286e30ef2146c03c86430ffa1c3203cc12b056101567a886ab0ec6001402a82dd00f206dc7d7407980f23acc1688eae80f309bc35b80571ef60b447a6405780ae1e8202ac77d0d560bdc1338f431ea202e47d2877b00aa08d411b8a09200e1cf4012856d0af6011c02187792bf61c7c0ae8711075501563be8f431ea202e4355877b00aa554cb42877880ab1df43bd852b042e0fda017ca7d002e12d2002c02b000900a61c282c0800b00140018928800b00147f280031c223e947d6802b264a1b4c0148eb7023a046c7298f331d3a00ec01784471fbe144c11b82351f9606ec0e3829301020c2c1e0809f011a134c032902506d500be7d680291d6e046c74e811d00f2) (ReplayFast.packedGroup 6 0x2540208017098256fc5c1404180aa5b1c02080a702d1025600b873d0ada230a049c001012616142d8889d239203aca898103002e227c869917d01921d043ad81611142448442586ed0b5a005c0f98b83170e166427b84d903bd024e188808b8226022a047c9970009022e1f183530d66067a038c8c700e1020e867895d230101ee0008545034e1e1459284cf178901c60008cf680db000411b40678002340a031c42f1d3500ee01d803f1e85016e00086d50d96007c17c8fab0f0e0004b8195531412197498582df01063dec1448f4c80a300041e592050ef101260008432805f3d0c8438f5080570004a664023800224a2010c00116fd005600a826c803f0004033401b85a61b6c7d58f43098e41347d4801b0042005c00f8ba48043000400d82d30db63eac7a184c7209a3ea46ad801f885e392409e810080373d0c22e9435003500660008cf8801b00043bd84bd005e034c68f806108ad00260008a1a800f00043c540038f1a00060658049068e001c011800d073600249c391750aee000c245860f0126000425d904904821e0c03886af0871002600184c10001000e1a380070092024c011800107ce00ac820805100420f7c3be801f228a00240c191d302a6180c0018b5904d6035c64383b717b9000e00080190006006e23082d31f51006674d82931d09002602883df000e00ac3068ddf0012006436d829680330d1c04a40098056001c3068259278e0d1c00680490046014400083e707be4514049877d065a007c8ba838509ce4494297800916b2317400d85530609002601580070c1a09640048ddf07be0064a6382968033014400086d3003204d417b4051868e0034003804900460f9c15587830102006401590410aee0e6c000813d00a21b0c17080dc80a3000409a8347001a1d342d490410ef2146c29585270c3a12841be84ca805701241a3800701260dd400680230736090415e806301f601443a7805b0efa0f9c0154051868e001c024809304a2090400680510d6207fa031c347000e01240498001027a56e2024c00102760062003c34700320004031800707be01b422d81d507f5001e1908021000e0eb41ef806d06b100862428000800f00341dc800d0002001c00c80490e9a01ec013802116ea2bac66d80ed000623741f38337028e1664a239109224e04c419081812d71008600c8001000e5174036832122ea0e7c0ec8b6900423d0c063907a8043008401380010cba564c18391072bba14bc09e81530b3e0ad497e8bd28093012403dc01900020f7c03680d900c704ec7a14049857200040038ae109b62da46508435113e434c3e98c9e80030d1c00083df00da01240658019001a1e0c1cd874d12460e7c11880c300c6039495880df06ae020419780470d2a07040a387110cea05f41c889d480c70064000806d001a0f7c02480cb07363d0c32e83ad220e04c2024c45b07f607547a18043070500ce82089011e0e0742000c347006600040249041001a018c011807b270e032c3c191750aee1d34245906309a2090435984390832094c0c8407ba0ce0032031c00d0066090402296c70c5e032c06a878280930d1c03140338f02003400080cb00661834412904f04b245d4005804903d250840ab874f08ca1ad416b851d04320b7c36d919c80930004019860d04b200243c0800d019620948ba8ddf00c60f7c00c9041046205e435a809504da1b6c46c403380021e0403180cb07be00341208049006615ac8ba8281004500ce3c083df0002018c02480cb001a00648208241006613ec7b390ff02e65104118851d0215018e81e80928067051c06583df0f020004820804904b21724304803300c60744b6381fa80c7006430181bf00020a5c04a40338002012412c86030c1217240a3800d00324104118807b004607442bb947f00c6122ca3a826d0066112203dc6030c125b1c0e64049808a0124011835a80ef51c40d7400181960002034c46d207e3402000c3df003200040228069001a1e0411285bb0f4a5b1c9c68445001a1dfc2d282ef05ea0a740ad841f1fe21984af881cc80d301a41288001008a006412087a52d8e0a0403d826905dd01a60008045242a4dd480896c7271a0394aa0827301d1000600c83df048200043bf877d00460034049839b22ea15dc491874d049e4e1c118839f20c607b405d806903321da403b848b209210fc07d4077812606643b483df09aa25cc047854f2602054c3168081028e01dc0108ff9115e228c46483d720de4ebc5da4001803216fc000402b824a00aa000c09304a20034120805b00f6008c1cd824f000200641ef878304621fc415d83bd00d2009200dc3df079e451404580a300363e743ea8ed681473a041028e5e8037006c74287d51da5022e1e7802b05a6006c1028e64800300641ef826f0482089410e800d0126008c02d8251049e0e6c39c807b01160b7c05f8109021a054c0518147040645143c1861f00c61adc1de863f259212e4220842500660004751872b29cd000633d867900623a640008e7881170064112800d00460e6c049824f043a510412082bb029901de0b183fd26aa3a2202dc00d0482024c1ba8023073e07b41f0942120c6093c05d806900b6538407d4069820a0234118405b8126093c120800d00460e7c05d837504ce0bdc02d80fb0db61e0a031cb8d00fe34d2011c093001a)))) (q (q (ReplayFast.packedGroup 6 0x38209ac00d098e12ec343412d8186003409a86d7001a051426280c3279608440964145818600340a28135826a3be20a2c0c30dae4f2c899831505e503860708e22823f109c74c40c3801a1b6400184bf1e7e0512006c0230186003436c80030b7e55d408f8e6e801b008c08085bf02d2340416f800302e6001406186db001a0a0c01840c39c92388c0bb82ff0606033c00286d9018505760ae907282cb00141ed82c72ab639120aec11701ca05f425c800500e20b44163816502b905e625c807082ab045c07241498292057c15882b302aa02040bc834f06f209441a88181030712fc0014181817e0c04022948d01ce02dc0bf800505860b6cb5c822b0c4e1b120bfc2c70d7e3e4a0bcc0452786102c35f800482ab04ec78a414f82aa3ebc35f8fe0829300340a484c70982057c158904d027605e20a4c03d029212f42df84c300e241340a7417980e2053e7188f31085e3cba0a4c00d029211ec25c8071029e056672481591f55053e006814908f612e4038814f02cb0594b638e4482cb5b1c7c9842f1f21053e36c82c70009052600680450db2001436986b72ab60524212816b02ca053c7d58faf0bd60e1a0a7c2c70046047496e8eb0829301c482684cd0292053c24686530a6e05ae72482c71c89003636c8f43000a00c40bc807102ee10bc00684c10036413474c400d80461b640028031085e003408f81011d3216fc0b5400d9d0a3ea4006816a82f3001401885eb0d6e1094263802302e6185431e88b7101208ec0bbce4905a6388a0b9ce411ef6047c73c416b9e86410490a82b306f201b4080416587763dea09fc13f079a008a03bc07722b9057e09d815f027238c20b0c04f0225057e78a801f050e0a5413d8eff1e623c2436d8210828f065c0a3415d87b60fa42178f6a821f491c7a840bb821e02ea008c011000d05662178fa882af3bfc1448f3082ab1aec35c8faa829f39547ee842f1fc105267208f81085e3e0a0a3c7c30495051604084c500e218dc34296552901050e040877b00110006000837e826700040f041318002114a096c0010951048e00081228243000422c411b80020d9a089c0010365044600089a8821f00041ec410980020b52082c0010ab503ee00090ee81eb000465b40f18002554a076c0012ad103ae000823481d3000411940e38002341206ec001182d03660008b1881af000467d40d580022c5a069c0011645030e0008ba28177000460e40af80022fd2042c00119fd00f644c82b1003d00de00080ba805f00bc0008472805f00f4017904101ae00f40179041006e121c303867d01a64f2a01ecfa5090e03ca017c02f0d4219f401b857b0af219a404284b90bb6174c25e84c1000202bc222803c810b0004017867d0d4212e401b857b0af219a406185db0b9615bc2ba856d097a07a41cb839503d61de42958085242a41240c2823308f60402042c0011e860fdc0238105081a02143878769017708cc0d5408580020fec1a68de7035500be01b80850cfe183c3058601080600bc16684930175021601b80d308f60212069c0c30d560562042c4791a0100de00084bd08f6035406c86070cfa1b2c07980d3006e02143c3877101ba0632070c2c51c8903763a687710eda0594ae740d3800211ec06c80f30d9619f430380d5097a034c9e5808500921e1c13487712b9d00de0008037297611c206cc00101ae12f423d80d508ee00dca5d846b0afa183c3698d010002090404287870cca1dc43a6843081af11ec7a140d588f641041c040d3a9963d0c3dc8470813b0274064c0010f0d00de26f8037209102fe00094ba8137026c038409f8dca1ba41ad40978ba209042f1870d012d01ee04f8070808301ec25b804080f700046c4405d903a007a027c001009d010600080bf16fe000405f8d03008202bc05f805d00f6000409394c315e901ee00880af00ba049c020874100e2433c37d884702a623ac0eb889501020d8c73e405d817e004402e80010b2a065c10f959f13422f1202ec0010192017405f807b0751032e0008af480f7000402e80bf19f2004411180c900ba16542a280af0ce6001455786f30d02177c03d40c9815e020202ec011097e03242ca8545079616fc718805d11ea14ac96482168193000400880bf097e29f4038807d15e902fe00b8011008221243a080bf043e250c057831b01920f2c5e281330d2a0d8c20a84688193005c18d8081128601c45c186731482392c0028b8706162abc2ca8111147502fe00b8ab5008221243a08017002201c41b780af01020c6c126841514762e1c2a28595097e3cf45c140af8ef6004203dc0110b2a15141e5812100f502b69ee8848802300040018095002e286c0088b8c814f001407191448147043c072405b80021cf4394404180b6005c0208b8c80b7000402d8a7d19ca42ec04ac0010719016e0498001022e0252020c0010082016c67240938002339202dc95b0083016c02080930b7e0f2204acb7f00e700040394093800203c45c4405b80aa000485d89b080ab000405740418082014600080ac808300440008388802300042d680710a7e005c1e586ab0a1201044ad874d03d25c0c99884dd0872014438c821b08c6228444a913f0192418c008815d04a6016c02a404180021aac1e585850b5a005c03887410b62227c869917d02c21d6c3ae80c90dda19ac04982f71416) (q (ReplayFast.packedGroup 6 0xb404285a303b63fe4b3694e3113a227c450805502a6225400a809901360134011818701da038c06b88890e76123c0544015803e00dca71815300b2009c019804f00ce005202cc01f2a4600da013c027000500ce0048037001a007c37d85330fb2013c2738ff929c635fc8aa889f02a601542b090d3012e269c83d849d0eb2022402e8091018e136c33587f1006610040f7401f803e013e0358086809b1fc41e3874d001a022404880da803f007c00b804d0a92217a026c58700fe005c29d88a7113a227c41890a921a600dc0278055026657144c3874122fa3964a9086ed02a6031c335807700b213e40268081017601d4049404d804e34047a182b7009a183c1c7830f1802096203bc66b018e161c2ce8d1508ba118422f8f43111641647024059809e016402a406b803e068403f80e900d6013c02a406b806e10d444f90a90a7a3964a2a9520808b005c04a401f802e021200ac01f008a38c400a8f0904f63c52022c045002a5aca022d4c90089005602282a31e2a01ac137807705be030400a80ca80ef01ac022826f29a204fa035c04500d63d441378df280d7011463981aa808b3c540ab80c304de01ac02294710c1201dc16f8309027d011678a826f05f60bf403b8101010202e402280b101cd01ae0698f14802b0d0c03585cd0b920052069cf0904fa3cc2061c0c31e29032e71882911e45030617480c081873c8c1498f308183096c1cd8054817f1a1c002409d822e027205bc11701bd02ce08b81148133045c075406d822e01b2011c0990045026e04d80228163130401140af897e008a052c4c90045028e09e8022813f04e401140898112008a048c091004500ce0198f4280bf004c02f407780ee3be2034c46f00d1027621280a480e30fe40384099895e01c2049c8bf0031021e42e80ca80fb036400b8ab880e70b94069405190d2038a027c05100fa013c2d680c8809f16b400b800d00e604440278089012203fa03ec5ad0059019ea9d807080a31adc0284063898601c2016c017012a00b202ec0990045016e39d83fe80a712dc038404f8192136c01b93dd012600dc231889f2152136c2c2802118a2076c42f81f502a6013c2028018809f166410a80f0808f081c104820b00c9010e74c80f71f5100e67d580f71d3500de5c6801700cd00d62a78070806300c424193ca80634f2c7a8803500621a1a01acf512796196425681b5001900c62ed85df0ba6028a016cb4d002e02ba00dc2af00b900467a18f5100360f6c05c80110369006e037800c802304dc0d5400d803600449e6800c80371b64008c02d001a006c0228011266900b601a8037001a006c05f8031005a0e740ac80710022008c0028617007211fc25184b9096e4e34098806d016e3fc402d854f01021dc420d9031029d00e600880e5001900de00892b9001900d6006801b017e00c4016839d0022008c0ae88a508f60fd420b811d02c900c600d801108960032016c00d0036011400880231f4a03949c696c7266a117423d847f1fe200b4a688603006212dc320809c80630014006847b02d600440118417023a3ea42f983e51f16195411e801b08ba00b48f6914d1ef61b6c13f860300a63e94018809f01820bca018c603278e0d247d88f9b0dbe0984403888f0c22191a016c00d02ba0eba00dc011004600347a883f500360c0c0ae86db0101006e7a8800d00360b847d7801107ea3ea47aa80b907b6001495882df1da63acc029802d02b20fa42cf803509d500b6008800d0c5e006c016826f298d00b6006801101ca1b6c00d862107b63d4416f8eb300a602e49588ed308ba00147aa85f5005a0fd47d4801f05423bc419d9239010e2004212885300724014aaa401b801a00447a883f51eaa02e41ed8023000a09d47bd801b00e201f40ac80e501be4ac400f847f1da6010c0238031006e48e42ed86dd0dce1fe48438f9b103e0e1418c4047a9ca57ec03681aa806f3dec2ff8ed300621c4c01b8757002e032a021ced31eaa0b340dc84fb2aaa0d0409380379da63d540168f51000a48e43fc87ff10121f3c0b681672aaa3e6c2ff86e7034652e47d740318bfe3d54196833526fe3e6a00dc00d0022039425c84b70005004600884c1098e003400d8047209a043a008c011000a02040a7800d0276057c137814905c206ba008c005010219d433b80b1001a1a9402184bb097e00c400880368087003409d812f000a3e9403184bb0a9e471c86e80810cee013c089814700860502031c00d000a057c137807100c60524059847b010205640a782e102fd02ce0318071000a003404080b3291a41340bf815880c7003435280311ea202040c1806281673d44002800d0b3e053c170814880c704ec09780050cee23fc843953902c100c600d8081001a04ec78a80050d76003400d813b062a3cd200dc6db001a04bc09d86d30955003600680b3000a05dc01880c300e20384260801b0db6018c74c40e181c2000a058c0b1020903860598005001a12fc26480810cee16fc09f804f0206044a061c00d098e13140014031816600140bb8f431a020034820804d242a183c13780c3084a0c7425d84c7087e00c40b180810cee053c35f82e705c23a14759813f056604641bc807f0245030e0598f43001a413425f80b31e86413401780028167030c9e581351c1204d403880c3025a02cc0ac811f085e) (ReplayFast.packedGroup 5 0x6a00cc003004e003c1e58ec501f600d410c8107021a084c04581c9005a00bc0068155004a00a43188019007e377c3a5810b00f6008416485510b6d00d60ba8078805f071c006402d820e0f2c01381c90b9600a6001800d02aa00b401280291a020a6ca394027804e00d40e94011801200bc0a18050800b001400840238046136a00dc01b038a00f201dc87f0039005e00b8054807310e402a4031870a017a017c061010100b61c2828e80571adc3434025870a2a4a00fd70300a900563f880548027443c02a400783d20152002c6d50101000e006800508fa001c02080130c1251cc14d86d901de564c0ad82f305e2531405e820f016612940014013800a00b436c823f010218dc0298002800b001c7a1800d0076532400293c5074a029c0504005801a00ec0038037008200ac0188069019a02040bc802f0da628f4245857f0b3200140368100800b3d0ca648039008610b401d8031000a00dc0668d01056e03cc00a83eb004a004c15f809d04de0a6c14783a7003e0254022401f806e0bfc4d78eb31ef63ebc00f96ff00ad009616080250b9602346ef40159e8605bc0a888b303a20052018cd0101e60aec080809900da00c43f88a94805700dc25e808e800f003402084810076246405a8fa5008e02dc009812b123216fc015806d032e01941e5800700960ab2023c041016e02e424081ae808b01543a0808502662ebca4a4041816202bc0014035813e0032019c03f004900c61e281e91a5a0532016c5fd0daa1a0cac9803080470024056801c804302642d580470af9005600a8b86803f00545e0401d802a008200cc0c52856340200bc0170192052ca9980f0802f01241cf40158032005400b80f90045005e00a80af002a12f401b80810cea003403780cf003a005425e80810606006401b8675000a0cdca238017003e03d47d8401d860618dc09488cf2735006600a801d003212f404083032ae900660118037003219ec36c80048033008c00a84b1001a01bc01b801d019e006400b80dd024206241e940278146003200ec015015e009a00cc019002a0074013c0a50047049405f401980321adc00e81250d0e05541bb401f80e2540200ec0410029006600a8017010200640d38037222e01543bd80ed0106217a00cc0150102007400c96392a0205ec00a84bd0b2a151400f855100c5007e379860f002100663768015097a042401b84b1002e035c00c80d1089a1dec071805b0cf65b6a00ec015097a0da41428015006e1dec26b84bd0962005c067885900e6035403e805b0cf603f2007c01d001e52cc0794015808a01640138037003e1bec29a804f006600d42c684d7002e))) (q (ReplayFast.packedGroup 2 0x2ac3bc852b1d8a136c08d80270426008c00f80170072055400680011cd24512002c00307963b14013800f03920064002852b032e066c009806d178a002c00a40198796009c00381e703ca0056001800f02aa00340128031006500161e58ec50392084c10c80fb021a006400f801500720b7c0b88253000a) (q (ReplayFast.packedGroup 1 0xac0664001803a00442d680c9004e3b14000809900750006762803703920f2c00284db0156046c3bc87190002001c9ed80088003000c1e581c9000a) (ReplayFast.packedGroup 0 0x1b80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38836 : (runProg 6 (evenMask 217) (s38836,get4 s38836 0) p38836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h78 h87 h88 h91 h94 h104 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),Z4632,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1775,(R (R Z5254 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u113 Z2551 113),Z6552,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z161,Z3710,Z161,Z161⟩,⟨Z998,(R (R Z4841 u27 27) u91 91),Z998,Z998⟩,⟨(R u104 Z1985 104),(R Z5401 u126 126),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R Z2781 u126 126),(R Z6971 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z3926 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u22 Z1216 22),(R (R Z4998 u27 27) u91 91),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2213 43),(R (R Z5668 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 Z2961 60),(R Z7302 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4423 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2330 45),(R Z5805 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3310 128),(R (R Z7532 u30 30) u94 94),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z4734,Z811,Z811⟩,⟨(R u107 Z1830 107),Z5278,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),(R Z6719 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z188,Z3760,Z188,Z188⟩,⟨Z1024,(R Z4874 u126 126),Z1024,Z1024⟩,⟨Z2048,(R (R Z5597 u27 27) u91 91),Z2048,Z2048⟩,⟨Z2815,Z7018,Z2815,Z2815⟩⟩,⟨⟨(R Z374 u16 16),(R Z4052 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1299,(R Z5019 u126 126),Z1299,Z1299⟩,⟨(R u107 Z2233 107),(R (R Z5687 u27 27) u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z565,(R (R Z4474 u27 27) u91 91),Z565,Z565⟩,⟨(R Z1516 u94 94),(R Z5151 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5856,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3328,(R (R (R Z7643 u30 30) u88 88) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4762 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1876 104),(R Z5312 u126 126),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2664,(R (R Z6797 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3825,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1093 u86 86),Z4924,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u104 Z2091 104),Z5621,(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7186 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4138 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R Z5045 u126 126),Z1327,Z1327⟩,⟨(R u43 Z2251 43),Z5711,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3115 45),(R Z7390 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z603,(R (R Z4498 u27 27) u91 91),Z603,Z603⟩,⟨(R u87 Z1607 87),(R Z5178 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2492 49),(R Z6186 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3394,(R (R Z7703 u30 30) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3660,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4791,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1962,(R (R (R Z5361 u27 27) u91 91) u126 126),Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6906,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3866,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1187 87),(R (R Z4979 u27 27) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5649,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2908 49),Z7246,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z476,Z4218,Z476,Z476⟩,⟨(R Z1359 u94 94),(R Z5083 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2311 45),Z5761,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7444 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4560,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z5235 u27 27) u91 91),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2518 113),(R Z6356 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,(R (R Z7788 u30 30) u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z752,Z4674,Z752,Z752⟩,⟨Z1779,Z5259,Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R (R Z6576 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z172,Z3716,Z172,Z172⟩,⟨Z1002,(R (R Z4845 u27 27) u91 91),Z1002,Z1002⟩,⟨Z1989,(R Z5413 u126 126),Z1989,Z1989⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z6978 u88 88),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z341,Z3988,Z341,Z341⟩,⟨Z1220,Z5004,Z1220,Z1220⟩,⟨(R u43 Z2218 43),(R (R Z5673 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2982,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u43 Z516 43),Z4448,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1479,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1479,Z1479⟩,⟨(R u45 Z2334 45),Z5822,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R Z3314 u126 126) 128),(R Z7568 u88 88),(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3561,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,Z4740,Z821,Z821⟩,⟨Z1841,Z5288,Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z192,Z3764,Z192,Z192⟩,⟨Z1031,(R Z4887 u126 126),Z1031,Z1031⟩,⟨(R u104 Z2079 104),Z5603,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2821,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4074 u27 27) u91 91),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1305,Z5025,Z1305,Z1305⟩,⟨(R u107 Z2239 107),(R (R Z5692 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u60 Z3061 60),(R Z7357 u16 16),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,(R (R Z4479 u27 27) u91 91),Z579,Z579⟩,⟨Z1575,(R Z5161 u78 78),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5868 u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3351,(R (R (R Z7653 u30 30) u88 88) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R Z4767 u78 78),Z883,Z883⟩,⟨Z1887,Z5344,Z1887,Z1887⟩,⟨(R Z2676 u124 124),(R (R (R Z6820 u30 30) u88 88) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z249,Z3829,Z249,Z249⟩,⟨(R u22 Z1101 22),Z4928,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u104 Z2095 104),Z5628,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7200,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4160 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R Z5056 u126 126),Z1341,Z1341⟩,⟨(R u107 Z2272 107),(R Z5730 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3143 109),(R Z7399 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z610,(R (R (R Z4506 u27 27) u91 91) u126 126),Z610,Z610⟩,⟨Z1614,(R (R Z5185 u78 78) u126 126),Z1614,Z1614⟩,⟨(R u113 Z2506 113),(R (R Z6245 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3403,(R (R Z7736 u30 30) u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3674,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z969 87),Z4798,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1968,Z5376,Z1968,Z1968⟩,⟨Z2731,(R Z6917 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3875,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1191 87),Z4985,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2175,(R (R Z5655 u27 27) u91 91),Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z483,Z4231,Z483,Z483⟩,⟨(R u60 Z1428 60),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2315 109),Z5770,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R (R Z7453 u30 30) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4581 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5239,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z6401 u88 88),Z2522,Z2522⟩,⟨Z3456,Z7844,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,Z4692,Z772,Z772⟩,⟨Z1784,Z5264,Z1784,Z1784⟩,⟨Z2575,(R (R Z6586 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z178,Z3722,Z178,Z178⟩,⟨Z1006,Z4854,Z1006,Z1006⟩,⟨(R Z2017 u40 40),(R (R Z5588 u27 27) u91 91),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2793,(R (R Z6992 u30 30) u94 94),Z2793,Z2793⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4003 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1260,(R Z5010 u126 126),Z1260,Z1260⟩,⟨(R u43 Z2224 43),(R (R (R Z5678 u27 27) u91 91) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7328 u16 16),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4462 u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1503,(R Z5138 u78 78),Z1503,Z1503⟩,⟨(R u45 Z2338 45),(R Z5833 u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,(R (R Z7598 u30 30) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z825 u78 78),Z4747,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1858 u40 40),(R Z5296 u126 126),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u60 Z2636 60),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1038 u88 88),(R Z4903 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z2083 104),Z5608,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R u87 Z2831 87),(R (R Z7098 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z384,Z4089,Z384,Z384⟩,⟨Z1310,Z5032,Z1310,Z1310⟩,⟨(R u43 Z2243 43),(R (R Z5697 u27 27) u91 91),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7365 u16 16) u30 30) u94 94),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z589,(R (R Z4488 u27 27) u91 91),Z589,Z589⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5167 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6034,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3359,(R (R (R Z7658 u30 30) u88 88) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨Z924,Z4773,Z924,Z924⟩,⟨Z1913,Z5351,Z1913,Z1913⟩,⟨(R Z2680 u124 124),(R (R Z6851 u30 30) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨(R u22 Z1108 22),(R Z4935 u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u104 Z2099 104),(R Z5636 u126 126),(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R u104 Z2872 104),(R Z7228 u88 88),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z455,(R Z4176 u78 78),Z455,Z455⟩,⟨Z1348,(R Z5065 u78 78),Z1348,Z1348⟩,⟨(R u45 Z2299 45),Z5739,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R (R Z7414 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z614,(R (R Z4511 u27 27) u91 91),Z614,Z614⟩,⟨Z1630,(R (R Z5192 u78 78) u126 126),Z1630,Z1630⟩,⟨(R u113 Z2510 113),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3418,Z7764,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3680,Z146,Z146⟩,⟨Z990,Z4830,Z990,Z990⟩,⟨Z1975,Z5382,Z1975,Z1975⟩,⟨(R u22 Z2743 22),(R Z6928 u16 16),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z309,Z3879,Z309,Z309⟩,⟨(R (R u87 Z1196 87) u88 88),Z4990,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2197,(R (R Z5659 u27 27) u91 91),Z2197,Z2197⟩,⟨(R u60 Z2949 60),Z7276,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z489,(R (R Z4267 u27 27) u91 91),Z489,Z489⟩,⟨(R u60 Z1433 60),(R Z5120 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2322 109),Z5778,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3241 128),(R (R Z7458 u30 30) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4592,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1742,Z5246,Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z6454 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,(R Z4716 u126 126),Z776,Z776⟩,⟨(R u107 Z1815 107),Z5271,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2600,(R (R Z6596 u30 30) u94 94),Z2600,Z2600⟩⟩,⟨⟨Z184,Z3739,Z184,Z184⟩,⟨Z1017,Z4860,Z1017,Z1017⟩,⟨(R u104 Z2028 104),(R (R Z5592 u27 27) u91 91),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R Z2809 u23 23),(R (R Z7002 u30 30) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z354,Z4036,Z354,Z354⟩,⟨Z1279,Z5014,Z1279,Z1279⟩,⟨(R u107 Z2228 107),(R (R Z5682 u27 27) u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R (R Z7339 u16 16) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4469 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,(R Z5144 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2360 109),Z5849,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3324,(R Z7633 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4755 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1863 u40 40),Z5302,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u60 Z2646 60),(R (R Z6784 u30 30) u94 94),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1068 u23 23),(R Z4914 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u104 Z2087 104),Z5613,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2841,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u104 Z392 104),Z4108,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1317,(R Z5040 u126 126),Z1317,Z1317⟩,⟨(R u43 Z2247 43),(R (R (R Z5703 u27 27) u91 91) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3105,(R Z7373 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z594,(R (R Z4492 u27 27) u91 91),Z594,Z594⟩,⟨(R u87 Z1600 87),(R Z5172 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6082,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,⟨Z3386,(R (R Z7688 u30 30) u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z932 u86 86),(R Z4782 u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 Z1931 109),(R (R Z5355 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R Z6885 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨(R (R u22 Z1120 22) u30 30),Z4943,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5642,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u128 (R u104 Z2880 104) 128),(R Z7236 u88 88),(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩⟩,⟨⟨Z470,(R (R Z4205 u27 27) u91 91),Z470,Z470⟩,⟨(R Z1355 u94 94),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2307 45),(R Z5752 u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7434,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z618,Z4538,Z618,Z618⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5202,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6304 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,(R (R Z7777 u30 30) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z156,Z3686,Z156,Z156⟩,⟨Z994,Z4837,Z994,Z994⟩,⟨(R u104 Z1981 104),Z5393,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u22 Z2752 22),(R (R Z6950 u30 30) u94 94),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R Z323 u23 23),Z3883,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u22 Z1212 22),(R (R Z4994 u27 27) u91 91),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2205,(R (R Z5664 u27 27) u91 91),Z2205,Z2205⟩,⟨(R u60 Z2957 60),(R Z7294 u16 16),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z501,Z4296,Z501,Z501⟩,⟨Z1453,(R (R Z5125 u78 78) u126 126),Z1453,Z1453⟩,⟨(R u109 Z2326 109),(R Z5794 u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,(R Z7502 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z696 u30 30),(R Z4615 u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1768,(R (R Z5250 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z6476 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z748 u16 16),Z4636,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1776,(R (R (R Z5256 u27 27) u91 91) u126 126),Z1776,Z1776⟩,⟨(R u113 Z2552 113),Z6554,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z162,Z3712,Z162,Z162⟩,⟨Z999,(R (R Z4842 u27 27) u91 91),Z999,Z999⟩,⟨Z1986,Z5403,Z1986,Z1986⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6972 u88 88),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z334 87),Z3974,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u22 Z1217 22),(R (R (R Z5000 u27 27) u91 91) u126 126),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2214 43),(R (R (R Z5670 u27 27) u91 91) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u60 Z2962 60),(R Z7303 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4424 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2331 45),Z5806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R (R Z7534 u30 30) u94 94),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,Z4735,Z812,Z812⟩,⟨Z1833,Z5279,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z189,Z3761,Z189,Z189⟩,⟨Z1025,Z4875,Z1025,Z1025⟩,⟨(R u104 Z2076 104),Z5599,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u87 Z2817 87),Z7027,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4069,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1301 u91 91),Z5020,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2234 107),(R (R Z5688 u27 27) u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7353 u16 16) u30 30) u94 94),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z567,(R (R Z4476 u27 27) u91 91),Z567,Z567⟩,⟨(R Z1517 u94 94),(R Z5153 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5858 u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3335,(R Z7647 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 Z1880 104),(R (R Z5340 u27 27) u91 91),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2667,Z6801,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1096 22),(R (R Z4925 u27 27) u91 91),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2092 104),(R Z5623 u126 126),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2862 u64 64),Z7191,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,Z5046,Z1335,Z1335⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z5715 u126 126),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u45 Z3117 45),(R Z7392 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z605,(R (R Z4499 u27 27) u91 91),Z605,Z605⟩,⟨Z1608,(R Z5179 u78 78),Z1608,Z1608⟩,⟨(R u49 Z2495 49),(R (R Z6198 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3395,Z7728,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4794,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R Z1964 u40 40),(R (R Z5362 u27 27) u91 91),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2720 113),Z6907,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3868,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1188 87),Z4982,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5652 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7248 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,Z4222,Z477,Z477⟩,⟨Z1413,(R Z5084 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z5764,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,Z7448,Z3211,Z3211⟩⟩,⟨⟨(R u45 Z634 45),Z4562,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,Z5236,Z1678,Z1678⟩,⟨(R u113 Z2519 113),Z6364,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,(R (R Z7789 u30 30) u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z753,Z4676,Z753,Z753⟩,⟨Z1780,Z5260,Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R (R Z6581 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z173,Z3718,Z173,Z173⟩,⟨Z1003,(R (R (R Z4847 u27 27) u91 91) u126 126),Z1003,Z1003⟩,⟨Z1994,Z5414,Z1994,Z1994⟩,⟨(R (R Z2786 u86 86) u126 126),Z6982,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),Z3998,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1221,Z5006,Z1221,Z1221⟩,⟨(R u43 Z2219 43),(R (R Z5674 u27 27) u91 91),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2992,(R Z7315 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z519 43),Z4450,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1489 u30 30),(R (R (R Z5134 u27 27) u78 78) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2335 45),Z5828,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,Z4742,Z822,Z822⟩,⟨Z1847,(R Z5290 u126 126),Z1847,Z1847⟩,⟨Z2626,Z6745,Z2626,Z2626⟩⟩,⟨⟨Z193,Z3767,Z193,Z193⟩,⟨Z1035,(R Z4896 u126 126),Z1035,Z1035⟩,⟨(R u104 Z2080 104),Z5604,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u87 Z2822 87),(R Z7063 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z380,(R (R Z4075 u27 27) u91 91),Z380,Z380⟩,⟨(R Z1306 u91 91),(R Z5027 u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2240 107),(R (R Z5693 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u60 Z3067 60),(R Z7360 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4480 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1576,(R (R Z5163 u78 78) u126 126),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5871 u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3352,(R (R (R Z7655 u30 30) u88 88) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z894 22),Z4768,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1890,Z5345,Z1890,Z1890⟩,⟨Z2677,(R Z6824 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z256,Z3830,Z256,Z256⟩,⟨(R u22 Z1102 22),Z4929,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u104 Z2096 104),(R Z5630 u126 126),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R u128 Z2868 128),(R (R Z7218 u30 30) u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4166 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R Z5060 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2273 107),Z5734,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3145 109),Z7401,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z611,(R (R (R Z4507 u27 27) u91 91) u126 126),Z611,Z611⟩,⟨(R u87 Z1618 87),(R Z5186 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2507 113),(R Z6253 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,(R (R Z7737 u30 30) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,(R (R Z4826 u27 27) u91 91),Z972,Z972⟩,⟨(R u104 Z1970 104),Z5377,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2734,(R Z6919 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R u87 Z1193 87),Z4986,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2176,(R (R Z5656 u27 27) u91 91),Z2176,Z2176⟩,⟨Z2942,(R (R Z7263 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z484,Z4232,Z484,Z484⟩,⟨(R u60 Z1429 60),(R Z5116 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2316 109),(R Z5772 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3236 u64 64),(R (R Z7454 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4582 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5241,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6414 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z773,Z4696,Z773,Z773⟩,⟨(R u43 Z1789 43),(R Z5266 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R (R Z6587 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z179,Z3733,Z179,Z179⟩,⟨Z1007,Z4855,Z1007,Z1007⟩,⟨(R Z2018 u40 40),(R (R Z5589 u27 27) u91 91),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2795,Z6997,Z2795,Z2795⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4004 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1275 u27 27),Z5011,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2225 43),(R (R Z5679 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2996 u124 124),(R (R Z7333 u16 16) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z533 u27 27),(R Z4464 u126 126),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1506,(R Z5139 u78 78),Z1506,Z1506⟩,⟨(R u45 Z2339 45),Z5834,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3321,(R (R Z7600 u30 30) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z826 u78 78),(R Z4749 u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1859 u40 40),Z5297,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u60 Z2639 60),(R Z6774 u16 16),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3774,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1040 u88 88),(R Z4908 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z2084 104),Z5609,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R u87 Z2833 87),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u104 Z386 104),Z4092,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1311,(R Z5034 u126 126),Z1311,Z1311⟩,⟨(R u43 Z2244 43),(R (R Z5698 u27 27) u91 91),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7366 u16 16) u30 30) u94 94),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4489 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5168 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6062,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3373,(R Z7669 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z929,Z4774,Z929,Z929⟩,⟨(R u109 Z1918 109),(R (R Z5352 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R (R Z6852 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3858,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1111 22),Z4936,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u104 Z2100 104),Z5637,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R u128 (R u104 Z2874 104) 128),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩⟩,⟨⟨Z459,(R (R Z4184 u78 78) u126 126),Z459,Z459⟩,⟨Z1349,(R Z5067 u78 78),Z1349,Z1349⟩,⟨(R u45 Z2300 45),(R Z5741 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3153 u126 126),(R Z7424 u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z615,(R (R Z4512 u27 27) u91 91),Z615,Z615⟩,⟨(R (R Z1647 u30 30) u64 64),Z5195,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6273 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3427,(R (R Z7771 u30 30) u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z149,Z3682,Z149,Z149⟩,⟨Z991,Z4831,Z991,Z991⟩,⟨Z1976,Z5384,Z1976,Z1976⟩,⟨Z2748,(R Z6930 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z4991 u27 27) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2202,(R (R (R Z5661 u27 27) u91 91) u126 126),Z2202,Z2202⟩,⟨(R u60 Z2950 60),Z7285,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z495,(R (R Z4268 u27 27) u91 91),Z495,Z495⟩,⟨(R Z1434 u27 27),(R Z5121 u78 78),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u109 Z2323 109),(R Z5781 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3242 128),(R (R Z7459 u30 30) u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4600,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,(R (R Z5247 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z6456 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R Z4730 u126 126),Z808,Z808⟩,⟨(R u107 Z1818 107),Z5272,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z6694,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z185,Z3756,Z185,Z185⟩,⟨Z1018,Z4861,Z1018,Z1018⟩,⟨(R u104 Z2032 104),(R (R Z5593 u27 27) u91 91),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R Z2810 u23 23),(R (R Z7004 u30 30) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z356,(R Z4042 u126 126),Z356,Z356⟩,⟨Z1286,Z5015,Z1286,Z1286⟩,⟨(R u107 Z2229 107),(R (R Z5683 u27 27) u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7340 u16 16) u88 88),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4470 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1513 u94 94),(R (R Z5146 u78 78) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z5852 u126 126),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3325,(R (R (R Z7634 u30 30) u88 88) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3612,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 Z1869 104),(R Z5305 u126 126),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u60 Z2648 60),Z6788,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1082 87),(R Z4915 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u104 Z2088 104),(R Z5615 u126 126),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2844,(R Z7181 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u104 Z394 104),(R Z4116 u126 126),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1321,Z5041,Z1321,Z1321⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z5704 u27 27) u91 91),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u45 Z3108 45),(R Z7381 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z596,(R (R Z4494 u27 27) u91 91),Z596,Z596⟩,⟨Z1601,(R Z5174 u78 78),Z1601,Z1601⟩,⟨(R u128 Z2477 128),Z6085,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3388,Z7693,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z933,Z4783,Z933,Z933⟩,⟨Z1939,(R (R Z5357 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u113 Z2713 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,Z3862,Z277,Z277⟩,⟨(R (R u22 Z1121 22) u30 30),Z4944,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5645 u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 (R u104 Z2883 104) 128),Z7238,(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩⟩,⟨⟨Z471,(R (R Z4206 u27 27) u91 91),Z471,Z471⟩,⟨(R Z1356 u94 94),(R Z5078 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2308 45),Z5753,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7435 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4554,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 Z1658 128),Z5204,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2515 113),(R (R Z6314 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3436,(R (R Z7778 u30 30) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z158,Z3688,Z158,Z158⟩,⟨Z995,(R (R Z4838 u27 27) u91 91),Z995,Z995⟩,⟨(R u104 Z1982 104),(R Z5395 u126 126),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u22 Z2754 22),Z6954,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z328,Z3884,Z328,Z328⟩,⟨(R u22 Z1213 22),(R (R Z4995 u27 27) u91 91),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2206,(R (R Z5665 u27 27) u91 91),Z2206,Z2206⟩,⟨(R u60 Z2958 60),(R (R Z7295 u16 16) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z505,Z4312,Z505,Z505⟩,⟨Z1456,(R Z5126 u78 78),Z1456,Z1456⟩,⟨(R u109 Z2327 109),Z5795,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3298 128),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4616 u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1771,(R (R Z5251 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R Z6486 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z749 u16 16),(R Z4644 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1777,(R (R Z5257 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u113 Z2553 113),(R (R Z6573 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z164,Z3713,Z164,Z164⟩,⟨Z1000,(R (R Z4843 u27 27) u91 91),Z1000,Z1000⟩,⟨Z1987,Z5407,Z1987,Z1987⟩,⟨(R Z2783 u86 86),(R (R (R Z6973 u30 30) u88 88) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z336 87),Z3976,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1218,(R (R Z5001 u27 27) u91 91),Z1218,Z1218⟩,⟨(R u43 Z2216 43),(R (R Z5671 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2964,(R (R Z7308 u16 16) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R Z511 u78 78),Z4426,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1466,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1466,Z1466⟩,⟨(R u45 Z2332 45),(R Z5812 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R (R Z7535 u30 30) u94 94),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z813,Z4738,Z813,Z813⟩,⟨Z1837,Z5281,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6726,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z190,Z3762,Z190,Z190⟩,⟨Z1029,Z4878,Z1029,Z1029⟩,⟨(R u104 Z2077 104),Z5601,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2818,Z7032,Z2818,Z2818⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4071,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1302 u91 91),Z5021,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2237 107),(R (R Z5689 u27 27) u91 91),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u60 Z3054 60),(R Z7354 u16 16),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z568,(R (R Z4477 u27 27) u91 91),Z568,Z568⟩,⟨Z1518,(R Z5157 u78 78),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5862 u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3337,(R Z7650 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4764 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1881 104),Z5342,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2673,(R (R Z6809 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1098 22),Z4926,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u104 Z2093 104),Z5624,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7192,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z429,(R (R (R Z4144 u27 27) u78 78) u91 91),Z429,Z429⟩,⟨Z1336,(R Z5052 u126 126),Z1336,Z1336⟩,⟨(R u107 Z2269 107),(R Z5723 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3119 45),(R Z7393 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z608,(R (R Z4500 u27 27) u91 91),Z608,Z608⟩,⟨(R u87 Z1612 87),(R (R Z5181 u78 78) u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2499 49),(R (R Z6200 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3397,(R (R Z7733 u30 30) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z960 u27 27),Z4795,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1965 u40 40),Z5373,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2725 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3873,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1189 87),Z4983,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5653 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),Z7253,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z478,Z4224,Z478,Z478⟩,⟨Z1425,(R (R Z5086 u78 78) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2313 109),(R Z5766 u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),Z7449,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4568,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5237,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3454,(R (R Z7791 u30 30) u94 94),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z755,Z4680,Z755,Z755⟩,⟨Z1781,Z5262,Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R (R Z6582 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z175,Z3719,Z175,Z175⟩,⟨Z1004,(R (R Z4848 u27 27) u91 91),Z1004,Z1004⟩,⟨Z1996,(R Z5417 u126 126),Z1996,Z1996⟩,⟨Z2787,(R (R Z6983 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4001 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1226 u23 23),Z5007,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2222 43),(R (R Z5675 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7320 u16 16) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4452,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1490 u30 30),(R (R (R (R Z5136 u27 27) u78 78) u91 91) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2336 45),(R Z5830 u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),(R (R Z7579 u30 30) u94 94),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z823,Z4743,Z823,Z823⟩,⟨Z1851,Z5291,Z1851,Z1851⟩,⟨Z2628,(R Z6764 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z194,Z3769,Z194,Z194⟩,⟨(R Z1036 u88 88),Z4897,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z2081 104),(R Z5606 u126 126),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u87 Z2823 87),(R Z7066 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z381,(R (R Z4076 u27 27) u91 91),Z381,Z381⟩,⟨Z1307,Z5028,Z1307,Z1307⟩,⟨(R u107 Z2241 107),(R (R Z5694 u27 27) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u60 Z3072 60),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4484 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,(R Z5164 u78 78),Z1582,Z1582⟩,⟨Z2435,(R (R Z5994 u30 30) u94 94),Z2435,Z2435⟩,⟨Z3353,(R (R (R Z7656 u30 30) u88 88) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,Z4771,Z907,Z907⟩,⟨(R u45 Z1892 45),Z5348,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),(R (R Z6839 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z258,Z3831,Z258,Z258⟩,⟨(R u22 Z1105 22),Z4930,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u104 Z2097 104),Z5631,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R u104 Z2869 104),Z7225,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4168 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1343,Z1343⟩,⟨(R u107 Z2275 107),(R Z5736 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3147 109),(R (R Z7402 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z612,(R (R (R Z4508 u27 27) u91 91) u126 126),Z612,Z612⟩,⟨(R Z1621 u91 91),(R (R Z5188 u78 78) u126 126),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2508 113),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3413,(R (R Z7739 u30 30) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3677,Z139,Z139⟩,⟨(R Z986 u91 91),Z4827,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u104 Z1972 104),Z5378,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2736,(R (R Z6920 u16 16) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z302,Z3877,Z302,Z302⟩,⟨(R u87 Z1194 87),Z4987,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2177,(R (R Z5657 u27 27) u91 91),Z2177,Z2177⟩,⟨Z2946,Z7270,Z2946,Z2946⟩⟩,⟨⟨Z485,Z4262,Z485,Z485⟩,⟨(R u60 Z1431 60),(R Z5117 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2317 109),Z5774,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3238 128),(R (R Z7456 u30 30) u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4583 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5243,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6416 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,(R Z4704 u126 126),Z774,Z774⟩,⟨(R u43 Z1792 43),Z5267,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),(R (R Z6588 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z181,Z3735,Z181,Z181⟩,⟨Z1008,(R Z4857 u126 126),Z1008,Z1008⟩,⟨(R Z2020 u40 40),(R (R Z5590 u27 27) u91 91),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2801,Z6999,Z2801,Z2801⟩⟩,⟨⟨Z348,Z4016,Z348,Z348⟩,⟨(R Z1276 u27 27),Z5012,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u107 Z2226 107),(R (R Z5680 u27 27) u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2997 u126 126),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4466,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1507,(R Z5142 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2356 109),(R Z5837 u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3322,(R (R Z7601 u30 30) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z827 u78 78),Z4750,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1861,Z5299,Z1861,Z1861⟩,⟨Z2640,Z6779,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z221 65),Z3791,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z2085 104),Z5610,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2834,(R (R Z7128 u30 30) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u104 Z388 104),Z4100,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1315,Z5035,Z1315,Z1315⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z5700 u27 27) u91 91) u126 126),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7367 u16 16) u30 30) u94 94),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4490 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1597 u23 23) u27 27),(R (R Z5170 u78 78) u126 126),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6066 u30 30) u94 94),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3384,(R Z7678 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z930 u86 86),Z4777,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u109 Z1924 109),(R (R Z5353 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R (R Z6853 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z265,Z3859,Z265,Z265⟩,⟨(R u22 Z1114 22),(R (R Z4940 u27 27) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u104 Z2101 104),Z5638,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R u128 Z2877 128),(R Z7233 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z460,(R Z4186 u78 78),Z460,Z460⟩,⟨Z1353,(R Z5068 u78 78),Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R Z5745 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3163,(R (R (R Z7425 u30 30) u88 88) u94 94),Z3163,Z3163⟩⟩,⟨⟨Z616,Z4514,Z616,Z616⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5196 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6285 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,(R (R Z7772 u30 30) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z150,Z3683,Z150,Z150⟩,⟨Z992,Z4834,Z992,Z992⟩,⟨Z1979,(R Z5388 u126 126),Z1979,Z1979⟩,⟨(R u22 Z2749 22),(R (R Z6937 u30 30) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z318,Z3881,Z318,Z318⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z4992 u27 27) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2203,(R (R Z5662 u27 27) u91 91),Z2203,Z2203⟩,⟨Z2952,Z7288,Z2952,Z2952⟩⟩,⟨⟨Z499,Z4274,Z499,Z499⟩,⟨Z1450,(R Z5122 u78 78),Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R Z5784 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3244 128),Z7479,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4608,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1755,(R (R Z5248 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,(R Z4732 u126 126),Z809,Z809⟩,⟨(R u107 Z1819 107),Z5273,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R Z6715 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z186,Z3758,Z186,Z186⟩,⟨Z1019,Z4864,Z1019,Z1019⟩,⟨Z2038,(R (R Z5594 u27 27) u91 91),Z2038,Z2038⟩,⟨(R Z2811 u23 23),(R (R Z7005 u30 30) u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z359,(R Z4044 u126 126),Z359,Z359⟩,⟨Z1287,Z5016,Z1287,Z1287⟩,⟨(R u107 Z2230 107),(R (R (R Z5685 u27 27) u91 91) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7341 u16 16) u88 88),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4471 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1514 u94 94),(R Z5147 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5853,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3326,(R Z7639 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4757 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1870 104),(R Z5308 u126 126),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2651,(R Z6794 u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1083 87),(R (R Z4919 u78 78) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u104 Z2089 104),Z5616,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2847,(R Z7183 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u104 Z397 104),Z4120,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1322,Z5042,Z1322,Z1322⟩,⟨(R u43 Z2249 43),(R (R (R Z5707 u27 27) u91 91) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3111 45),(R Z7388 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z599,(R (R Z4496 u27 27) u91 91),Z599,Z599⟩,⟨Z1602,(R (R Z5176 u78 78) u126 126),Z1602,Z1602⟩,⟨(R u128 Z2480 128),Z6094,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3392,Z7695,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z934 u86 86),(R (R Z4787 u27 27) u91 91),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1943,(R (R Z5358 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6899,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z3863,Z286,Z286⟩,⟨(R u87 Z1185 87),Z4948,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5646,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2893,(R (R Z7239 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z472,(R (R Z4207 u27 27) u91 91),Z472,Z472⟩,⟨Z1357,(R Z5079 u78 78),Z1357,Z1357⟩,⟨(R u45 Z2309 45),Z5754,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7440,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4556,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u128 Z1661 128),(R Z5206 u126 126),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2516 113),(R (R Z6316 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,(R (R Z7779 u30 30) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z159,Z3707,Z159,Z159⟩,⟨Z996,(R (R Z4839 u27 27) u91 91),Z996,Z996⟩,⟨(R u104 Z1983 104),Z5396,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2763,Z6961,Z2763,Z2763⟩⟩,⟨⟨(R u87 Z329 87),Z3885,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u22 Z1214 22),(R (R Z4996 u27 27) u91 91),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2210 43),(R (R Z5666 u27 27) u91 91),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u60 Z2959 60),(R Z7297 u16 16),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4421 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R Z5127 u27 27) u78 78) u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2328 109),(R Z5800 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3299 128),(R Z7507 u88 88),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨Z1772,(R (R Z5252 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z751,Z4648,Z751,Z751⟩,⟨Z1778,Z5258,Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z165,Z3715,Z165,Z165⟩,⟨Z1001,(R (R Z4844 u27 27) u91 91),Z1001,Z1001⟩,⟨Z1988,(R Z5410 u126 126),Z1988,Z1988⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z6977 u88 88),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z340 87),(R Z3980 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1219,Z5003,Z1219,Z1219⟩,⟨(R u43 Z2217 43),(R (R Z5672 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2965,(R Z7310 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4438,Z512,Z512⟩,⟨Z1477,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1477,Z1477⟩,⟨(R u45 Z2333 45),(R Z5816 u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),Z7557,(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3560,Z35,Z35⟩,⟨Z820,(R (R Z4739 u27 27) u91 91),Z820,Z820⟩,⟨Z1840,Z5284,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R Z6732 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z191,Z3763,Z191,Z191⟩,⟨Z1030,Z4882,Z1030,Z1030⟩,⟨(R u104 Z2078 104),Z5602,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u87 Z2820 87),(R (R Z7056 u16 16) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4073 u27 27) u91 91),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1304 u91 91),Z5023,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2238 107),(R (R (R Z5691 u27 27) u91 91) u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u60 Z3056 60),(R Z7355 u16 16),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z573,(R (R Z4478 u27 27) u91 91),Z573,Z573⟩,⟨Z1572,(R Z5159 u78 78),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5864 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3339,(R (R (R Z7652 u30 30) u88 88) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4766 u78 78) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u104 Z1882 104),Z5343,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R Z2675 u124 124),(R Z6819 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨(R u22 Z1099 22),Z4927,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u104 Z2094 104),Z5625,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7193 u30 30) u94 94),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4156 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,Z5053,Z1337,Z1337⟩,⟨(R u107 Z2270 107),Z5728,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3121 45),(R Z7395 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z609,(R (R (R Z4505 u27 27) u91 91) u126 126),Z609,Z609⟩,⟨(R u87 Z1613 87),(R Z5182 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2505 49),Z6218,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R (R Z7734 u30 30) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z968 87),(R Z4797 u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1967 u40 40),Z5374,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2726 113),Z6915,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3874,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1190 87),Z4984,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2155,(R (R Z5654 u27 27) u91 91),Z2155,Z2155⟩,⟨(R u113 Z2928 113),Z7255,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z480,Z4229,Z480,Z480⟩,⟨(R u60 Z1426 60),(R Z5087 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z5769,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),Z7451,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4572,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5238,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),Z6384,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3455,(R (R Z7792 u30 30) u94 94),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z764,(R Z4688 u126 126),Z764,Z764⟩,⟨Z1782,Z5263,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R (R Z6585 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,Z3721,Z176,Z176⟩,⟨Z1005,Z4849,Z1005,Z1005⟩,⟨Z2008,(R (R Z5587 u27 27) u91 91),Z2008,Z2008⟩,⟨Z2790,Z6990,Z2790,Z2790⟩⟩,⟨⟨Z344,(R (R Z4002 u27 27) u91 91),Z344,Z344⟩,⟨Z1254,Z5008,Z1254,Z1254⟩,⟨(R u43 Z2223 43),(R (R Z5676 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7323 u16 16) u30 30) u94 94),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4454,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1491 u30 30),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2337 45),Z5831,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,(R (R Z7588 u30 30) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3586,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u78 78),Z4744,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1853,Z5294,Z1853,Z1853⟩,⟨(R u60 Z2633 60),(R (R Z6767 u16 16) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3771,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),Z4900,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z2082 104),Z5607,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u87 Z2828 87),(R (R Z7073 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u104 Z383 104),Z4088,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1309,Z5029,Z1309,Z1309⟩,⟨Z2242,(R (R (R Z5696 u27 27) u91 91) u126 126),Z2242,Z2242⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7363 u16 16) u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4486 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1588,(R Z5166 u78 78),Z1588,Z1588⟩,⟨(R (R Z2456 u40 40) u64 64),Z6014,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3357,(R (R (R Z7657 u30 30) u88 88) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨Z923,(R (R Z4772 u27 27) u91 91),Z923,Z923⟩,⟨(R u45 Z1905 45),(R Z5350 u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2679 u124 124),Z6843,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u22 Z261 22),Z3832,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1107 22),Z4933,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u104 Z2098 104),Z5634,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R u128 Z2871 128),(R Z7227 u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4172 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1347,(R Z5063 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2277 107),Z5738,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3150 109),Z7406,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z613,(R (R Z4509 u27 27) u91 91),Z613,Z613⟩,⟨Z1625,(R Z5189 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3417,Z7759,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3679,Z141,Z141⟩,⟨Z989,Z4828,Z989,Z989⟩,⟨(R u104 Z1973 104),(R Z5380 u126 126),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2742,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z305,Z3878,Z305,Z305⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4989 u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2178,(R (R Z5658 u27 27) u91 91),Z2178,Z2178⟩,⟨(R u60 Z2947 60),Z7273,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z488,(R (R Z4265 u27 27) u91 91),Z488,Z488⟩,⟨(R u60 Z1432 60),(R Z5118 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2321 109),(R Z5777 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3239 128),(R (R Z7457 u30 30) u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4584 u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1731,(R Z5245 u126 126),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z6453 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,Z4708,Z775,Z775⟩,⟨(R u43 Z1801 43),Z5269,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z3738,Z182,Z182⟩,⟨Z1009,Z4859,Z1009,Z1009⟩,⟨(R Z2021 u40 40),(R (R Z5591 u27 27) u91 91),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2804,(R (R Z7001 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,⟨(R Z1278 u27 27),Z5013,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2227 107),(R (R Z5681 u27 27) u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7338 u16 16) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4468,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1509,(R Z5143 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2357 109),(R Z5848 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3323,(R (R Z7603 u30 30) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z829 u78 78),(R Z4751 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1862 u40 40),(R Z5301 u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u60 Z2645 60),(R Z6781 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3793,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1042,(R Z4913 u78 78),Z1042,Z1042⟩,⟨(R u104 Z2086 104),Z5611,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2840,(R (R Z7141 u30 30) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z390,Z4104,Z390,Z390⟩,⟨Z1316,Z5038,Z1316,Z1316⟩,⟨(R u43 Z2246 43),(R (R Z5701 u27 27) u91 91),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7368 u16 16) u30 30) u94 94),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4491 u27 27) u91 91),Z593,Z593⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5171 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6068 u30 30) u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3385,(R Z7683 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z931 u86 86),Z4779,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u109 Z1925 109),(R (R Z5354 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),Z6874,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3860,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R u22 Z1119 22) u30 30),Z4941,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5639,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u104 Z2878 104),(R Z7234 u88 88),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z466,(R Z4188 u78 78),Z466,Z466⟩,⟨(R Z1354 u94 94),(R (R Z5071 u78 78) u126 126),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2306 45),(R Z5748 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3179 u64 64),(R Z7429 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z617,Z4536,Z617,Z617⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5199,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),Z6296,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3433,(R (R Z7774 u30 30) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z152,Z3684,Z152,Z152⟩,⟨Z993,(R Z4836 u126 126),Z993,Z993⟩,⟨(R u104 Z1980 104),Z5389,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u22 Z2750 22),(R Z6947 u88 88),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z321 u23 23),Z3882,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z4993 u27 27) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2204,(R (R Z5663 u27 27) u91 91),Z2204,Z2204⟩,⟨Z2953,(R Z7293 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z500,Z4284,Z500,Z500⟩,⟨Z1451,(R Z5123 u78 78),Z1451,Z1451⟩,⟨(R u109 Z2325 109),Z5792,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3246 128),(R (R Z7492 u30 30) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4613 u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1756,(R (R Z5249 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,(R Z4733 u78 78),Z810,Z810⟩,⟨(R u107 Z1828 107),(R Z5275 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6717,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z187,Z3759,Z187,Z187⟩,⟨Z1023,(R Z4866 u126 126),Z1023,Z1023⟩,⟨Z2041,(R (R (R Z5596 u27 27) u91 91) u126 126),Z2041,Z2041⟩,⟨(R Z2812 u23 23),(R (R Z7007 u30 30) u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z365,Z4048,Z365,Z365⟩,⟨Z1290,Z5017,Z1290,Z1290⟩,⟨(R u107 Z2232 107),(R (R Z5686 u27 27) u91 91),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3037 107),(R Z7343 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4472 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1515 u94 94),(R Z5149 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5855 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3327,(R Z7641 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1875 104),Z5309,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2661,Z6796,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1084 87),(R Z4920 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u104 Z2090 104),Z5617,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2853,(R Z7185 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R Z400 u88 88),(R Z4124 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1323,Z5043,Z1323,Z1323⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5708,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u45 Z3113 45),(R Z7389 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z602,(R (R Z4497 u27 27) u91 91),Z602,Z602⟩,⟨(R u87 Z1606 87),(R Z5177 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u128 (R u104 Z2481 104) 128),(R (R Z6134 u30 30) u94 94),(R u128 (R u104 Z2481 104) 128),(R u128 (R u104 Z2481 104) 128)⟩,⟨Z3393,(R (R Z7701 u30 30) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,Z4789,Z936,Z936⟩,⟨Z1953,(R (R Z5359 u27 27) u91 91),Z1953,Z1953⟩,⟨(R u113 Z2718 113),(R Z6905 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3864,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1186 87),Z4951,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5648 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),Z7244,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z475,(R (R Z4208 u27 27) u91 91),Z475,Z475⟩,⟨(R Z1358 u94 94),(R Z5080 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2310 45),Z5760,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3183 u30 30),Z7442,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u45 Z627 45),Z4558,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u128 Z1670 128),Z5207,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2517 113),Z6332,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,(R (R Z7787 u30 30) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨Z997,(R (R Z4840 u27 27) u91 91),Z997,Z997⟩,⟨(R u104 Z1984 104),Z5397,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2772,(R (R Z6962 u30 30) u94 94),Z2772,Z2772⟩⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,⟨(R u22 Z1215 22),(R (R Z4997 u27 27) u91 91),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u43 Z2212 43),(R (R Z5667 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 Z2960 60),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4422 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨Z2329,Z5801,Z2329,Z2329⟩,⟨(R u128 Z3300 128),Z7526,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4628,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,(R (R Z5253 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2550 113),(R (R Z6534 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38836 ok38836)
