import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s27822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 57349) (lf 57349)) (node (lf 12550627475) (lf 12080021532) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 7010501415318493364236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693637)) (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 7527172400960118521908) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 8781478922788425629716) (lf 15772246155) (lf 15772246155)) (lf 68727060930605)) (node (node (lf 43432789811215) (lf 116559171977244) (lf 43432789811215) (lf 43432789811215)) (node (lf 1958055) (lf 1062965520469164052) (lf 1958055) (lf 1958055)) (node (lf 1744981) (lf 8707610890496253411364) (lf 1744981) (lf 1744981)) (lf 9224480056519836713138)) (node (node (lf 83418980840616371656237060) (lf 1135017070347386952) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7986421811) (lf 720652915320127496) (lf 7986421811) (lf 7986421811)) (lf 2056413) (lf 1711436586065756252))) (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 105014166282395) (lf 94568603549726) (lf 105014166282395) (lf 105014166282395)) (node (lf 6912860231) (lf 8560117989505461846028) (lf 6912860231) (lf 6912860231)) (lf 7449944167)) (node (node (lf 110512261177481) (lf 3195245) (lf 110512261177481) (lf 110512261177481)) (node (lf 15637749925) (lf 139651399532616) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 765703206855852070) (lf 121510062301325) (lf 121510062301325)) (lf 9298240007368016167084)) (node (node (lf 13892837519) (lf 1134996726899245086) (lf 13892837519) (lf 13892837519)) (node (lf 11611218065) (lf 1004396186398179364) (lf 11611218065) (lf 11611218065)) (node (lf 974937) (lf 936849888569131044) (lf 974937) (lf 974937)) (lf 16443547861)) (node (node (lf 204823) (lf 86871082516496) (lf 204823) (lf 204823)) (node (lf 101716906541208) (lf 882793497022201864) (lf 101716906541208) (lf 101716906541208)) (lf 6510321693) (lf 14093884494345342271550))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 102265856147496) (lf 1351843) (lf 1351843)) (node (lf 12101532535098123534344) (lf 114359947870222) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 108807456308923179341512744)) (node (node (lf 10403029131) (lf 3309941) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 16107044960) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 1071950180540858410) (lf 114912858300615) (lf 114912858300615)) (lf 17114718443)) (node (node (lf 9731940489) (lf 12482797626) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 950367284923760682) (lf 1482805) (lf 1482805)) (node (lf 1827015) (lf 8707691956389057855526) (lf 1827015) (lf 1827015)) (lf 2023657)) (node (node (lf 84628054252196339615170568) (lf 10200776728) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 8560090965708674318344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1826975) (lf 3285391))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 7969930299079227113608) (lf 1062937482922655764) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315742795)) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234445) (lf 116009215295500) (lf 11611234445) (lf 11611234445)) (node (lf 114912724066449) (lf 882809991307231294) (lf 114912724066449) (lf 114912724066449)) (lf 16175194321)) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 114361557999672) (lf 12148170901) (lf 12148170901)) (node (lf 14564368537) (lf 936853188043587634) (lf 14564368537) (lf 14564368537)) (lf 8389615723)) (node (node (lf 119309428007049) (lf 113259898847256) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325087) (lf 6789068428839538032652) (lf 12819325087) (lf 12819325087)) (lf 1876163) (lf 3244303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 13825064988) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 112713432342661) (lf 6789149493632830849036) (lf 112713432342661) (lf 112713432342661)) (lf 6778560549)) (node (node (lf 79791760605869320014209028) (lf 3514795) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 112162668904506) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 9003074038853966594068) (lf 59928551661581) (lf 59928551661581)) (lf 110016824881924623630630956)) (node (node (lf 87420906365067) (lf 138551552344092) (lf 87420906365067) (lf 87420906365067)) (node (lf 11476983951) (lf 116009886548010) (lf 11476983951) (lf 11476983951)) (node (lf 102762089264516544363790356) (lf 7010528450110397169700) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329300565)) (node (node (lf 99516071190661) (lf 116561319559252) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228276263) (lf 936825697433911304) (lf 4228276263) (lf 4228276263)) (lf 2056415) (lf 16980599029))) (node (node (node (lf 1409359877) (lf 3195179) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 112160789856286) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503794375) (lf 8707718963693170966540) (lf 15503794375) (lf 15503794375)) (lf 16040927463)) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637881001) (lf 131955086458956) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 114360350670886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1957999)) (node (node (lf 1224988445433233416) (lf 11543085091) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466419) (lf 1004403882979688484) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 8707718976887310499876) (lf 974919) (lf 974919)) (lf 9298262528114529304756)) (node (node (lf 10268893331) (lf 98965710602256) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 1071944681372106760) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 8389369933) (lf 17114783983))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 936849887092736014) (lf 128107132035271) (lf 128107132035271)) (lf 16175145191)) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 139654083887216) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 882803394237464626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762366017742)) (node (node (lf 10805715081) (lf 1135014320964337722) (lf 10805715081) (lf 10805715081)) (node (lf 29140480991253) (lf 1062972119015325738) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630359) (lf 9002812842170206535722) (lf 1630359) (lf 1630359)) (lf 2007225)) (node (node (lf 84122774184073) (lf 92369177608216) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980025517) (lf 8707691939896383438856) (lf 16980025517) (lf 16980025517)) (lf 193520556818524) (lf 3350935))) (node (node (node (lf 1122313) (lf 3539279) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855906) (lf 139649520484396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560262142083443753096) (lf 6567779561946705330196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040960235)) (node (node (lf 112711552835723) (lf 10939924496) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417357) (lf 950357387305697292) (lf 1417357) (lf 1417357)) (node (lf 941365585509941392) (lf 114362363936836) (lf 941365585509941392) (lf 941365585509941392)) (lf 16175177961)) (node (node (lf 29139004465171) (lf 1597536) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416622757) (lf 1062965522885083192) (lf 12416622757) (lf 12416622757)) (node (lf 761931) (lf 936853188446240824) (lf 761931) (lf 761931)) (lf 17114833147)) (node (node (lf 7969822186296669536392) (lf 138548666662936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 139650796044446) (lf 765699906978791436) (lf 139650796044446) (lf 139650796044446)) (lf 1990891) (lf 3522833)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 1279072873654419468) (lf 16912449564) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412670172896167502018) (lf 936842190377009164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241445)) (node (node (lf 110511187370119) (lf 3228003) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 131953878499386) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285601153036) (lf 828752502127525924) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 132507057873069)) (node (node (lf 10671497359) (lf 10603487262) (lf 10671497359) (lf 10671497359)) (node (lf 16040583311) (lf 122607895838776) (lf 16040583311) (lf 16040583311)) (node (lf 134704470204565) (lf 6789203550022498926628) (lf 134704470204565) (lf 134704470204565)) (lf 13724904574675183108148)) (node (node (lf 810731505810817156) (lf 83572547584016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 720657313366704136) (lf 1515577) (lf 1515577)) (lf 1728667) (lf 2072797))) (node (node (node (lf 2483134469) (lf 3391789) (lf 2483134469) (lf 2483134469)) (node (lf 10805821592) (lf 131951999451166) (lf 10805821592) (lf 10805821592)) (node (lf 8486430125394151096454) (lf 720657313769357326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911047)) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 13825212494) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1098969579281874982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826438291535)) (node (node (lf 149534722326536) (lf 918841537910636588) (lf 149534722326536) (lf 149534722326536)) (node (lf 92487031319405306755432466) (lf 1098994318561935396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777875) (lf 1098992669294493732) (lf 1777875) (lf 1777875)) (lf 2023667)) (node (node (lf 10671546503) (lf 113259361976336) (lf 10671546503) (lf 10671546503)) (node (lf 12819325083) (lf 936838891573641224) (lf 12819325083) (lf 12819325083)) (lf 16980353237) (lf 2089201))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 139649252048936) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455598217) (lf 747685509006147604) (lf 114912455598217) (lf 114912455598217)) (lf 15638241449)) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351104630041640972) (lf 87970057707528) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8781650092016033906830) (lf 1071954578587369522) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1657386792662171752)) (node (node (lf 7674566190327676371080) (lf 13691543628) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864357) (lf 950360688390766642) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288981) (lf 8707691958588081111082) (lf 6510288981) (lf 6510288981)) (lf 1908953)) (node (node (lf 88520954912905) (lf 7379508360984463310872) (lf 88520954912905) (lf 88520954912905)) (node (lf 16912957612) (lf 1062963870396416008) (lf 16912957612) (lf 16912957612)) (lf 942181) (lf 3211529))) (node (node (node (lf 40133852209159) (lf 3424599) (lf 40133852209159) (lf 40133852209159)) (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 9002749779680795328532) (lf 7181295691) (lf 7181295691)) (lf 16040943787)) (node (node (lf 774698310208405636) (lf 10201096216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 1098994316951322636) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 129756332032108) (lf 696403) (lf 696403)) (lf 16175145169)) (node (node (lf 29139004497941) (lf 16107724912) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 116012436930622) (lf 134702591025301) (lf 134702591025301)) (node (lf 679963) (lf 1044949475108126776) (lf 679963) (lf 679963)) (lf 17114816755)) (node (node (lf 2080612379) (lf 7822338305145354944536) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 114359947853836) (lf 1614019) (lf 1614019)) (lf 1597603) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777367054) (lf 1080976068271767580) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 8707664920497642422284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443547845)) (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168335497) (lf 116561655005256) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713566560397) (lf 1044925284241702948) (lf 112713566560397) (lf 112713566560397)) (lf 132507057627309)) (node (node (lf 113810124955787) (lf 900827138461597726) (lf 113810124955787) (lf 113810124955787)) (node (lf 1974445) (lf 129756533358700) (lf 1974445) (lf 1974445)) (node (lf 9002984002601856041108) (lf 8707664933691781955620) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662549)) (node (node (lf 954862087049461892) (lf 79171279880208) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973658265) (lf 747685508200841224) (lf 101716973658265) (lf 101716973658265)) (lf 9224371956932425629850) (lf 2089087))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 94569274638376) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 801728704132038670) (lf 57730333745221) (lf 57730333745221)) (lf 62129454243881)) (node (node (lf 2885804043) (lf 3178869) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 14227865684) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920488879339946054) (lf 882798996190953514) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16175194343)) (node (node (lf 10805715087) (lf 12080144436) (lf 10805715087) (lf 10805715087)) (node (lf 1089973376486105250) (lf 950357389318963242) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1777815) (lf 6789167522324991524902) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 31337759285257) (lf 138548129792016) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856947) (lf 936839991085285384) (lf 16845856947) (lf 16845856947)) (lf 1040479) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9597689991) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668971721) (lf 855771900063236116) (lf 128107668971721) (lf 128107668971721)) (lf 15638012073)) (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417387) (lf 950360685572194312) (lf 1417387) (lf 1417387)) (node (lf 132505178595529) (lf 114361558630456) (lf 132505178595529) (lf 132505178595529)) (lf 202317723697256)) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1062965522482430002) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288921) (lf 9003074050948594499626) (lf 6510288921) (lf 6510288921)) (lf 1108019664322756792)) (node (node (lf 119307280490633) (lf 9297969744653746339864) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341791) (lf 6789041407241773760524) (lf 4228341791) (lf 4228341791)) (lf 106994141370981130044981282) (lf 3178765))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 12080382004) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 8707664924895688933396) (lf 15772262603) (lf 15772262603)) (lf 68727060930667)) (node (node (lf 918828891447050372) (lf 107214866432028) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1400975) (lf 950350790772703252) (lf 1400975) (lf 1400975)) (node (lf 1745107) (lf 1099008062188847212) (lf 1745107) (lf 1745107)) (lf 111830139851395719213236274)) (node (node (lf 46731190509573) (lf 16913031292) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 129756533751916) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 9003074058645175894072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16846250171)) (node (node (lf 3959676955) (lf 9371900836136794882072) (lf 3959676955) (lf 3959676955)) (node (lf 46734412161093) (lf 1098966279404814348) (lf 46734412161093) (lf 46734412161093)) (lf 7852597349) (lf 3375389))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 548869) (lf 548869)) (node (lf 12550627467) (lf 12482723868) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 936838891842076684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693605)) (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 7822320306140008218676) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 9002839851673342902292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129722466349)) (node (node (lf 43432789794827) (lf 116561319460892) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564815) (lf 1098994317488193556) (lf 1564815) (lf 1564815)) (node (lf 64327403610133) (lf 9002758795676143108132) (lf 64327403610133) (lf 64327403610133)) (lf 2007157)) (node (node (lf 99516071190675) (lf 1080976073842098252) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228325415) (lf 6051162634893771505672) (lf 4228325415) (lf 4228325415)) (lf 1810587) (lf 1711436586065690716))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 98966650126366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302181895) (lf 8707691942095406694412) (lf 5302181895) (lf 5302181895)) (lf 7047274535)) (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 113263388508236) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793800333) (lf 801732003874881574) (lf 121509793800333) (lf 121509793800333)) (lf 9298240007368015970476)) (node (node (lf 7600770206283894702214) (lf 1135014319085289502) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174653609) (lf 950357388916310052) (lf 16174653609) (lf 16174653609)) (node (lf 729111) (lf 8707691955289546227748) (lf 729111) (lf 729111)) (lf 16443547829)) (node (node (lf 188435) (lf 92368640737296) (lf 188435) (lf 188435)) (node (lf 1531963) (lf 114359947821064) (lf 1531963) (lf 1531963)) (lf 6241820749) (lf 115457101795695841518534718))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 109962437656616) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123517960) (lf 1098966279539032078) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 13282128667113555558440)) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 16912449632) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 1098971778305130538) (lf 131405666967695) (lf 131405666967695)) (lf 140203773452495)) (node (node (lf 10805715085) (lf 13087752250) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579237) (lf 116012436766762) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023647) (lf 9002839861568947552294) (lf 2023647) (lf 2023647)) (lf 2023609)) (node (node (lf 10330573028832560988168) (lf 918817891967795224) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12550840493) (lf 8707664918298619166728) (lf 12550840493) (lf 12550840493)) (lf 1585320401457348696) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3408207) (lf 11208417415) (lf 11208417415)) (node (lf 125906229502117) (lf 11543511084) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 1071944682177413140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315742763)) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417381) (lf 1004392886252634124) (lf 1417381) (lf 1417381)) (node (lf 132505178579089) (lf 1062953976402378814) (lf 132505178579089) (lf 132505178579089)) (lf 1974511)) (node (node (lf 7748434236364146507923) (lf 786467) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154611) (lf 116012436881464) (lf 16443154611) (lf 16443154611)) (node (lf 1777865) (lf 8707746006181656166450) (lf 1777865) (lf 1777865)) (lf 8389615675)) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325179) (lf 8707529812508821061644) (lf 17114325179) (lf 17114325179)) (lf 1925351) (lf 3375377)))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 1106053) (lf 1106053)) (node (lf 1279072873654468628) (lf 14227767324) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111478853765) (lf 6567806579146423091212) (lf 117111478853765) (lf 117111478853765)) (lf 15906709733)) (node (node (lf 84122371432583) (lf 3539297) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 113262180548666) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285601153092) (lf 747687708834709540) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 110016382146554406048989228)) (node (node (lf 113809185431691) (lf 139651063988252) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040419471) (lf 122606956314666) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632852) (lf 936842191987621924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329169461)) (node (node (lf 117108257235077) (lf 138551552344160) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228276247) (lf 8707493781512778776584) (lf 4228276247) (lf 4228276247)) (lf 1826971) (lf 16980599021))) (node (node (node (lf 2483101701) (lf 3244331) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 113260301500446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 1062963870664851468) (lf 13490512007) (lf 13490512007)) (lf 16577798375)) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15637749897) (lf 138552156323916) (lf 15637749897) (lf 15637749897)) (node (lf 8117504253868195217548) (lf 1044926383753330726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856897103)) (node (node (lf 1224988445433233416) (lf 11544059948) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3959857203) (lf 116012436717604) (lf 3959857203) (lf 3959857203)) (node (lf 581655) (lf 9002866882067200196644) (lf 581655) (lf 581655)) (lf 2023543)) (node (node (lf 10671562903) (lf 102264245534736) (lf 10671562903) (lf 10671562903)) (node (lf 11585104749883086422042) (lf 1098966279136378888) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6241755165) (lf 17114718399))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 11275075624) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 1062963870799069198) (lf 114912455614601) (lf 114912455614601)) (lf 15638257865)) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 139654889193596) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 114361155977266) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1974385)) (node (node (lf 114909770817673) (lf 13423108168) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987412517) (lf 1071972721200316458) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023575) (lf 7231952432688632627242) (lf 2023575) (lf 2023575)) (lf 16443580633)) (node (node (lf 101715094462613) (lf 7822176175558769311768) (lf 101715094462613) (lf 101715094462613)) (node (lf 12483723436) (lf 936853185225015304) (lf 12483723436) (lf 12483723436)) (lf 193520556818520) (lf 3514795))) (node (node (node (lf 22541129293831) (lf 3391829) (lf 22541129293831) (lf 22541129293831)) (node (lf 8412490009117514285188) (lf 7822320301741961707564) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 6789140490831622602772) (lf 1663051) (lf 1663051)) (lf 15906726059)) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (node (lf 1941677) (lf 950360685840629772) (lf 1941677) (lf 1941677)) (node (lf 1080978823360118928) (lf 1062957274937262148) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1974509)) (node (node (lf 46731190509587) (lf 16107044899) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416622741) (lf 1062972119954849848) (lf 12416622741) (lf 12416622741)) (node (lf 1007709) (lf 9002866893062316474424) (lf 1007709) (lf 1007709)) (lf 16980599027)) (node (node (lf 7969822190145161576584) (lf 139648178307096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1597507) (lf 801728703997820940) (lf 1597507) (lf 1597507)) (lf 1925315) (lf 3522835)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 10551960965571011592206) (lf 17046683676) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 8560054939110678544396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443613413)) (node (node (lf 84122371432581) (lf 3309923) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416524455) (lf 138550948364346) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939107644646129676) (lf 855774099891798052) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104127639725)) (node (node (lf 113810124972175) (lf 10940039198) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176328683662) (lf 116011631378500) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9003002018649834406084) (lf 7231925407792333471780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 112434676543674628493180980)) (node (node (lf 954846693886673028) (lf 7822104113566684741648) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639465) (lf 936830095480487944) (lf 3825639465) (lf 3825639465)) (lf 2056395) (lf 16980549869))) (node (node (node (lf 4630618117) (lf 3457325) (lf 4630618117) (lf 4630618117)) (node (lf 10805821584) (lf 138549069316126) (lf 10805821584) (lf 10805821584)) (node (lf 1646665) (lf 738678309348737038) (lf 1646665) (lf 1646665)) (lf 16577781927)) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 10994520700901422022666) (lf 131955220676686) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898083468) (lf 801734202898137130) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192090831)) (node (node (lf 9731956877) (lf 1080971124496269356) (lf 9731956877) (lf 9731956877)) (node (lf 102816485367955) (lf 1099000915631702052) (lf 102816485367955) (lf 102816485367955)) (node (lf 1827033) (lf 8707908128071660404772) (lf 1827033) (lf 1827033)) (lf 2089207)) (node (node (lf 711652314142883974) (lf 116557896908816) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16845889723) (lf 8707601867903835865096) (lf 16845889723) (lf 16845889723)) (lf 16980353229) (lf 2072817))) (node (node (node (lf 1006706695) (lf 3539273) (lf 1006706695) (lf 1006706695)) (node (lf 55528088969221) (lf 7822320299542938452008) (lf 55528088969221) (lf 55528088969221)) (node (lf 128107668906181) (lf 765699907515662356) (lf 128107668906181) (lf 128107668906181)) (lf 16175145161)) (node (node (lf 42332338626571) (lf 3473789) (lf 42332338626571) (lf 42332338626571)) (node (lf 1351139264859291684) (lf 87970057805832) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 114912858317001) (lf 1098976176351641650) (lf 114912858317001) (lf 114912858317001)) (lf 1657386792662171752)) (node (node (lf 1204243) (lf 13690830915) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 1004403883919212594) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 9002839863767970807850) (lf 5973385289) (lf 5973385289)) (lf 1908921)) (node (node (lf 101715631349909) (lf 7527082313574408159256) (lf 101715631349909) (lf 101715631349909)) (node (lf 138550948823212) (lf 1071971069651173384) (lf 138550948823212) (lf 138550948823212)) (lf 827459) (lf 3227913))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (node (lf 10847144904496058220550) (lf 112162266251316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 6789167512429386874900) (lf 5302214667) (lf 5302214667)) (lf 15772246187)) (node (node (lf 918813498284261508) (lf 13087473688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15906218125) (lf 950352989393338382) (lf 15906218125) (lf 15906218125)) (node (lf 680003) (lf 134154378543220) (lf 680003) (lf 680003)) (lf 1974481)) (node (node (lf 46731190542357) (lf 16912449571) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056213) (lf 116012436979780) (lf 12148056213) (lf 12148056213)) (node (lf 1007691) (lf 1062963873617641528) (lf 1007691) (lf 1007691)) (lf 17114816747)) (node (node (lf 1946378259) (lf 7822347312344609701912) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 1044923083876270092) (lf 1630403) (lf 1630403)) (lf 8929278100447367282850) (lf 3408153)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 1080980466318344220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 9002812825677532119052) (lf 1630279) (lf 1630279)) (lf 16443547813)) (node (node (lf 110512261111941) (lf 3309929) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402121) (lf 13422559304) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 1062939682751217700) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590573)) (node (node (lf 13892706443) (lf 918841536971112478) (lf 13892706443) (lf 13892706443)) (node (lf 1384593) (lf 129757338665068) (lf 1384593) (lf 1384593)) (node (lf 9003002017000365523092) (lf 8781451909986754379812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662517)) (node (node (lf 954862087250813060) (lf 1080943082922541072) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622761) (lf 765699906710355976) (lf 12416622761) (lf 12416622761)) (lf 6510321749) (lf 14093884496544902529118))) (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 98967321215016) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 828750301896310798) (lf 57729259970569) (lf 57729259970569)) (lf 62129453998121)) (node (node (lf 5033287691) (lf 3195253) (lf 5033287691) (lf 5033287691)) (node (lf 10994736881380117200906) (lf 131955623329876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322848423038629232654) (lf 114360619106346) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 17114734831)) (node (node (lf 114909770817679) (lf 13087703092) (lf 114909770817679) (lf 114909770817679)) (node (lf 1089970077883973778) (lf 950360687853895722) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728711) (lf 6789203551122010554406) (lf 1728711) (lf 1728711)) (lf 2023669)) (node (node (lf 10330428896601853558792) (lf 139647641436176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550758555) (lf 6789167505832317108232) (lf 12550758555) (lf 12550758555)) (lf 778271) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3391821) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 109962706092076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 882793497827508244) (lf 128107132035209) (lf 128107132035209)) (lf 8855486620552901755048)) (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234445) (lf 116012436488200) (lf 11611234445) (lf 11611234445)) (node (lf 114912858284177) (lf 1044936279357980728) (lf 114912858284177) (lf 114912858284177)) (lf 132507192107241)) (node (node (lf 10403094675) (lf 14227767331) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1098994319501459506) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973286937) (lf 7010591508201761865778) (lf 5973286937) (lf 5973286937)) (lf 2056315)) (node (node (lf 119309428007061) (lf 102264782405656) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341883) (lf 8707502790911056789516) (lf 8523341883) (lf 8523341883)) (lf 1892581) (lf 3244301))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174565) (lf 131953475846196) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980235) (lf 9002812830075578630164) (lf 13758980235) (lf 13758980235)) (lf 68726792478797)) (node (node (lf 918828891648401540) (lf 1335324) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1958059) (lf 950352989795991572) (lf 1958059) (lf 1958059)) (node (lf 1728707) (lf 6272640672762163413028) (lf 1728707) (lf 1728707)) (lf 16443662515)) (node (node (lf 46732801187861) (lf 17046986878) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 129757339058284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 1098992671039324222) (lf 1827037) (lf 1827037)) (lf 2072701)) (node (node (lf 10671579283) (lf 10603446300) (lf 10671579283) (lf 10671579283)) (node (lf 55531042054213) (lf 6125057699778824273932) (lf 55531042054213) (lf 55531042054213)) (lf 7047258181) (lf 3391773))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 90119) (lf 90119)) (node (lf 837756402512576650) (lf 13422362652) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747322053) (lf 8560027917512914272268) (lf 117111747322053) (lf 117111747322053)) (lf 7852564549)) (node (node (lf 79791760605869319544422404) (lf 3473761) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 954862083492184116) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 8707745989688981749780) (lf 1679437) (lf 1679437)) (lf 68726792429645)) (node (node (lf 43432789794823) (lf 13087014940) (lf 43432789794823) (lf 43432789794823)) (node (lf 1958079) (lf 116009483894820) (lf 1958079) (lf 1958079)) (node (lf 64327135043605) (lf 6567806592340562624548) (lf 64327135043605) (lf 64327135043605)) (lf 68727329415253)) (node (node (lf 117108257235091) (lf 1135019269370642508) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228325399) (lf 6272523563778688778248) (lf 4228325399) (lf 4228325399)) (lf 1827027) (lf 1711436585663037532))) (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 102265185058846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912794631) (lf 8781478918390379118604) (lf 6912794631) (lf 6912794631)) (lf 7449927751)) (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 116561923440716) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886822541) (lf 828753601639153702) (lf 130305886822541) (lf 130305886822541)) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 1144021518340046878) (lf 1187857) (lf 1187857)) (node (lf 16174653585) (lf 1004400584444756004) (lf 16174653585) (lf 16174653585)) (node (lf 680007) (lf 9002839860469435924516) (lf 680007) (lf 680007)) (lf 16443416757)) (node (node (lf 253975) (lf 7822176171160722800656) (lf 253975) (lf 253975)) (node (lf 34638576115755) (lf 1044923083607834632) (lf 34638576115755) (lf 34638576115755)) (lf 8389369941) (lf 17114816759))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 112161460944936) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 6567779558648170446862) (lf 128106595147973) (lf 128106595147973)) (lf 13282160193960348811304)) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 17046683744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717255) (lf 828760198708920370) (lf 131405532717255) (lf 131405532717255)) (lf 17114718439)) (node (node (lf 114909770817677) (lf 918841538850160698) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638579221) (lf 1044951123436044330) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826967) (lf 6789203553321033809962) (lf 1826967) (lf 1826967)) (lf 16577798329)) (node (node (lf 10330573028832560971784) (lf 86871619387416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980074677) (lf 9002812823478508863496) (lf 16980074677) (lf 16980074677)) (lf 1585320401457348696) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436549) (lf 131952938975276) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262138234951729288) (lf 1098966279941685268) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449960491)) (node (node (lf 81000834017453136196747268) (lf 3539327) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611185293) (lf 950352989259120652) (lf 11611185293) (lf 11611185293)) (node (lf 132505178546321) (lf 1071961175657136190) (lf 132505178546321) (lf 132505178546321)) (lf 16175194321)) (node (node (lf 1220629) (lf 1335392) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 122609506648120) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 1098992670234017842) (lf 14564270233) (lf 14564270233)) (lf 8523833403)) (node (node (lf 7969714099905612644488) (lf 10201333784) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551866527) (lf 738678309214519308) (lf 140200551866527) (lf 140200551866527)) (lf 1990887) (lf 3408145)))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 1279072873654468620) (lf 786460) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377247941) (lf 6789167508031340363788) (lf 125908377247941) (lf 125908377247941)) (lf 16443580645)) (node (node (lf 110510650499207) (lf 3162467) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 116560715481146) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052438445024641036) (lf 765702107344224292) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 110016824868412175078228012)) (node (node (lf 87420906365063) (lf 878296495940796446) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040583335) (lf 116010423418930) (lf 16040583335) (lf 16040583335)) (node (lf 119311307415701) (lf 8560054952304818077732) (lf 119311307415701) (lf 119311307415701)) (lf 13724936101522781798452)) (node (node (lf 117110136316053) (lf 1135039060579942512) (lf 117110136316053) (lf 117110136316053)) (node (lf 7986470963) (lf 720654014831771656) (lf 7986470963) (lf 7986470963)) (lf 1728715) (lf 2072821))) (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (node (lf 88521357598865) (lf 116558836432926) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503843527) (lf 1071971069919608844) (lf 15503843527) (lf 15503843527)) (lf 15638257863)) (node (node (lf 7379454317793767399558) (lf 3408241) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 139651667968076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707800064226900869260) (lf 1062940782262845478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826572574799)) (node (node (lf 149534722342924) (lf 11543273516) (lf 149534722342924) (lf 149534722342924)) (node (lf 3959840787) (lf 122609506484260) (lf 3959840787) (lf 3959840787)) (node (lf 974871) (lf 1062963872275464228) (lf 974871) (lf 974871)) (lf 1040503)) (node (node (lf 10268893319) (lf 109960827043856) (lf 10268893319) (lf 10268893319)) (node (lf 12819325107) (lf 6272631650169745866760) (lf 12819325107) (lf 12819325107)) (lf 8389369885) (lf 9408965512754617893054))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 24741763391493) (lf 131952670539816) (lf 24741763391493) (lf 24741763391493)) (node (lf 128106595147913) (lf 1071971070053826574) (lf 128106595147913) (lf 128106595147913)) (lf 15638257833)) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 7822338331533634011208) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 1044932980823097394) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946281)) (node (node (lf 14026940553) (lf 13423370312) (lf 14026940553) (lf 14026940553)) (node (lf 64324987412501) (lf 1098994318964588586) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002143725928598) (lf 936849888971784234) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443580601)) (node (node (lf 88520954929289) (lf 94568200896536) (lf 88520954929289) (lf 88520954929289)) (node (lf 138550948823212) (lf 936856483759947784) (lf 138550948823212) (lf 138550948823212)) (lf 843877) (lf 3547567))) (node (node (node (lf 40133315338247) (lf 3424597) (lf 40133315338247) (lf 40133315338247)) (node (lf 8412526037914533249156) (lf 7822338316140471222316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 936838892378947604) (lf 5302231115) (lf 5302231115)) (lf 16846282987)) (node (node (lf 112711552868493) (lf 10200834072) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185293) (lf 116012436520972) (lf 11611185293) (lf 11611185293)) (node (lf 1080978823360086160) (lf 1098986071956291652) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16175177937)) (node (node (lf 46732801122323) (lf 16107462768) (lf 46732801122323) (lf 46732801122323)) (node (lf 16443187381) (lf 1098994319904112696) (lf 16443187381) (lf 16443187381)) (node (lf 761883) (lf 936856486981173304) (lf 761883) (lf 761883)) (lf 16980599019)) (node (node (lf 7969822190145161560200) (lf 7527172385566955733016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 565315) (lf 828750301762093068) (lf 565315) (lf 565315)) (lf 1925283) (lf 3277077)))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399830) (lf 954873077803057180) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 9002776796880513089548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676933)) (node (node (lf 110510650499205) (lf 3342691) (lf 110510650499205) (lf 110510650499205)) (node (lf 11342766217) (lf 139650460008506) (lf 11342766217) (lf 11342766217)) (node (lf 12249124504285601103884) (lf 882795697656070180) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 132507057823949)) (node (node (lf 13892722831) (lf 10603749406) (lf 13892722831) (lf 13892722831)) (node (lf 1417385) (lf 122608701145156) (lf 1417385) (lf 1417385)) (node (lf 8117540287063797563540) (lf 936846590034198564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724936101521842143284)) (node (node (lf 954862087250813074) (lf 9663905808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639449) (lf 8707529810309797806088) (lf 3825639449) (lf 3825639449)) (lf 1663131) (lf 16980549853))) (node (node (node (lf 2483200005) (lf 3162419) (lf 2483200005) (lf 2483200005)) (node (lf 88521290481808) (lf 139648580960286) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729259987013) (lf 747685508603494414) (lf 57729259987013) (lf 57729259987013)) (lf 15503777959)) (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380184383522) (lf 138552290541646) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 61028197556295) (lf 828755800662409258) (lf 61028197556295) (lf 61028197556295)) (lf 16175194347)) (node (node (lf 88520417992841) (lf 12080021539) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213615283) (lf 950352991003951142) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777863) (lf 9003056033251550101540) (lf 1777863) (lf 1777863)) (lf 2023655)) (node (node (lf 1253401) (lf 9664462864) (lf 1253401) (lf 1253401)) (node (lf 12550824107) (lf 9002749773083725561864) (lf 12550824107) (lf 12550824107)) (lf 794719) (lf 17047716080))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 7822338313941447966760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502109321) (lf 801728704534691860) (lf 119310502109321) (lf 119310502109321)) (lf 16175145129)) (node (node (lf 42333143932939) (lf 3506557) (lf 42333143932939) (lf 42333143932939)) (node (lf 1351139264859242508) (lf 950352988990685192) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 132505178595533) (lf 855785095008075832) (lf 132505178595533) (lf 132505178595533)) (lf 202317723713644)) (node (node (lf 3422724115) (lf 13691805772) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 950367285460631602) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 8707718980185845383210) (lf 5973385241) (lf 5973385241)) (lf 1777849)) (node (node (lf 119307817394325) (lf 7822230218754297856024) (lf 119307817394325) (lf 119307817394325)) (node (lf 16912908460) (lf 1098992667415445512) (lf 16912908460) (lf 16912908460)) (lf 876647) (lf 3293449))) (node (node (node (lf 40133315338245) (lf 3359067) (lf 40133315338245) (lf 40133315338245)) (node (lf 11342766215) (lf 113261777895476) (lf 11342766215) (lf 11342766215)) (node (lf 99740291179273090748661770) (lf 6789203541226405904404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9224444023324234301610)) (node (node (lf 7527046280383705464964) (lf 1135014318682636312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400999) (lf 116009215361044) (lf 1400999) (lf 1400999)) (node (lf 942163) (lf 1062977066146562152) (lf 942163) (lf 942163)) (lf 1990771)) (node (node (lf 46732801155093) (lf 16912769148) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154597) (lf 1062965523690389572) (lf 16443154597) (lf 16443154597)) (node (lf 614427) (lf 1098992670636671032) (lf 614427) (lf 614427)) (lf 17114816699)) (node (node (lf 1946378251) (lf 8855392002071987912728) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 1062937482385784844) (lf 1663171) (lf 1663171)) (lf 1876069) (lf 3424537)))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 88521357615255) (lf 1144046255204073500) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302198343) (lf 7231952416195958210572) (lf 5302198343) (lf 5302198343)) (lf 15369543845)) (node (node (lf 92919001391241) (lf 3342697) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524453) (lf 131954818023496) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 1071946882005975076) (lf 130306155323589) (lf 130306155323589)) (lf 139104127393965)) (node (node (lf 10671480967) (lf 954870333990141982) (lf 10671480967) (lf 10671480967)) (node (lf 1974441) (lf 134155385176180) (lf 1974441) (lf 1974441)) (node (lf 729171) (lf 9002812838871671652388) (lf 729171) (lf 729171)) (lf 16980549845)) (node (node (lf 1237015) (lf 1134986279256293392) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 801728703729385480) (lf 12416622745) (lf 12416622745)) (lf 6510321741) (lf 14093884496544902398014))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 7527082322370501181480) (lf 352291) (lf 352291)) (node (lf 12101532535098123534404) (lf 855771899660582926) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 13282160193960349040712)) (node (node (lf 5033517067) (lf 3228021) (lf 5033517067) (lf 5033517067)) (node (lf 12550774955) (lf 138552693194836) (lf 12550774955) (lf 12550774955)) (node (lf 12322920488879339945998) (lf 1044928582776586282) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16175194319)) (node (node (lf 14026940559) (lf 12482723875) (lf 14026940559) (lf 14026940559)) (node (lf 8929061900174174208146) (lf 1004403883382341674) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023635) (lf 8560090982201348735014) (lf 2023635) (lf 2023635)) (lf 16577896681)) (node (node (lf 10330573011789929414664) (lf 7822320286348798918672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16845856939) (lf 936842190108573704) (lf 16845856939) (lf 16845856939)) (lf 1827023) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 112161729380396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906121) (lf 114359947919380) (lf 128107668906121) (lf 128107668906121)) (lf 1925227)) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234469) (lf 122609506254856) (lf 11611234469) (lf 11611234469)) (node (lf 132505178595473) (lf 1062950677867495480) (lf 132505178595473) (lf 132505178595473)) (lf 16175194349)) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 1099000916571226162) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564368585) (lf 8707691962986127622194) (lf 14564368585) (lf 14564368585)) (lf 8523849851)) (node (node (lf 101715631349897) (lf 109961363914776) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705567) (lf 720657313635139596) (lf 69823216705567) (lf 69823216705567)) (lf 1925349) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 138550545711156) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 936849887495389204) (lf 15772278987) (lf 15772278987)) (lf 68726792478765)) (node (node (lf 1171471) (lf 1597468) (lf 1171471) (lf 1171471)) (node (lf 1564839) (lf 950360686377500692) (lf 1564839) (lf 1564839)) (node (lf 1990867) (lf 6567788577942053109796) (lf 1990867) (lf 1990867)) (lf 16577880243)) (node (node (lf 83418980840614172431630340) (lf 17047249022) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228325427) (lf 1099008065611399276) (lf 4228325427) (lf 4228325427)) (node (lf 1810643) (lf 9003074065242245660740) (lf 1810643) (lf 1810643)) (lf 14020088513050675347548)) (node (node (lf 10671579275) (lf 11274616860) (lf 10671579275) (lf 10671579275)) (node (lf 46734143692805) (lf 6567779557548658819084) (lf 46734143692805) (lf 46734143692805)) (lf 7047258149) (lf 3440925))))) (node (node (node (node (node (lf 548883) (lf 3408159) (lf 548883) (lf 548883)) (node (lf 1279038238836817932) (lf 13690830876) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840344261) (lf 9002749775282748817420) (lf 125907840344261) (lf 125907840344261)) (lf 7852564517)) (node (node (lf 79791760605869320014209030) (lf 3490145) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 109963645616186) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710733) (lf 1098992668220751892) (lf 59928551710733) (lf 59928551710733)) (lf 68726792233005)) (node (node (lf 9961593097067773902854) (lf 131954482479132) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1958031) (lf 122606553661476) (lf 1958031) (lf 1958031)) (node (lf 102762974726248130400632900) (lf 6789167521225479897124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329415221)) (node (node (lf 117110136283283) (lf 1144026468625399884) (lf 117110136283283) (lf 117110136283283)) (node (lf 7986470969) (lf 6789032397843495747592) (lf 7986470969) (lf 7986470969)) (lf 1827019) (lf 2072827))) (node (node (node (lf 872488965) (lf 3162411) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104910) (lf 109961766567966) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893181639) (lf 9002839847275296391180) (lf 13893181639) (lf 13893181639)) (lf 7449927719)) (node (node (lf 7379382255801213173892) (lf 3342701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524425) (lf 13690994764) (lf 12416524425) (lf 12416524425)) (node (lf 130306960629901) (lf 882796797167697958) (lf 130306960629901) (lf 130306960629901)) (lf 9298240007367613317292)) (node (node (lf 9346855575561) (lf 13087604776) (lf 9346855575561) (lf 9346855575561)) (node (lf 131952939434128) (lf 950360687451242532) (lf 131952939434128) (lf 131952939434128)) (node (lf 778311) (lf 936853187104063524) (lf 778311) (lf 778311)) (lf 139104664330421)) (node (node (lf 188423) (lf 94567664025616) (lf 188423) (lf 188423)) (node (lf 11585104751532957909018) (lf 1062937482117349384) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6241820701) (lf 17114816751))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 113260972589096) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 6789167509130851991566) (lf 110514274869385) (lf 110514274869385)) (lf 13282160193960214593576)) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 855781796473192498) (lf 131405532684431) (lf 131405532684431)) (lf 17114718415)) (node (node (lf 14026940557) (lf 1080971125435793466) (lf 14026940557) (lf 14026940557)) (node (lf 64325255864371) (lf 1062965521945559082) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023623) (lf 8707664936990316838954) (lf 2023623) (lf 2023623)) (lf 2007273)) (node (node (lf 88520954929301) (lf 6641584554839210524696) (lf 88520954929301) (lf 88520954929301)) (node (lf 16980074669) (lf 936849886690082824) (lf 16980074669) (lf 16980074669)) (lf 1585320401457348696) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6641602578041397330052) (lf 138550008840236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443769480) (lf 6272631656766815633428) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7181262891)) (node (node (lf 112709673787531) (lf 1597475) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218149) (lf 1004396184787566604) (lf 15906218149) (lf 15906218149)) (node (lf 1080978823360118984) (lf 1098982773421408318) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16175177961)) (node (node (lf 15944596496403) (lf 786499) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573461) (lf 1044951124375568440) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777817) (lf 9003074055346641010738) (lf 1777817) (lf 1777817)) (lf 8255332411)) (node (node (lf 7969822190145161576596) (lf 131951596797976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325151) (lf 747685508469276684) (lf 17114325151) (lf 17114325151)) (lf 1892547) (lf 3457297)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 10478164980977407000588) (lf 16107044892) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 7010528436916257636364) (lf 117111747289221) (lf 117111747289221)) (lf 15638241477)) (node (node (lf 92919001325703) (lf 3195235) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766245) (lf 12483035194) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 801730904363253796) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132507057873101)) (node (node (lf 113809185431687) (lf 878304192522305566) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040386703) (lf 122607493185586) (lf 16040386703) (lf 16040386703)) (node (lf 121510330671253) (lf 9002776810074652622884) (lf 121510330671253) (lf 121510330671253)) (lf 13724936101522781667380)) (node (node (lf 117110136283269) (lf 684626310076760080) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544570687510) (lf 936826796945555464) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 2056403) (lf 2072813))) (node (node (node (lf 1409392645) (lf 3326251) (lf 1409392645) (lf 1409392645)) (node (lf 88521290481808) (lf 10603986974) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893165191) (lf 9003074034455920082956) (lf 13893165191) (lf 13893165191)) (lf 15638257831)) (node (node (lf 7379454317793767399556) (lf 3441009) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1400875) (lf 116562057658446) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1071947981517602854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826438324303)) (node (node (lf 149534722342920) (lf 13087637548) (lf 149534722342920) (lf 149534722342920)) (node (lf 7718002739) (lf 1062972118612672548) (lf 7718002739) (lf 7718002739)) (node (lf 103367511432038938879508502) (lf 1071971071530221604) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 974951)) (node (node (lf 10671546515) (lf 112159850332176) (lf 10671546515) (lf 10671546515)) (node (lf 12819325099) (lf 6567779555349635563528) (lf 12819325099) (lf 12819325099)) (lf 14832804045) (lf 2089213))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357437477) (lf 138549740404776) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035269) (lf 738678309751390228) (lf 128107132035269) (lf 128107132035269)) (lf 15638241481)) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 9372081013107238862932) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 1062947379332612146) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1657386792662171752)) (node (node (lf 14027071633) (lf 13690830883) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 1099000916034355242) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 8560118005998136262698) (lf 1777753) (lf 1777753)) (lf 16443449529)) (node (node (lf 101715094462601) (lf 98966247473176) (lf 101715094462601) (lf 101715094462601)) (node (lf 16912957620) (lf 1044949471886901256) (lf 16912957620) (lf 16912957620)) (lf 876645) (lf 3178761))) (node (node (node (lf 22541666164743) (lf 3359063) (lf 22541666164743) (lf 22541666164743)) (node (lf 8412526040113556504708) (lf 102266661453876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996939) (lf 8707601874500905631764) (lf 5167996939) (lf 5167996939)) (lf 16040943819)) (node (node (lf 112711552835717) (lf 10939990040) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906218149) (lf 1062972117002059788) (lf 15906218149) (lf 15906218149)) (node (lf 1080978823225868432) (lf 127557308776552) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1974505)) (node (node (lf 15944596496389) (lf 16107044931) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973625493) (lf 1099000916973879352) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 8707746009480191049784) (lf 680011) (lf 680011)) (lf 16980598971)) (node (node (lf 1269787) (lf 7822320290746845429784) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 882793497290637324) (lf 614467) (lf 614467)) (lf 1990851) (lf 3293461)))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399822) (lf 954875276826345500) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 6789203536828359393292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676901)) (node (node (lf 92919001325701) (lf 3178857) (lf 92919001325701) (lf 92919001325701)) (node (lf 15637749927) (lf 112163608428616) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 114360216453156) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091597)) (node (node (lf 10671480971) (lf 13087522846) (lf 10671480971) (lf 10671480971)) (node (lf 1417361) (lf 14161674400) (lf 1417361) (lf 1417361)) (node (lf 9003002018649834406036) (lf 8560090981101837107236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980549875)) (node (node (lf 7822230218758660702340) (lf 918813493921284112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825541145) (lf 738678308946083848) (lf 3825541145) (lf 3825541145)) (lf 2056347) (lf 16980484317))) (node (node (node (lf 4630683653) (lf 3227955) (lf 4630683653) (lf 4630683653)) (node (lf 10805772432) (lf 9371900839435329765406) (lf 10805772432) (lf 10805772432)) (node (lf 40136939708425) (lf 765699907113009166) (lf 40136939708425) (lf 40136939708425)) (lf 1908841)) (node (node (lf 5033271307) (lf 3424627) (lf 5033271307) (lf 5033271307)) (node (lf 10994736873683535806474) (lf 139651802185806) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028197556239) (lf 855777398426681386) (lf 61028197556239) (lf 61028197556239)) (lf 132507192058063)) (node (node (lf 9731956873) (lf 12080930868) (lf 9731956873) (lf 9731956873)) (node (lf 837768498751226002) (lf 116012436733990) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 2023641) (lf 9003074047650059616292) (lf 2023641) (lf 2023641)) (lf 17114783987)) (node (node (lf 31337759301653) (lf 131951059927056) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550824091) (lf 6567788562548890320904) (lf 12550824091) (lf 12550824091)) (lf 778319) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 98967589650476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595131529) (lf 828750302298963988) (lf 128106595131529) (lf 128106595131529)) (lf 132506789159081)) (node (node (lf 15944059559941) (lf 3539325) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234469) (lf 950357387037261832) (lf 11611234469) (lf 11611234469)) (node (lf 114912858316945) (lf 882806692772347960) (lf 114912858316945) (lf 114912858316945)) (lf 202317723713640)) (node (node (lf 82814444134824463330082835) (lf 13825761358) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416622771) (lf 1044951123972915250) (lf 12416622771) (lf 12416622771)) (node (lf 6510288969) (lf 1062963872678117418) (lf 6510288969) (lf 6510288969)) (lf 15638143161)) (node (node (lf 101715094446217) (lf 8855247886883911794712) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 9003074032256896827400) (lf 1564735) (lf 1564735)) (lf 942183) (lf 3326217))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035920284480454790) (lf 116560312827956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 936846588960456724) (lf 13893214411) (lf 13893214411)) (lf 1941613)) (node (node (lf 918828891648401546) (lf 107212987154460) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564843) (lf 122606285127700) (lf 1564843) (lf 1564843)) (node (lf 679955) (lf 1099005863165591656) (lf 679955) (lf 679955)) (lf 7852679219)) (node (node (lf 29139004465157) (lf 16912449603) (lf 29139004465157) (lf 29139004465157)) (node (lf 16443154581) (lf 1098994320709419076) (lf 16443154581) (lf 16443154581)) (node (lf 1007643) (lf 8707908139066776682552) (lf 1007643) (lf 1007643)) (lf 16846315707)) (node (node (lf 3959660571) (lf 9298113859841822457880) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1071944681640542220) (lf 1613893) (lf 1613893)) (lf 7315726437) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 88521357615247) (lf 92369580261406) (lf 88521357615247) (lf 88521357615247)) (node (lf 6912811079) (lf 936849886958518284) (lf 6912811079) (lf 6912811079)) (lf 1892455)) (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342749833) (lf 138551887888456) (lf 11342749833) (lf 11342749833)) (node (lf 114912724033677) (lf 1098968479770247204) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007368016167116)) (node (node (lf 113810124955783) (lf 1080971123556745246) (lf 113810124955783) (lf 113810124955783)) (node (lf 1974417) (lf 950352990869733412) (lf 1974417) (lf 1974417)) (node (lf 729159) (lf 7010591500505180471332) (lf 729159) (lf 729159)) (lf 16980549813)) (node (node (lf 2080579607) (lf 1143993478645252112) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 828750301493657608) (lf 12416524441) (lf 12416524441)) (lf 8389402717) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 7822230227550390878248) (lf 417827) (lf 417827)) (node (lf 12101460469257547055112) (lf 882793497424855054) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 13282160193960349040680)) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 139652204838996) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879339913230) (lf 1062942981286101034) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 140203773485263)) (node (node (lf 88520417976457) (lf 12483584058) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376418857106) (lf 950363986388828202) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728663) (lf 936849888703348774) (lf 1728663) (lf 1728663)) (lf 16577896633)) (node (node (lf 10330573028832560988180) (lf 8855355968876922372112) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 936846588155150344) (lf 105015911276715) (lf 105015911276715)) (lf 2089183) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3490125) (lf 13355786375) (lf 13355786375)) (node (lf 99517413531813) (lf 113261241024556) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 1044923084413141012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449976939)) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 950340894631034892) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579145) (lf 1098979474886524984) (lf 132505178579145) (lf 132505178579145)) (lf 16175194345)) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 12148170917) (lf 950367285863284792) (lf 12148170917) (lf 12148170917)) (node (lf 1777877) (lf 9002839868166017318962) (lf 1777877) (lf 1777877)) (lf 8389615731)) (node (node (lf 119307817394313) (lf 112160387203096) (lf 119307817394313) (lf 119307817394313)) (node (lf 8523341855) (lf 6051198665889813790732) (lf 8523341855) (lf 8523341855)) (lf 1990885) (lf 3326221))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 139650057355316) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 8707691946493453205524) (lf 13893197963) (lf 13893197963)) (lf 68727060930637)) (node (node (lf 43431850270727) (lf 109964249595932) (lf 43431850270727) (lf 43431850270727)) (node (lf 1368207) (lf 950367283447365652) (lf 1368207) (lf 1368207)) (node (lf 1728659) (lf 6789149506826970382372) (lf 1728659) (lf 1728659)) (lf 16846315699)) (node (node (lf 83418980840616371454885892) (lf 954873085252239432) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825623079) (lf 1099008066416705644) (lf 3825623079) (lf 3825623079)) (lf 1810635) (lf 1711436586065756268)) (node (node (lf 12550660251) (lf 11543085084) (lf 12550660251) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 6789140486433576091660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852630117) (lf 3473693))))))
set_option maxRecDepth 524288 in
private def p27822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed41dc8bbd05920b2c5c48bd101f2126e24d84a70b311cf61328bb102ba2e4c01a841906660e8c11c8adb15ba1cf41da8bbd117e0d545ea8e1d17a2378c41588c3102a096413c874d0e9e2f3c39f827f17713876175879307a922fe1328bb10472097440888c7104e0ad4159866501722f4c1838b8e8833091c1328bb104720d5c70e8339066e177c2f786f50df6003c0ae8bd51726181c01a835504ba205440b88c31152228c45f83cb079e0b64175877b177a2f4438986630a021414346841917991ee614982768397198c05a87b90395389e0ae8e2580860642710c4990b3138761ab82c70795106624284189c230b6c1624e0b8856008a453c3ed0a0a100244fc2471b051cf61328bb10c0e2f541328bb10bfa1bf63a68bce8d27184c1328bb1004a00e401a8031179a2e4c5c483f10a22382a348cbd30c4e19947084005904e207415a82b30baa001413941cb83962ee44088265176200c41758bd10c06360413d827f178e1d4c5e741cb908a20441328bb100622f2c56d8add0486072c5e7862f1c3a2efc34883410e7a360413c8e21179a227c5e8869317aa0d441aa8bc7172609dc6c1806300ca1bf43abc7570a991a4e5e682790df61ba430583ed0cb61d2c219846108020fcc28086930e51227e1f68265176220440188d8104f2227c4228663114e12246f886cb07fe2f54219860d0cb538861a08265176238845ea874d178e0d3c5c9815d1c47012c28881989c43183c1a0862f048609945d88adb15ba0d545c982771b060c6403186fd088a196a39ec34104ca2ec42fa86030c0e18245e88bd5179a1bec1f886930e521d342888bc7069e2e4a348c62f048609945d8823915b62b7412e82550bea180c303860904f22f445ea8bcd0df60fc42f986910cb61cf4222806304ed38760e58bcf102209945d880310472387412e860717aa0df470fc74d178d38760e58bcf04ca2ec41a1834b178e38663a68bd48397227c4088265176200c411c85fd1b02097413c8289178e0bac5e881cb0d9a0c045e941cb8cc60d04121826517622b6c56e868b114e12145e68e19177e0e842b3873f17aa0d545c98d8303961d0c2f2854d1c37019413b473f84861bec39f833b002e057c13b86350a9938661328bb106920d2c5c98bd51c2f012c3374e158df6360a101c2030402008a709c0b50cc60ada708c23d103a209c1398005056d383e41587bf1b7522f63328bd28f6f1edc00447bb8f7600223cbc8bd1186228a3c5c7970f16030245dc8bb11922262706c3f11c17129420c4e0987da181428284029c0f0e245dc4835848201241b9826e8fef231c41a47cd83861f343fb4e058b2612ba701c71302fe38063e288c09bff0fc420c4dfd8c52196a6fdc84b1bf322a445f4df78dee1f0642587c1117e1c42176c241008a0bb413348a78cc608f405a84890d16227c3dcc7b9104e0ada3e4c7c9114d37d6463881c9be70904026861d04d937c62ff83ed00661224201870b0d1937be3a38bce9bdb227c34547bf8f7e20826f5c5d90f9222526f4c1d31745379e1f98061098e18c42184de5876a2ef26f1c6630569373e1c18bb8912f225c31f4dc784821bec30d826f001e0cea6dec8c9105109966de8dcf1b7a0a3c6e382649bc300243888de10f6d09961718dc5179a0904134826504cd378646388b89b8f0b8c6e38bc706fa0d7c5df4ddf85ea2ef26eec38317951b7605a82bb0cba19943318bd317a21b743c986a09bb719ac37586a09ba30c7451c4dbd97720b8c6e38bc71ba22efc1c18dbd179537666e987d89b7b09041af8dbc9baf0fc4026861d082937561f8804d0c3a105a3f7c55f0a311f163e287ee9ba7231c4134dd185c6371c1bf8bc69b9f0bf45e54dcd82862e8a259c5390eb112b6259857f0959229634680e5114a1f7643e87dc9b971f6c424c8c31091372637d833c9b8f0a741208dc5179a371c132836904d109960248b93008a2e24012800f07da09042ef85f50c22185c30d8265179e2f445ea84890a0a100c42288490f721efc413888d114637245de823d0cc602d416682b90d1a0e8c3bd83d29b930bec17a8bd31772197c310823b0bb21bdc19d8bbe9b8f0a74120836904cd3716120804d0c3a09aa6e1c8c310293706301803504b9032e33980cb058936fe3df88910bb136f61d683370672003c2ef826e8d471a8c2ee86a69b7708f402b82729b73236c4024db780aa188c1394d998b7a36626dac23b047208f467d445381860b6c078444588a611142a64db38cda1b223bcc7790eee17ca6d8c69b045611a60fe802288c711a429a84628cdf0fc42888619083119b6337866d0b3136be2b281e88edb1db43da4dad8aca07aa6d5c8810c8f233c43546458c8e17343224da990da23143fe4da78ff6369646788809b4711b42464da188fe13426cfc29d1929367614e8be48edb15342cc87350e621db42f948678b7e15343d285988f971f2c4334d9b8b7a109c23b84d30995366621384ce9b2f11dc2544d9587c2276a6c9c80511b61fc26c8c79d1b1f203444488e29b1b07dc1d341ed8ce616620f1c1ed0a72078a064c3bb01920b12344c6630d111a6e0d781fb04551a4e349869b0be5362e0ff82249b1316d42a8859b0b8d361e0d282149b0b167424645c38b6a03162ac85c28183030406285989b07057419d4d81847209626bfc04301e5) (q (ReplayFast.packedGroup 6 0x1bf20e5c24f03962f4a127c003179603ec5df83011c0d072e0e58bd100062f2c07d8bbf04ca2ec412788c9105209445de825581f62efc0018bcb04a70bd4703425184720e941658de2849f37bc44c81cb17a21b341328bb10e9218fc1448bc68397000c5e580fb177e09945d882390d26184c0e58bcf05d61e4c6ed8bbd074a00145dc82ff171e02e415d882b1186205412782890e922f1a127c265176208e412d824d86820f520edc13301e1072e37486130d26000c5e580fb177e09945d8823905d61e4c350866b177a0e940e58b8905921b7441588c3102a09741a18e1e83970bac37486130f261a842f685e30d4612940028bb9052e1d2c32d8e1b08c100160018bcb01f60e245df400384ca2ec411c800505ee2ef400182c705960b241278bd117120bf4181830517722e3c5e9827b04fe02e43328627178e2f3c37481db057620ac46188910e9a03ec5df8265176208e45ea81cb0dee17620edc26517620bdc5de800305962f4400282fd177209fc5e786e9060a2f4c313866506062e3c05c805705922e24127824d058e03ec5df82390746076c5ea86f70396176444a88410f8e0cb400441cb8c162b6c56e83ed179a129402386a70f1603e2001c003118620ac24d4003800a03ec5df82651762205444881cb05fa0c145dc8bd304f609fc3328627178e2f3c70c823906961bdc001825c839720dc3de800501f62efc1328bb104721744301860704a22f445ea81cb1726055419883a303b71e4c002826517620bf41758bb9079a09ec1b68bc6839709945d8860717aa180c5e88609179a001412985d30472012c288866f094a2e2405a82fd06062ee45c7827b00ae2f1c004837102a60662002c2b301f62efc1328bb105ee2ef40ed8bd10596072c1a5834317aa2f1c195826517620b2c30182391bc6001441588c7118620444108259000209cc31186fc83b70bdc5de8265176208e40ed83a306060c145c78bd3017219943138e0f0575076e07d8bbf04ca2ec40ed81cb06820d2c5ea8793079d072e17b8bbd04ca2ec40e585cd10222e3c46383110d21076e17b8bbd01f62efc1328bb104720b1c1818305171e2f4c33286271b76207440f88c71192204444781db04aa2f5430386f704b6000e00185d884ab1e4c1e841db81f62efc1328bb106820d2c1e6879317a9072e1328bb10472095412b8025007200d401886030c0e2f345c98b8917a22f54252866e81f703ec0e583ad0b9d072e1328bb1056a2e2401881db01f608e40e583a3077e1d3c5de873d04a9072e0e58ddf04ca2ec415a8b8904722e4c4268bd1059e370440888c7104e0d72426c1cb1bb90ad60ed80fb039609945d882b50b9e0bdc5de88bf05962f441e583631bca0d845ea8819172621f401a884d1746050c07b8485094a38245e648bf81f60ad417b8bbd0b9e076c1328bb105fa0c0c5dc85cd171d126e18288bd04ca2ec411c83031b050ad61d680fa83b703ec0ed8bc704ca2ec413d82b385fa2ee207dc8bf05661d3c5c481cb04ca2ec456d8add076a0ee41db8bbd05962f4424d8dcd01ef03dc00680fa8567072c6e7836104ca2ec40e582b51bd22f543038dcf068222fc1d18239172600d41da825d177a204446388271472076c5e38265176208e413d8bb905fe2e3c05c82b29bd30d8c6e7c1db178e091c1328bb11c26295a15acbcb03b62f1c6e782791bd22ef445f83a303b62f1c1238265176208e414b8bcf0bfa0c045e98665056a20ac461881504ae0d04709c34f06a22e4c70a8bd49bd30ed445f435d84ca2ec411c835d1c262ef26f2c265176208e41b1836117aa2e4c303803504b522fe0e588bf17a237763c783d0917f22fc1328bb10b9e072c0ed8bc7047209ec5dc82ff171e377417a8bbd0cc602e415b882b118620546e08b931bbf0d841e54ddd84ca2ec41658dde917f22fc1328bb10c06173c5e581db178e08e412b8811118e209c1ae8bbd0cc60e0c5dc82ff1b07129c5c7435d83b60d745e348bf84ca2ec40ed8bc705960d745de45cf83b62f1c1328bb1069e0d445c98bd5048e22fa0e5c5cf17720b645de82fd0395173e16c8bbd058e076c5e38265176209ec0e58303171e17341a0834f06a22e4c5ea86fb113d173602b82390b9e09cc2e685d504ae38ac25345cf8472207440f88c71192204441482570b9e129a0e5c2c704ca2ec411c82eb05d22f440e58b88917f05741b38dc8894f02e415b44198ac619643ac435d85ea0bdc6ee8bb886b70fb4244840283b710641328bb11c522f440ed82cb1bc9076e7148bd104ca2ec4253835d17aa181c20c83a30472076c5c4803106ae0ed45de8663016a0ae445f882b06aa230c5c9881504b209e46f483a083b70ba42538419048e09945d88adb15ba076c0128039006a2f345c9835b1b061bfc1ad83b707aa06642d88e2d8b32030471841db894e0d745ea824704ca2ec456d8add1c5a38bc1a0835506762e4c37f8043033206441ea81db0b62166406085131c63126407c4e2f84ca2ec4253835d17aa181c20c823904ba379440888c7104e38a45e88265176210641d182391bc538b61db84189c57374c408435d848e0d7437d833a9c530d5c175878f07a9387643e884c8e9f09945d882c91bc91cfe6fa88108e7b2044463882704ca2ec411c8305117a0ad2253c41904ca2ec456d8add0036003c0b0873d058e) (ReplayFast.packedGroup 6 0x3b14381870b14ae0e747638ecb1d9b1d3c5104ecb8b6a296c51c8ec98b8206ac11681ff134e01ec72286370eb21cac3ce83d7045603f40974e458aa61104221841b0a5210741fc879b14be297435484d51c893b1e1ce875d0b6a2c443a7872d14421e7412cc3d704b13b1672f8a670eba298c2a985ad0ba316d42e846a78f0205ec3534ec3873a295a709c5b51c253b06084810d00453afe35d8da48bdb16b42f64ebd8356390275dc5b50b8d3ae66d18a5e9d6f2e240dd4eb5919e23343c04eb386d60e82758c5bb033e085270fc2411c3d3abe0b28bd29d5b135c2544e379c6e36c2755c8c510a13aa64458b8f1007210c4014ea7835608b404f81e49d4b07c46c34ea391b616e446c879c9d4316d474e8e129cbf1ebc5348a631cbe296474fc5b90b42172474ec87f1d37236c46c8e949d33155c03d863b088204bc36b841b083a03f4354854d14be16342684e958eca16e41ed8e948a5b16843b281f707ba14b42918e978a42364274ac72d0f3920363b283db101939fe73f89a69b27170421384db1b251c9e2b087269d2703ac0114e9189e2142270ace1514bd3a3e2d38e649d1b10742204e618b563982457c8c5115d3a0e0b28e1b8abe386a72fce5f03e216ec53185a11d0627340628e8d10fd3a0e72f8a6303e2159c7418e8d91b620147434e8b80d2027c09789a69d1305ec1054e838b421fe443f8d8914c213e438e8e829d0f361c742c7af14d117b60bd85ec8f87002443e87c29c7f16840f88e078b76381a393c7271c7d393e27c85b11c9d3a0e2d88e829b0f16ec1ef8d869d07082c0b285169d0317cc19a87009cff297407b80db17e139f644088cf0ff6083273dc54903c939e61b887e49cef210c3f441c591b621820ddc1c50a4606ea72fce5f144139d62bb856b0415386e27c8e1a8a2713e42894e7389f2095a72fc7af1cbd39c620384ac916322cc4584e6f94ba036c1084e5f94d2298c2da83c514ae28e41c983e11cde1cb42d085b503fe17040d5822b01fa048452f85c910fe236c43088d90f6629943568e5e9cdf27340b88e6d834237ba734c1ef0415386e38e8e1a9c8f15547234e3f89f216c471f4e6783561704116822303d6079c0848e66902b0e5c4e681ab0b8208b440a8e689cd7070c3fa88c511060312734c92b125e0e441c981eb03ce295c733c1831ca939960b9820a9cc72b740df4d918b723642719c1f71c65398606d82089cbf1e6c2b984bc9cbb11dc2cc4e438b6a167c3ae8e429cb7200444488d49b23364410a4e5982ca082a72bc09f1b593956049808b004520fe467883e9ca71074437c8db10de14ba728c5770e79393e2b085169c9b2384432c8b310c9392e34b84e3095d36166c285750419392603c81c29c8f05cc0df4ddf8b760f7c6ef4e4588ee1322721c79d0f16171a720c5c107ca362a71fc18d0a2d38f6317865a9c7701e40014e398182008a71bc117004538d63ae873c9c6705c41054e3180f238be0d081bc9c5301e40de4e1f8c2209a2159c20b056623626efc75d1bbe361a2e2c5570b89386e2d885169c3304546cd4e15824208aa709c5a10189384608882369c0f03140cf888b042a203e421880e9073231441c4def8b42156406281bf1bd3220c6f2c8c50fe9378e39a87310be5377e6c7873c9bbb233c46687829bb717041f08d8a9b9f17041f082589043208440247738ee61dc42f94dcd8086064400d80f89b8713f43b887008fdf13e43f74da58b7e1dd41f287ac9b27044c2654bd589f22f526c1c41b0a992f562d7851697a713e428b4513880a144a5e8c759179f18dc36b4bcd8cfe1e125e5c4f90a252ef644488869773057419b4b93834206fa5c7c1f704152e261058add86e21fca56dc1f1033e0bdc10a48bf9b2606fa057c1b108561532056c0ad001602ba45ec6c70f59225638c872111231b0436285f290db1c6c39185f2909b05cc2f6c4f10bd920ee3b18780906f16d46c4887f11b620146c348298ace079a413c395071d14b62dc852c9043236c43f452d8b8e21fc46d880511b214b240ec1fd102b0424111480d865636323f0c84310751d2e2cd874a8f1721fc3abc8db11b11d3e3ae8d8910fe236c46c873c8e9705d431a473d8b721cb41ef879c8dfb07e43b185bb034a0cac1ec83a7107e233c40382148dbb233c46646a791a219ac285469391023622348c6a301b619fc5fa466f8b9e3622335c8c510d918d627885510a1636ac6c44633919a233c46e461f90d6233c3f9452d842a14b43ce45ed8a16178e43688c50ffa082a2e8c7810b8e173e6d288cc8b9b13e4390866d0be5129638187808937222440643bf9b4e082a1b8c8cf0ff50d76034812e86231d743c042f784160ad640282b391b61fe212cc1ab1b15095e2d784050a290956041881d118e1f3a129c6350c661532127c2430c6a386a0e5c5e90bda058419e4065808603e2003cdc30fc1001612280c31c21000e0018bcb01f62efc00283a504a62ef2002c0fb177e072c5ea86f704ca2ec4303834b00062f2c11c8adb15ba09545de80051772090c18082ff049e2f4c5c780b9057620ac461883711220cc41be8007178e176430f86210f722f3c03280630e8a1d5a0e5c2651762095c0e585fd1bdd095e0018bcb01f62efc703824f85ea0c0445e8bbc8397000c5e580fb177e072c1c4837d17722f1c1808bd30c42))) (q (q (ReplayFast.packedGroup 6 0x20c2420c8db10b120f646d883c8f8f21043e3487790822272427c841109d11d643e84748fab21f43ea47ed91521fb22ecc8c70bb11ede46387b68df322dc37c45d9911a176243ac8930bb121ce44785d88af321e42bc487190f615e242cc8750af1215e43b85788a5f21c4297485590e614ba23ac85708e91fae42a84748f8f216423a41578fd6055a004c7c700111ef63de80088b8b16d42e24e09834a08562dd82149b93006c19e45138aba16bc28947a18b721e826e3c5651d4d2ee61238bb89b8700dc7044da1848e37225dfc3651b8d2ec62de8da084df0904137426d848209b2208c3f10821105e1f884168e0313f438040c9848a03220b1c4ff02c509a6120826884d7090413542678482099a13bc24304ed146e27c851a8a2b13e428a451989f21462241c3f50905104e1f88412882b0fc420a44cb8b7a132a218c3f308610b1612282c4899b16f426644c98b7a1322267c5bd099d13462de84d08f5b16fc3d6426584ca2ec207dc0fb177d0cf6123833c867f091c19f433b848e0cea19bc247066d0ce612383388453170411442238b82088a6c5c5c11b1508962e08224844f170411347378e6e370a065c24501951a6e2e0869a9d7318dc14584631b8a325a115c5c104553a2e214854c9d03084c2ba84ba9c2b39ac52f846708ca13841fb8e1514b939ae21384db08cd38de52e8a5f1c2b19fc236848a91b306842e3c5590b6a39aa2bdc7cd1115145e402802289b300ec052425789be136475c8a5c849b03142af84f9125624bc72f8a390b8e23341268a570e4a063412b85170a3215ec6e2840b06f60f441d6833311b21d642a58daf03ce027c0488e370465236652e8a670ca6113c22b8a650d4619fc07d8d73050e34b245ec5bd084e1532428c7990eba1ed43c086530e061d622e3ca630b6a03142af84f91cbe299c2d68a5b0aae23342e3887f1106236c46288d910a2093452b8725031a145c28c857b0b02160c1fb8dc506f60f441d688bd0a961ccc0f48a6900d238d421f8a21083a385245ec7590c6e110c21e8069083a07a452f81ab144238d445e8a689cdb18dc221424d9cbe0932466ce5f073a0f52435c83f100d20760f381eb030a3952402c5c110391fee226854c8d4f1c2c35340c594c228e453180c5139a1fa60b981bb8b6a0e5c73640c59cbe299c53080c514c615442da85630b5a24ac49785c710fe236c40281bb0ff605940bd8a57073a1ed42df87331d921fa438187590c96193c3b9886b144208cc0f8809f1b5e067429f821507ae0f643d68a590d823a02435c22d064d1fa60628a630b6a397c5338a610aa216b42b185c703761fec0b2817b14ae0e7476487b51116210c3f48881119e233443584f10a0e0fdc7458233013e36bc2a4814f08c13a2e2df81650b5a24ac49781ab03d202640488e8b01fa36c43c083e50ec62962764c1e3013e0c9a763ce9514b1221e0f381ab1d991fee5328a630aa2299c2d685b50b8e221c44488b51102233c43587fb09e2142c45787030e16296452b87b5073a1ccc3ac86370a1314245108da51d8b1aa436b45098b5a3b3a0ddca631cbe299c53080c50aa216b42da85630b8e220446788cd125624bc32981bb0a1205940bd8a57073a1ec4534875d1d8e1c0c3ac854b0a7a150c39581e91c86027c04c809107ae0f6c1198db114b207fc08b80230666058a284c6530aa216b42da85630b8e222c42187e91102233c435887f11b62364278892b125e142c28487030e160fdc52b839d0eb21ec42a585430a8e1cac534846508be390c71a8069013e026404884df07ae28844d38db114ba3a6607e80db025506ee0628e5f14ce29842b181bb02ca05ec52b839d03ce06ac51082598e9e3b220ddce5f14ce29842a885ad0b6a171c44088cf0ff621fc46d88d9115e296412c8ec8818b298472f8a670b5a28e452d81bb0ace2734531817300fa16d406248af8b5a2e3a0ddc1bb14c117b638585ec90c307c46ef485f915e21423fac8d51112217a353c4f10b5a1a9a0ddca5b14c6218451c807d02e616d472f8a670b5a03160628883118a1fd41cb81ba90c3397c1e88e5f14ce296c53189cd1d8a29942d685531d762204467888b10861fa444188c510a2221c44488b50ff621fc46d8805147218ec2da88610e16295c1ce87b50b7e1ccc3ba8ed11d3228840f881a5042a0f5c3d686c714be3b5e20e820b1dab141421e4ed18b5a3af47688a211da70594767c1f10415218672f8a6714b6298c4e68ec514ca16b42a98ebb1102233c466888b10861fa444188c510a2221c44488b510d61fec43f88db10c2201451c863b0b6a13c4285850702ca05ec1fb83f914ae29741ce8ecf0b7e1ccc3ba8ed10f021e142bb85730cee083406784ad1d32288411981a5042a135c1eb8a5f0f5a107435484b89d3306ac1168e99134d3b463ba85bf03c6079c75e8069033a288422081f1042a10741eb88bd14bd3b3e53385ad14b6154c5318ebb1102233c466831114d13b1672f83d11d8a3b263d88a689d8b298c51c8e5f14b627342a98a670b5a16d42e3888b10861fa444188c510a2220446788cd10fe236c46c875d1d8a3b2c38182591d9a0e442da8ec884b31d742da874f0e5a28843ce85c104b13b2e3ae8ec78b5a1e02762ce5f14ce1d745318a5b0aa616b42da85c71116210c3f48883118a214443f88db11b2) (ReplayFast.packedGroup 6 0x325a73fc7331dea0f7c5344e6f90ca2212717c1ab03d5273629584ba91b30fdc232425794c629844ff80c5011a028c2cd8551073e196475d88810c8e095c0b2850b1d221c0c1fb8e36918702340d58a2111530f640fc8e08902b1cc419c46e18d5a12fc25e852b0d2315d410944e994ce0234381870b1d863c8212bceeb1b5d023604687b30d21023653389cd13fe22a44d38a630ab2384c4418de504ae296c03c8e2f139a22a44d389ff14c6168452d807911b2230c530855f0d22023432a8e13111639dc7808edd02e2205452e8e7f14ae15fc06d84e90e4a04ac3ac86e101fa39b62a384d084af27344ff88a9134e298c709888110b20dc42d082571e5e39ba12bc8c314c2157c34889ff14c6168478088a9134e27340b28edd02e2297473f8a5701b61c9412b83f70a311a464618a610d2216c44e689ff1152269c5318e13110622042ac871d0abe20545e583f71c6229742898a5b00f23bfa718c0db1e191a464e688a9134e298c53386911e5e296c03c88c314c216bc4ff8e13110216842ac855f1c6239b41fb8bca9e5f27344ff8a631c2622044618a610a2638c638186dd06e227fc53185a1139a3b74740469194ce299445489a713fe3c0452e80f70d21230e4e68a630ab227fc0b985a11152269c70988810c8e3a441fb850b0e06220c6f288c31e5e38c452d4f2f939a023471b80691c5d3bfe7558de51dfd3cb61ee8eb09e57011c20a48558b720684396885511c61e6a794c6bd0991393625c8e4d0f35228626f88a09cdb298c75d88d911063c847558e6c9e4f0f5c3ce4f259d5610fa791c5630cb23c863ac87330f693bae2b185490a96119477587589e3f1c745e54f1d81fa08aa78dc4911e33216c3ff4f178cb2194420a4f1582022232789c86510153c463ae879a9e1f1d6431b84409e1b16ac1b88859041215d42464f0b808603c2784c5730f353c1e06080f48137026c20584609ca336e43ab8e511b0d1ace2f9847d0d661322782c1ff04553c0e00d81909dcf0f7c773873c9e0322a411b4eff8abe386c38e8165179606f41fb852b087d3abe3818eae9df703f477d4efd884e132a77dcec704553be620d84be9deb1cac3998ef49def1d643d8872b1deb390c5344eeb8e063baa779c47b095523664e6839111b13bc620e84ba9ddf18fc776c87311313b1e1f383e11d8e29a2775c3f70a0d3ba623c85989dcf238c24d82189dcb067c0f882129dc71af42664ee18b423aec0f88edf90fe36e4109478b8f163aea76ec17314c216bc40a4e858d5a3a1276dce910c8e3b664408eba8f9712e436787cb11693b360ad82229d9306bc0114eb98eba1e72753c59509a13a0673a87809cd719fc36a4e378ac61964464c8c908c9385629788df0f4537de468878084cb03ec1a182649bdf15d425d4dab9d7636ac2854dc1835e058a461c08d0736295c4e685590b3605d475d8de9118536de3e188749b63183c20a4bcd8b5a20ea5c9c3a307a12b6e33f86ce91b7013430e826e919f11b425c48c98a8e1d62463c5a10e061c745e68a66918b1d641fb86370879230e4e68391172522de24585730f05223e44780e2916711dc26548a1880a228240ac55f02ca05c440a8bd291530c6c04648a18cb2118a447c7bd0fb5023651c89cd011a27fc72f8a670b5a269c03b888e913b1d1c22f489380fa219a046c9cd011a296c51c807d13fe397c53385ad111f298c433c39711b120563928a568b8f00f402085148857017c2a6421d881a2f2a046c9ff1cbe299c2d680c5139a023410e84e509c2299452e86a314c619fc2e18881110a2164458814d085618dc36c442b974e157c51c8cf51c2a0a14214842b04ee32b210ec08d13fe273418f80c514c6397c53385ad14ca384c440888510b222c410e8a6514ce171c52e86a30cfe33c22e3c141113908762af8a391746219c75c888e811b27fc72f8a670b5a03142af89cd011a139426d84e114ca297c52e8a6308da19fc2e1888106e2216436e848b07ee1e0c3c28e750e06059428c408d863e023209ac72d0f3502364498069026a023404a89ff1cbe299c2d680c50abe28e44e6892b125e298c11887b507ce21e40ce821d102a171a44ec5af080a144c25684ab0c2611e4350489394ca27fc72f8a670b5a03142af89cd14c6384c440888510b222c44338637111f1d1c2898a5d0cfe1b62433c4631cd60fdc2028e368edb219c3b648518ef621422e6c7190b9922362db8e80903b158440e48898b6a37ba43ec5bb15b521362d3884c90f70d1c6fb48798b8236c231ac59b0c6902be2e080ae894f08ec253435b8c020d6a3dcc2430f71210e1428db68b9708e46e042178b76085a198c5b50b9508fe11f833084e708ec13942b7847a0ada15cc23d05710aee11e82ba87ff0fb41ff440187da1002201c3ed0805097611c825c897716dc25d450b89e2142a283c4f10a0d17262da85c88f3b16e43ce421b8b76086a109c5bb042508662dd82188f3f16e43cf479b8b721e6a3d1c5b90f4512fe2db84be897316dc25c44bd8b6e12f212dc23904b5055e421815690e32224438485591122152400c88910011ef646187bc8fa7230c3e94873919221ca3ddc8c90f75211e464884690272324409485d9192228242dc8b310b920ce45988328fcf22cc3f346f9918a1be2297c8c50a5d215e467885690b3233c42d4831919e)) (q (ReplayFast.packedGroup 6 0x4ec72f818b02ca1c9c52b85b10ac213e4495892f073e1c743d78bcb14d20fdc7228a5b0b8a21fc440883d06e2216421f8a5d1e2e1d642a58543101a29643b78ecf144207fc2cc846b091a036c4d3822d100a207221fca63011a000c53289ff0b42391452d85c511063aac2ab8561027616c438e8bcb07ee397c1cf818b030a13e4495892f081a1db45108d83087d1db65318a6513fe16847228a5b0b8a22041b88ed2887f17040d581eb00d2023c21f8023083607f423d876c9b0702340018a65031604ec39385610b621c745e5840d04de298c4ff85a11c8a296c2e288831d5622041b8887f0eae155c1fb8e5f073e059427c81d1038e3b3c51085c11cd218dc3a08d83087939a6495892f055a3b1c13a82ff10f1391604680030ac204ec2d8871d17960fdc53289ff1cbe0e7c53185a102ca196420280a30eb229742a585471b5a119c0a785c9134e38d6718888094cb000c70d813a918f220444bc3710dba3a02126c573092104ee0468003027607560c683d482771ed45318a670b3e02340018561125624bc4ff824d073e365c71a8a5b0aae171443f8db9038a04ec0ea81e303ce269c04b819d0a9206ac0d48a2100463b8444b80fd14be1b1c5d8413b94ca298c533859f13fe38d452d85c5110a22c44418eab11021b7442c8557011a09341cf80030ac2391452e867f118e2f4c28c8f210afe0fdc31b8495091610f436780db08da106c35489a714be134409d84c89c8b298c533859f13fe38d452d85c511021b74046824d0f6a1ccc2df80030ac213e4495892f0b5e2f543818bcd14b20c6c11981ab1b4a07fc2a686310b9938d6046824d073e298c5328a670b3e000c2b08e731e46297446388d51bdb2ef42e44d97811e06b47754a6188da2102496c7310e01104e02384129253152c0f340d18b2a12ba062c41d119d000e0018a6301a203143d98a66919b166c2a883f91db503160b28a610b3615446d5808d0ace2984381870b14ae0e744ff80c50caa36243ac88810a960dc43238a610b3605942a8850b0e060234495892f0e1627fc52b80c5115e060c0c4865514b21d6477b8e7f07ae28840ff82598456045e08b811d0045034606887b300050346068800304b2298a461c4d508ee3b8a12cca6114ce02342b38259144206ac0f389ff073e031244bc41d1e29221e71a8a2081a3000c3d980d08cc302340d5846b0b2a3bec25d45d989aa365a068c0d114cd13a62ec8dec84af198442040d194c6095c52d8003110e269c5308d89111639dc4418eab1102191c43f87570b361544046892b125e13a428482790caa27fc11981ab1dd601a404780970f6229a406888c31d8e297474c887881a317046c488831d5621fc3ab86cb0b6a1d74722875d07f60ff404681ab0ace36244458e7710fe1d5c440859b0aa213c42da892d125624a449784351d8e21e407e812b01a23ad438187590e5621bc3cd81a7034618843db8896918702342b38507087e1c0c20d8529083a1d6452f873309aa11dc2648a690d523c42284c509011913a6274808c910f29846c4887f1b72023411689ff1442096477f8a668a1309344ff444190423aea0eac39f013a078a001c08d0ace07540018a6304ae296c530859b125624bc2e2888106e211040b289ff018a0e7c7678a21035607ac047803d1e02048411181fd02b6008a220ca610b36171443f8db9011a159c2208a210356079c274c39f119a27fa220ce8703e227fa0eaca6314c2166c12b8a5b14ce17144408371000602342b381d5144206ac4ff80c5073e079c0b288af14b23af43da41d594c6095c52d800314ce29842cd85c510fe2204323855111063aac0ea89a7011a159c1b88db90b6a39fc4ff80c5073e11040b2850b115e13a452c86371da21ed2220c1f10aa239fc046856703ce221c0ce88c314d238247708a590eea0f5c08087ad0d8e297a0eac9ff06360312001ca6104ae298c2a8859b1d762204323844102ca3a4404681c703a227fc44288b106e221fc3ab81d51d9e2884116800302ca3b1c0908e690455000e52d8a6509da297c0018e8508761b5a0eaca6114c6166c53285511d762204323844102ca142c04681d513fe2214458837114ce13a4457863714b21ed43998508888302344ff80c51e5e0274119808f012e07342208a6314c215442cd8ebb10fe1d5c495892f1e1a3c06531825714b6299453085510b363aec43f8757038a24ac4978a5f083a3a1425f80fd1e013cbe22089ff018a298c530808d1e5e049411981ab1dd53cbe2a8859b1d7621fc6dc808d134e08b45108eff83e23a1a220c9ff018a298c53085510b363aec43f8757011a24ac4978eff00d2073404e8097011e08cc2208a5f1e1b0484780cec710f13ae63968eb88f8f1f1c0044441811a159c5318a6514ce27fc12b8a5b14c215442cd8ebb11063aac44086dd10fe1d5c0e2892b125e1074220863709d22f3452c8f0114d21d7409ac6ad02693c0639983e51b4a21e435480fd097d3bfe4ff80c5011a3bac77f81ab024a08ca77fc9ff018a02345338a6114c615444d3822d144207c42f68a57073229942cd8ebb110a22c443f8db9125624bc2b38e7f1dd6067410a83d70e9e0f645348a590eea1eb435486c50d8221b45e78f209deb19442f94eeb8ace0e7c0f44edd8c3a37fa761c5650a9206ac23384e5046533be6778ca904fe) (ReplayFast.packedGroup 6 0x3f02638cc6919060d0c6384fc7853e09aa7e2c4e51f813f0e79e8dac9f830fc41f9809f0aca1182742c3f107e63a1273ec59b1cfa36227dfc2a116413ef60fb87849f77157c28a4e339c26369c7194fb981be081a42fcc550696313a265c95507f2258223fce8d10be1b62085c10b08fe132a77ac511082d21363268ef48f0b1554426477f8efe15ac3c24fb78d021b527dacfab0eb10236080808c9f6721fc6dc808c9f63298c2e44f738ad615dc7034e0d94a20f7c50f46b9808e185470646b58d721ad42f948438cea17ca11dc23b108513660a084d89e8b3d1431f4b49808a3dca590c6110a670114135413f8a8a1704299813f03cd2bbe099831295cf2c8457382cb15dd2c8616482cf16912b8e5718b21059a2cba11fc6f7047d3ebe32a87b49f571844152803f04d50a6e14d8faa9f5b1ba419341d383a608c209fc233027e07a27ccc62f04ed3e5e7cc8f9714693eae3178fa980ba09da7d3c663056d3e9601e80a89f47049c029807e9b1f363c3d14fa18e7e3e427cfc55715313e763bd8f9b8c0e1bdc3864f9987be0f6c512462780aa189a7cbc3d915293e5622d84ec9f27199415b4f9180ae189a7c7c05704e5189e31382729f1b188c1394f8b90fe36227c4ce7d0b913e1e1398f858c823e0e43b88249c5738ac15b4ef783923bda6e5c03307fe372c0704f818056360278fc0311b011ade37d833a8157016c0e480aa8993157c2d88f1e885b1adc21684c8881b16bc23b84d50d2a10342544f7f88ae183c02084169193158c4644f7d8aae3d3a7bdc557066123864ee851313bd148635688e10f3614842948ebb1cde12e2470c8e111c621945de84b90a3e3aea7bcc5610126062c0f24ea38aae3a8a6ffc6510eb134f63ac81e9082b0104307845708292f062d885b31bfd2ede5e0828b04fe2eda5e0cd3d04fa2f02055c03d01553dde6478ca304fe33327bac00b002e064a7b9c61704d53dc673b888a9edf036c0984f6d8c3609a27b5c04504cd3da63f98f6786e2081a7b2c2cb18c1351e14f82669817302c6a382cb059230626a3cd19059a2ff2605cd471a0a0b3c6054e63834215647314d5f8036066263dc0c11e8e03c263acbcb033131a663a8c7b1a3a0d4c6344c7b86a20d3c63d4c759abe31d41aa8d109ec7185c1344f6180860662108c5ab01be083a103c2070ada08427afc4bd1ebb15a475d411f8b3a3aea08cc11f0232008a7adc047017e03ca7acc0fd033a088a7abc7030a253616440885906e216846c24f558092146a7a9c049009a14527a8ca631d753b4e76988809e9f167c75d4f4d97962f4c025819094bb0f7c52e8ea48937126c7524f4b884e130c2334f4989da13ac739c55d1ce53d1e02180470a293b0679a8ec103633cd41148227036211a27a2c87710353d0e0d281f107be208641082149db3216476c4f418eca3a8a79fc1ff044d3cf629c854908c93cee217810f09953ce63968e429e6f21ac1d34f3583f606bc1124f338e1618d2798c59b1b5537060fd8dc09e5f1f5444d4f2d9102384a731c1710b42398c7194f23898613aa790c03b01e53c5e23684bc9d9306c476448bf83e222fa78ac80d107e237474a4f0d822208a2729c5b71ca53bfe33f8efe9e03036c2d5820c9dff1d8c3c1448389061662438c87111a93bee34387829def05640d94eed80923ac630d826e917f067c45f8eb09c2b107470a44598f161e82224c45908921532771c62d0c561532769c85909213b463968ea39d463aea767c3f91d210b0616085f28fc31f844724ec783ee16b41064ec38b423b3a533cdd3056d1a5e0b88a668bb31a5c2ec4ea39d4621fa0cdc3710d2506560cd800f032922260b988889d6b36e47524e998242366a743ce6f097d3a162b1865308bd3a060d0888894d3169c5348d889cff05cc2d383df10f939a602280f0818f031c01147eb9b7e1faa159c2b31d29397e23b8e45824213426e8c4c309d9360e77686429883369c7094a6991020dc476743bf877e384a533c395037d29966c48a639ca221fa26cc05d09b1297e1fa8598904320846c44a5d9b1e1e82220c4411151296e6dc88a894b3152c1154a5787b207e443f8db91c112886022826e93ff21d470e83fe8d23040434884bc939b0404109492f83f23cb2361c07710cd1afe36186bf0be51aee218854c8caf1cb429788de8a131fe46dc81c5091b273410941d5818203c209dc061086102360d28212800704ec3d9848d02760234001856114c6299c2cf85090cae296c2ab89ff125e3aec43f8db90eae1aec0ea81e68caf1424246813b011a000c2b08657014624bc0f18dad0a92152c23285110eb124be1cf808c925706b405448a182023102004c0530011123624689ff1cbe09e46e8813a910f02fc078448d891a299a35dc08d033a152c0d58887144229a40f8821507ae0f6452c86bb0cc31dd43d6448d94c6167c2468a5b0aae3aec44086dd10fe1d5c0e2850902760234001856109f224ac497839f0caa1ec4534875d110e12943ac8ef70a861cd473f83d714423a5452c81ff045603f40908a5f083a12ec330846d14ba16bc5e58599081a1de2443c08d0356221a246c509011a028c09d865714c6167c00188a113fe3b0c52e8eeb02ca12344d3c3710edb22042e4448d811a3b3c1088a2101b608b44d3443f884e132209dca63011a000c53289ff0b42)))) (q (q (ReplayFast.packedGroup 6 0xd9c44f420582b60812848c87f211f1ab48304edf83e23b7c2e44fb38b4207c47d985c8a11b07c441b508b8b523b4e236867f1da61722844d07b19ab3dc409643a599aa32d41d28cc4a0471084811426d807e18441364feb89fe13e40cc421b83f206941ec821a86f30de47f5508780a6009c0938082a10b17ec11d83ff108e207a841c2a703ba0292830c1c50eae4182840cfbb0e512ec61af82dd076a41d419e801b176131ae635834d1a4941fe64f8c4f0a0a325283ec17110f941ee2ce85c88ad322ac45a81c5177a172419885690a3e12e283cc5b70b3a298283bc15b0321149627c84fd0e5112d629284b510ad418625f84bd0a523c2282fc86510fe417c83047bb801e002c19d85e504ed034e1f6881f1046211c3dd87d507fe034c0415075801e00341da82dd058a17a419e5073804e17dc244907188760ffa837c39d1ccf399c0fd8fc0a0db168475d506b82e621f2834c64f0c961dca7afca950d5a2a42432c1c51b723fca405c80b1ebe219428f84bea0c31724198856920c1419e2cf85c89e27086443f8f12a06b167c81a421d8e42157c10e45078aa2141a2d1c5530b4531ee27c8c7a8b9b173428946d38d521b4a832c4790ce93f662cf8fd91e9d418e38e85129fc319642324f5d834a411a789c1011eba0cc42b685690a3e085c7898fe0a0c3148c434505f8ada1722434c10110d212f282ec73320b71b1c82a469182023d742e483d710fe1eb46dc81c50d521a4282ccf7f0082105c30c87589ebb172410c887e84cb09945e3488d8202155c2e2841d10fe3d740e2888ca0af1aa482ac3e30cc1414e31d86d894a721fc2e449a5934a01e45294de99bd206f2828c75d0f05413e3818310a09b13fc27e833aa0971b1c2664e7189c239c2824c0691c6d21d603b88749b2315640cf83df0e5a3d447b9856d1b21411e3968d9090a3158c4284def8abe2f526f6cded11c521d61cb81c28a571c143848874843307146dc81010432085c2958dee899f136c267410b89b6042a822c8a91355297e27d8a5ea08712c4256847709d941062cf8310a07f1864258503d93721c9c4d94daf812236ba266c11509ae11dc266503b8b3e3d3c81cc5cf0f0540de3f6884a8a0f166c2834ff988ee3fe426850358ec63976340878284eb09d403344af88ee1354257442d80d207a2206c4f90b7a11dc26a842d081914562de8e5c881f103c28a46e182021b82819c84711313fce08086918d2214ac25f44d38d8e10fe23b84d3087d3d764058db910ca21fc7ae84ba881b10347f9448d88da0404246503184261a442b681c510fe170a7afc80b1b72219443f8f5e9c9716cc7254f259e4a171271cc53f035a38e2817c1f11c1140b60258460a05729a455d4d998d521ab46cc8ab0a0531ab4504450b82e6142a813c3d9151940965e9851b0aba375a811c4231b6d40862708a9aa03f00ac301825aa03b057402481989deb012c77a501b82ca2e3a80cc41d1ef621fc0e288cea02f012413341638306058a027c5650316013a80ace5917a5404e2d884f90ede1e341db8e2117952e262d38e4702e62e226cdc0fd1b35133e21384cea0230594457500f9fa22782806c88106e23b0a805c1651d854026021819290d321a440782129e33401c7ff8f190499401e2d686871ffe396e72d87829167135c45950058e061462703c3d91c0d31066208ec69c0f167c70350038dd61a8a435c86b0751016602c8022840300ac12d41638402058a800c49f08253ffe2d580df04193ff627184ac9e8f11dc26b84ae8b8f0364106404f8816171c7a38f53009d3fee33f85ad01b608347eac7ff1006216c46b8fd49ff314ec2cc4f259e4a220a45bc5a9116d1426080846d0a12083246cc41b11b13fde6f3854c9e37036c78d8f009e0f11b425d4615858e3c1a208c61508213fd62d48efa8fb71efc3ed4ff38ef216627f8c6a90cc1124e3fa84929c170fcc7054fef81ba1a0c24842558476015412a4d9989b636627f6c46d038a210429288ce87bb2a3c1ee8ac484a7094c13b430d861a13424c9c9cb00f6264a76ec04d1db915e629785789fd701241364fe982ba0cf27f3c42f0a993f96363811a892b032c2cc448f891e15a424a4db1889e36c27f1c61d1069070603e81c09fc3040425d4fdf80b202927eecfdd19b914ce30d82e50a653f7663081b9174d3f6e30d826c9fb3173c41d4fd78d0e0374248410b884e042a7eac783049b15ac1264e7b8cfe1dfa5d8c2c50bba09ba494c3f309f61532481c6830da90cce18082fd0f59058e19981a902c52406298853f03cd14de29b892880cf06b403345358a6a39ea044c8dd107e0e9a043c9011206008a000c0870002022208dc11b17612486490892300453bf61f08f3e9d9f045426d8efc899f045436384ce8b47168c7674eff8b423d42773c5a91dfd1a5e0d0869689ef0694773409b8aba026a0abc4f702ad1be627a86f888eb0fbc23a49338b7e24ca77ac6191de9136614a84d89def016c77b4d47807e351a1adc03306b53b6e2a8859b1db53bb61bc8eec9fa70cd439b4a6982f629a236cc5c5110a22c436c4fd1883a12e27e7c05f088e10c27e6c5ed0aee1a9a7e5c1ff0b821dbc2d985989f931cb43ce4fc1845a06ac0f588051ca924ce27d83f30ace1ccc2a645218eca1482498c9310cfe1a1c499493193061a044984c8389c2) (q (ReplayFast.packedGroup 6 0xb3c5f4860313a6104c34385010e2940966e18cbb200712142e54f2b933a06e41a7828702ca01a40f1901f10321f5416582cf17d219dc7958cbd19761bc44eb86810f1a27627e3c49f19753cae0b2806903c6271c01a8637055a3f1c219843b131e32ec24f8f2a9f8f021402982ff186d3d964c78c94933b32441658cb491830b1c7b68eed0c363ac45108279004a013401f8f651182387c147829d1f8e32fc6308ceb133a3f74656823d016a0fb402a80850f9e1edc0aa8bbf199d3f1e1668c53197232f465a8ca1087641cc0dc8055109e1f5c0424f6584f20b1c5ee8bf517de2e0470f828f053a18045f98be717da10ec3118055037202143e887d71e5f211c43b83ff0d06190250bccc3059633e24dfcb0905962c624c7cceb059632e2394cf6518a517d665e82cb19e905fe0bf82c70bea0b2c16387288f8b188c861472981ee285c5fa45f581ee2fa20bfc2c702fe26fc164898e82ff1ca416387c5118200fc14f8d471dba380c6e2834106e60d7c1b485f502fe0b346618cb906b7314c6598cb50a0a21ec1ad417f99d633e46308ccf19ba00cc0bf48c1974e0b345cd47c5858e285a0bfc5050dee055443d87110806230406f87c502fd3b7601f8fc6937f323416382cd137d1ca616387291dba0b3416489bf942e326a4cdc9bf01be266a76ec729058e32344c7c2cf142e32fa3dcc3b703951ca6394898f1dba0b1c30b87b9142f1e3c80147b9859a3b740138069058e33ac3dc861b06ea426c70f8f6d1fba33d44ce8279051e17ec656862300aa27c63218f2f01091ee61668c611dba33ac50b8cf88c2f0b1c30b4729931e3b7416387290c2f20d41b985f50c2e4092394c7b9196a263c76e8cb9004e01a41638c5303c606e4856872913e2330a856cedd197232fc856860106ea387c7b68279051e3f8a3dcc98f1dba32e401382c7053a426c1b482670bb6184430b800b197a32fc21d8489210a1ee46504f839f06190a87dc7cf21f337d411d49f18a0a26cc06e89f0a15b01a40f18cbf18a6330c65a8cb90372122428289f0a04b0b1c70f80270092099c13c828f1fc60b3467a8ceb133a32b431180550c86226444d88470faa0ffc06e80829fc732fc65e8cb9194241cc21d86232159263e4c782c70e4a1c741ea498f80d240944c789ae933b33d421d8cea931f037c163855f1fc616c44ce868707aa0dcc1b481e3131e400c7ee502581b203745034fe3a04a3f8c5e547298c2e0dd43c98f6d0d461a9413c86cb0bd21ca432a8501197a17ec21d8401206740cc3224a178a0a26cc06c80dd142d43de16380f6a1eb1bfc19e4e0386ea3ac24e1c505006e055437b834d1c05263e4c780dd138543ae04e90eaa1e7045c43c4faf8e4a0e6c7d750f19b8a14627c4c5a103ee03647c44f55809a3d52877c237046606ac78250eb8ace43aa876c41d097d3f5e2368fd6a13f427c6c450eb873e07aa77dc5ad1df53c267848fd0a19f03648674e9182e63a423fac7f50f0543a67ff85771fe9439e0ff85988a17169c2854df78cd615dc6fb50e58aee0832871c7251bdd43860f88f00a1bf14640b28206a1bb16ac06d8da2a1b705cc2d085591d523aea71ace3520f5436633b9050a1af159c1ce81e8a1ab06ac1f08f04a0df159c83750d3812e07a2868cee30cb5433e66a85c88a1307c406d8508a19b1c0c82050cb82223bf245ec563117943260d48828a18f16542c184e1081203ac25550c58ac6119a1bcc61b06f141c62a6844d03d517562fd9070894f37d46e98dbb0baa129a861c2731f0618fa860c3e702421eb42c9859709a215241154faf9f5e1d6285fc0a31b5942f60d48183214142ee499897ca173156485bce131106379434b50b589d6144c27650b38686359a715c6631e3e02d471550b1848e09141e04ecd89fa0cf221ec48b0d9a10f26e5c43b1b9510ae0d6842a8897112c02f84308403181c1004e39835238e2315c62b1dc611142af8416826f06ac0f58fc1026e3b32823c1a503e2411a70fc2a11c3d3a262d38e889d7b08b475e50af805217e421d8505080242b68198642a1370a7484d50ab85c6351a78fc603059e3c7a854c5591c8539762d68e5c8b9f173c08f50a78b5a41f21dfc171077d02263b283db0656022474a4d8d8ec63632852cbcd02ca0ca4381837aa1473ba42f950a1873a20a284fd06110fd296652c87ac9e4b156434b4e11860e08aa34ac6950be5383e2ab841d1e4903be07480ef004530f608f907910fd08961128e11045527fe1f689fe93df383c253484389f613f42c6858f108526f63028c3c934b41a43d649939326269403e80771379264e4c989ee9bf7183c20b4c3d8a0a229c6fd87148f8314143e088a684a30d2412845cb828e03da128c5cb0cc60b2c4088dd304a20adc05c8c3ca13b0d241a68c9ea1370b8c1b482688573198c15c50998c5e018e127827700c615327d0cfa104b5172e16585caa12f2f740be8bea9f5b0bac7d65095802a00340544ef3802a0034052445d83c211740564e498c0e0d5401a825a9c0317f412d492b84f6096a246c55b1c9102462b28e0b00460244230410d838a36e40f8848c813f06b4116810d0445013e04f85650b5e101473984e1009e11840c28e0b01ce3bca389c1e71256078a0bec1550a0a1bdc0be8e010e2540de0be90370805424e00e801301e93cae30c8f2a86cf) (ReplayFast.packedGroup 6 0x42bc5f4889918a6011403f435b806e229a0f0c1e106e600dc62941cf86b6073c65a435b8002323402682c70c3a0da413741cf800232341638dc5039e0a3c65041cf8002323402682c70c3a09bc1bf835f1965017e0008c8d058e073c147829d194232d402f8cb90c3a20d402682c70c3a09bc1ad84171bde375a1adc36506fe32ca02fc001191a073c1508cbd051e3284311805f0bee0a7413c8677173610ec01683f7058e07844608cc3079a012430b864317d2226403fc84700fd07861b9837503c2314a0e7c001191a0b1c6e28cb90c020d6c65e86111c3e2c841358be900920dd42448c531986073c6e1435b80023234163835b077301241b9826686b7017c5cd8001191a0b1c6e28cb9087600b43008c5306b62fa424490730772003c0e78f6d04d2330c2ef8505089a11561a6833b196511365418a810b5e3d521e6cc53173632d40f181b906a627420e7c375039d0ee66e28cb904ce380c0e7ccc30a0a073a1adcdc519721804022853304ce07866618505114e073e1af8369196621ec65a407f805a10ec20085d50a0212140cc801b00c9017e0008c8d058e3eac65e85f7007e351c76e829f0c3618746618cb900b62fa41af837306d20d6a02dc14100a3425407840018cee0b1c4df860305960b3c5858be900022e6c01d814100fe0a9c19386cb00b6073c05480ad00a2017c02e81e10a9a32843a285f504fe1f120e7c03b02820b1c1dc80f080b7016c0e780a4877310cc1538141058e0c9c3658b0b137e005405f8ef3186e073c0f083cd0bea0ee422b43cd889a1d142a643b984fe188c02b8f8680ff0b2c1678be900022e6c0a0803b161619dc4df8249058e267403f83b9007200d44c78c5306ee0d8407b80f11966005400d83cd0a2611540c981c901460dfc22bc25319410f3684a829517810ee616582cf17d200045cd814100760b1c07883b9197a0aac22d9094877319dc03f82cb0772314c1bb8a1706c232cc1678be900022e6c01d82c7028203c41a08249133a180c144825b102e206c6fc887706fe3e6c6508681052a19142199094877301fc1a08249133a0b2c0008b9b059e2fa43018677058e05941dc88111032206c6fa8e1d10ee115c2fa82890a1e10cc1e68433059600045cd86030cee1a0c1ff8cbb08a2263a287c50f052a32843118141007603c405f8f8f186d143e0a0803b0152014402e8f8d1941115e30182cb059e2fa40008b9b0492267403f83410772206470e8141007619dc155845708b6159c389445b859600045cd845b1975115e01d82c7015a3bcc219845701ea3d94251c48507fd0ee612d892b0512328414d8cbc82ff1e243ca81d480ff09244ce86770c060b2c1678be900022e6c03f817f028200ec58589bf058e03dc07883b9094603043c383d487730b2c1678be9058e00045cd814101ee00ec078847b0cee12a42d983d482ff1ca40a0803b161626fc12482c702fe285c07b80f1090a127c250801b01823d942828dc310f632cc1dc90f482ff050401d8b0b137e0b1c07b80f109421864060407f85960b3c5f480011736050401d8b0b0cee26fc16380f701e2006c0cc81910b5e1584060807f093e18645e5407f859632ea000c2cb059e2fa4301867704920b1c015807f1eca05fc4ce82870a1e00046298cbb0086051c07b80f1090a128400d8199032214042b084031796387440c86b704b60d0c659450f849205fc4ce82870cee01fc7b2802b05960b3c5f48603058e0d0480f88191c3a32ec0a3850f07fe17542198cbd0de21904629836119660c9c14b8bc186fe3282320cdc3198618341b18cb306fe3284288c2971c79143e1638499890a03da0bfc2cb059e2fa4163817f05521bbc287832682ff19dc124807f1eca0b2c1678be90bea12642878511090a05fa288c43b051600ac301903307fd143e0a38cba893319dc124807f1eca10ec165802b059e2fa416386cb0d0632ec0a383270526421465043cd8c82188c3108ca10602330203fc2c70cee0b2c812807f079a1ca40dc8cb50826285c1aa8e491022205c3fb8df909320d5c659823f07463e741e844999c9220443fb835505960b3c5f48047161619dc4df82c707aa0f2c1d1876f047e32cc1db87911c5908fe0aa823e88270db43c683d4879b0b1c33b89bf05960b3c5f4902500fe06d4023802b1616180c124851104b6205c6fc83cd133a104c66183770931104e209836119660dfc650837d05fa32da209c1b5032a0644280815d19661bdc38843cd808e0dac1ea83cb032a41dc6e6876f0a1e388203fc2cb059e2fa4023802b0c0619dc16383cd18a63cac288825b10321f54209807e8a23011c58589bf058e0d0424c8a17069632cc0ae83d5079606642d8876f0a1a030480980f88933011c70b8511094612640cc815b0b3218663c483d4879b0b2c1678be91616180c33b89bf058e3f1c1a0834906aa32cc6618619079a011c1ea83cb17820edc71643cd8f120ee41e64fc7808e00ac1638fc704b540961458287197a1d4c65a4fc790321f54209807f1e5704947e380f68827014c61b81db817e076a000c249133a0a1c1a7901f10321f5470e816500d2078c0dc803505960b3c5f48677058e3cac50b9025131e011c20980850002014c0928887186d104e16582cf17d219dc163834f03720a1c80f88171032387450b9025131e37e42198fc70596))) (q (q (ReplayFast.packedGroup 6 0x22028c025002a017c16682c700a22fcc66d805b106a0dcc2ef82ed051e32ac44f837f1999016e16380451c0633dc66d802d00d20fdc62f81e303720d4c2828057199a0d7c12940578a0a180402b4051804a00b4300805f059a0b1c308883500b62fb45ee8e1f03720d041ba835f17f22fac282909702aa014202dc2c71f7d015e0aa817d00a31a1c81b4025802a017c1668001058e0094028805717023efc5d24057858e3eac01f8bf319b6380c855814119ee0dcc1af8c5f039e3332028c001172e000400a8c99058e017c1668be505560504193801500021bbc64c402580ae2c145838be5172e3264153803b028211741938653015a02a43a2842a802b18041fb83ed00be0b343318001058e0094219843b002a016c028805786d20a741768267007e2e02028cbe5172e01fc153803b00a1005611e8271160a2c1c5f28b97192e01fc02180f701e2221c2508015003602c484a8c33014e09e422d805703b2188c139881f1b7a21cc15d83a3082e0ddc0bf83d2882f327c5e586f703320d84647427186e63bb402490ab17022e8c03f823f81ee03c4250801b03c306640c881b78ac22f2a02dc025087610cc02f82cd0002016c6278b9118ae2f7414f803f21560504054835f00ba31541bf8c5080b7009421d843307da017c1668001006e016c5f28b9700fe00ec0db823f191e0d8c64f81e1059a2f945cb803b058e09e422d84a30c46180402b8dbb2186207c34188471b8508fe1638155172e00ec11e80f1110e02c484a8c3304f2116c02b86230f86208c6dd41b78002017c166805b004a10ec4ce83f7058e06dc1638b05160e0b345f2843b00fe2e5c01d817f07a906de5f2807f193e41fc1d2835314ed016e0128435087210ec1fb805f059a19dc163805b118208fc282823f21562e040f18b9f15a62b44176807f14420d4c12981b7074a26cc13881311bfe1f8c395886e874b146c2d780f684e3157c4d98a8502623dc419842538fde275211fd0ab1755016e012843b0866017c16682c706ea08fc5d5805b17f108fe012843b0866017c16682c7047e2e7c5f6805b853e00fc02d423f8a0a0d7c1a08037004a10ec219860100be0b3411f8b8117e22fac14f814d10f602b420181b50d0e425a11fc04500fe073c5ce829f03c302a405681ad1051073e28280370c020b1c43d8499080501fe0a081471745009620b805f0cc608f4163802504a60114176853304d60d041b9835f06d2176c03f8fa9039e0784669837f19bd078630083ed03c2315462b86f70c460a0c6c1407f804a105c12982ed06d20d7c1b983410a6608fc5cf807f175508fe012841704a60bb41b983410a6608fc1e681ce847f105c01282530a660bb41af836905fa08fc6738cd306fa337a11fc417004a094c29982ed06820dcc1af836904e2180403f835b074a331442287f7047d09c6632807f18ad094e02f8417004a18041668677058e094c4608267215609a45fc800b00922e042ed8bdd06b621146fa823b04ee2f9a129c34106e60dd45ee81e117f101fe0f08b9118aa1bdc03f41cf98a2078465841c9850a3292012c05f059a00041638be5004a172c64b40258002105c02f82cd17ca09c46458b07160a18042428301193a073c1ff8025005a00dc5cb8c4f0282017426c80a90392159412941cf8c421b3470e81ce88ab0e8c15d4271800209c45cb83cd850a0f32138c4550c46000402f82cd17ca105c31b86010cc60b1c0a0803b08ae32442268c3301ee03c42428ef304e2075c627427180ae02e413883ed047a27fc1ff86f5108a37d43db8dbb02a605547bb83570675115e1668be50076188c163828308ae36ec251c88718651156311800100be0b345f284170c020b1c012802d006e2e5c627814101e2221c7798c3303ae267414184a2882f180402f82cd00020b1c13c8455004a00b422d8623082e2f945cb8141110e128c619441788b6188c13c8601059a0a7c20b84a39f0636ea22ac4550c46175c02f82cd00020b1c22d84a3053a0a3c6528be7008a380c658807f06820d4c1a38a2118a2328c2ef889e8947000422a86230c42143a22ac5f508aa09e4300805f059a0b1c30b828f17ce30d43218045017e04cc44c80f5108e128a30bc0010bea115461982ff191517d613c84570c02017c1668001058e36ec2fa88991136211c3ea83ff090a116c0298083024a185c14780f717c9185e07b8be68beb09e430086428a1f322c1808c9c88b7116c5cc828f172d116e14a829f1915115e300881f1e5e209222ac279079a017c1668001058e105c14f8be51866113601d8141110d105e1638b9717022e3402281da879b188c21d802d0c02421411d86831f090d96379832683c300dc300835b137a1f0470e86810bae073e44d863c80ff1804016828d00fe0ffc34386830e1a22ec322407f909638746fc889b0e1a1a04322405f80fe32d40e78cb900be00046468677058e0da4460829d19860da413382ed04d2002c0078049007e2fa42ed85df0c22314c5cd8489197a141422a81e1050a09dc65041e1947a144c51f407f839e32e4300805f086600046468677058e0e4403f8365198607841338269009200fc3088c5317363f0c65e8353051a06e44e3436583c2230203fc279039e32e4300805f086600046468677058e07844608e1f21560a3c6618cbd173632843118fe30c86) (ReplayFast.packedGroup 6 0x3eea322c8fd0df6256427185c910fe36e439985bf205e19140d9854f0abe158c2db894d11e625840d2841d09e222241c3886e8c8b1bec4ac87af0f62172444086dd10fe071439990550d5215a41f883f5190625c44a689791fa215cc72e800301da18d42c184b10cee1b5231ac2bd07c61dd42f78021078621ca271d0cb07ea13ec7e581ff12b208b427188c30e661dd41f28da50c8a1aa42d782250a72067447e88f312f225c44b0855902e63f3431a88890ad224ec381839107861d6400186370d021b3a461c4e307ea13ec7e587b489c7229c27183f1045a1bec1fa84fb1f9625f447e88f312f21d742e4888106e21b743c186771ffa12a406785af040e23060b9896091771d7481c48a78e663afa43dc1731ecd202e0cf8101101640c20cbc5a103e204044058865032d21d63ba83e503fe17bc01083c3057a21ce19d83c08a3b3b9c21a88d50a3a2ef408f48718b423992401c1650e06200a319c6330f0520d611681ab1069212e11681ab1cad200e2d688af1006235c41d40c5823e39bc062483587ce3c32413c22d1e1910f66c488831d56220442c859b0aae107423683f9087a406221ac7630b6e11b421a482580f220942b1894c904b0fc41f9806900f23f844a648238ad21b5a152c2a518d20d1c1a58c6a8dab1aa436a4441888223cc4b488fd0df60fc44128e131c6613242af8881127625e41b887251045209686d89609047404428c444192b211044758823122e06ac85d89690df6143a411c96907b23c4a220c44112b11fde1a78cc48e7f0fc40098021003a006448e84c912411bee39f89050b5a169c37d473f8b3e1cfa3f5c1f903ee23da220c3f1088225e426487eb1b721d5c3fb88a9122d1fde0d58e9521751fae4b48f8b12c111064b487eb12aa320c4a685570fee245c2cf84408fef167c3b187f68fd725a447e81f70fd61d8c4b4851d0aae41e44a688cb1f8a3b9c4b847eb8b3e1d8c3f589170fef06ac85d83db1da11fae52b811e8fc324ec78a897c8f8b0f6c3cf47978e6606ca3cac7630b5a3b1c4578783005e02d40718dd91f4d1d163d889868a6708b429947118e221e5c345473f8b42166c37b472989ca3a1232bc1a10cae3a5238ac7650d5a1e7a37dc3f10df51c363568c628df7262c26489888def0fc40098021003a006404384c912111bd633185ff0e22299c45c46f18e4a064236dc76f0c89128e2af84a28d6706ac49946a18e4a116a322c5c103fe297a22dc56108b50a966348c71068a0d24692426d854a09b2320ce9b0ff116262c785890a9918f65ff8c0d0596308a30eccd51d751866106812b03de3c7230bc2e303b517d62d88bca8bb3037c73e45d78bf210ec1ad45d59c2605c4463441f883a107c3f545cb977a419a299c1ab21d5146e356909e89330f6c39684991d29143e6f68e9488cf088c2ca8d928813119c23184091c15136609088c289331f8424c44a38e4a146224cc1a10656209a139c27320f5117606d907b1b4e081a22dc18d0a31115e0258db088ab06348714439835608b46ed443590e23b9a20bc1ab0222088a206c1211df9100e39f823a87db156c71443d39ea63ac21d2c5470e621aca1b3c1f10f090ad60f88ec3056a0852139cda71e0107b60f683c084e316cc2ec42539a8633fc1a58d3a847f1bec1b3421399560a2464541db86ea3db20eccadd037907561ca8e62839f00b42ea41b3803200840d98928832f084c43f85231d7505fe01e819682fb15640a9c1a110e901fe2d7840c80bf3db47aa826680b7169c83540518b561422012c60b0db61a82004c0471c590006000805f059a01445f28009192a0b1c012405180a2002402f82cd00b62fbc66b8ce900fe0d7c664837d06fe338417e8ca680ff335c16380451c0633b40a3807f18b60d4c58a8b1321562e840f181b90de6275c341868113a62764250878703a901fe0228e0306e608fa02dc05100be0134163861d04de0d7c6e282cd051e016c00a8bed17d60dfc5f3405b99b2332c1bf8ca8802b051c00a40518012017c1668001058e014402d8bef1b3a371202dc36914420bb430e8d9e80a32f9464a802580b6325c00ac49f01ed002602f82cd00020b1c00a8009004a0da414e8e1f05da2fca012cbe519320aa40a94009804a01a400a805f059a0004163805117ca267464c800903c601fc645829702a7325c3788147064d01fe03f82cd17ca0fdc64b8c4f03722c1c58282c7028e0dfc6478153193e41fc1d2835313a9054e30680f70df6125c25090810f1205fc2cc800f076e368203fcc4f059a2f94016860107da0b1c03f83630c1a323c0aa8153108a325c378814701ee12141ff84330a22073a0a9c15318660bfc0e7407f859a2f941fb82c720fe05f41fb907f193e313c0dc82cd17ca1804163807f00b60e9203fc07f13ee1a0437789f480ff212c6fc83410ef61c52004c00100a2267402f82cd17ca0094163800906c20b1c1668be500862c1c5828c8f00b603dc0788c97094201fc06041cf86fe322a03fc37d19260ecc3c383d08013010c0ed807f160e18041fb866300120664280856102fa21146e981cf0b622f2c3c4805b18f5073e61980b908aa0f4a0bec02d0c02100c8018c9682a708f405c80530f6d01fe00d80f100b7051c64b4009808600b41f6823d032a37340c88501090a006c0a9840301e2213c0998c330172)) (q (ReplayFast.packedGroup 6 0x1f5447b8afb037223d247bc4fb09f213fc3c98ae5006206640ca803d009606d456a8b41050e182412d88190faa23d63fb8af311a6239e17f8b348f27010c7f546138f26184a469c8d306fe2ce427e84ff075a0cfa461c4f909fe00f446148d7805600d456a8afb118f231c58448d387062cfa27dc341068602fe8268b3880b300ec27d84ff017e0162463c4f909fe230e0e8819291830d4485948a18de613ba446c48916e5184e309852490eb0eb4152440188761002439c6e51e45149e2d3907c896b149c25a4827805a4212405c5a11dbd1fde0138fa28bd70b742f541238aa2048a3e0c605138509d604782748f73155474846698292420a012c6690049142e2aa850a86b718141ad47a586be41d23cbc2e51f7d0bc61788b48843b16bc10e47458b6e3fb239fc5bd1ff11ca62d587290aea15cc72d8f008e5316ac06d84911e36216c2bb88d30f051be60f885c68db706ac7bc8ec08dab386c0b286a5834a0ad234fc1db21e10dbe024836f04cd18d63dc866c881f16bc20745eb86d217aa301c6050f8117ae13482670bba003416245e79aca321c1a28d748bab33c42448ce88ae3180c7c0454786921fda284ce410a96369227bc6c72181138e04e8eea89973b9c3ca448d87ce1b1c09090c10f4a2962220c6c703560f9c09090c10456151c753443d8166041444740d78b4e035c0bc820887fb059410842178b4217520dfc0d90259048e0b98f30821b06ac41340f38b621b6a062c1f1042d021e1ef872d1b1e3a9200ccea5100e0dc4744401392d2021c00c89550026230c062897d03fe16744ac87af12f218d44b8800311fa037c76940c5914e25f2009c8c3010e004c00c89550f3207fc86583e10b3a0fc411685c911fa23cc44088830ab208943238de50d2e14e42a5893b018a25842648faf0e4a249c28c8165037503160d0855902e6142c72388cd03761c0c1c8894d0832249a00ed06114a5006604389550882250c00c8971003a1ccc4ac87af20aa1aa40798978803b245c2ce86f08033245c4ac808700261ca42db87b1129a25544be841d0aae06941ef872d023e21fc6dc886f0ae23822009c08712b2007400c88eb0026048c06283fd021a248c4c2859d0a122422086c43d037e1d14833887f021a23f221ec43d0eba13dc2f585e112360c64849890d0d4a1a1c06e8bda887b040448d89230f621674492875d063224347eb885b11a63fd21fec7b301890fee4458e77025503164ac88eb07e20fcc27580c50ef60fec080891b123e1cfc3d7843d1b12249448c88850d5a158c22f88b1179d0fee06284eb00320074091895911d617ac2f383fd0f5e1b2462686ad07f624921fec91f07f708cc45040c589d6006400e812312b223ac22085eb0bc21a7c06287b50e661dd41fd8c4b07fa247c4c1859d0d210ff61fe8f1320be0f5c7f843fd923619fc49143fb8202246c48f892320aa1aa4079c5691cd503162f085eb0d3e25144a4890f128e040433f8c4a8027021c06288c307f6256447583f100260fcc00e895512f21674264896101e623f42a880db1d76220444588591cee4374265894d0ac60ff4329846500d204ac07e83e1085b43bc77e43fd92fa25642f585e709d61b244b886ad1859031646183fb12b20fc41f98733114e1ebc3598da509d626344c288f50d52156406285690dae260431b856308bd0fee461877b0bc217ac1fd869f09d60ff4678893110ea1ed21fec2370ef60fec35987b487f72564475859f0b92220442c89551fae0fae18c8002814f158c232408789c623ac053808684331cb443941bf8f622492053c9591186029c0df87330eea1bec34841bf814e256478983df12f9029e48b88c309c625646e783f509f63f2c4bc81ab21761bec2e488810dba21fc3ab85c10ace06ac494872b07e21d743ce879b07ae1ab4877897101fa235c05389610b5e43345e540a78aa213c43ae86fb0b9221fc3ab879b0d621abc3ce81c51106159c2db83eb11fa239c4a68fcd083a3bc449d886f08e60e741c581a3034e029c76d8e0f01f7059421640a787f60ff43e18db70a561be2043c08711e502360f8808c810f06fc2ac89590df63aec4418de510fe004c36a84e30032029c46182190b6e021c36584ed0342202c278879711fe107403c848d10de0e0407d480b9c7625fa3cbc1a1110637940b98796810f156437d8ebb1106379443f85b70026008400e80190342202c04388ff120e13c420e88a710de1cb4485480b918206843cbc3ed129906fe0df84e3046d1c361cd9048837f086446185590026008437d86d51d76064c4418de5037e230447e41bf8ac60fc41f983e11bb631640ce81bd037e01a423286590bce006413b822f8706314210cc8c309c625640098021003a006409186fb0daa08bc0c9888d0ac6235c10c88f7123a05cc3868af70f2d08662ac86fb1d7621fc6dc83f10026008400e80190202202c0cf8219139a30fc61886a907ae07c404389070a0a1ab4621890b0e761982446c5591d7621fc6dc80130042064c1178019014e231c0cf89cd111a07c447f48c7923223dc48e8079118d235e26f8e84918f05cc5c844e389c6230e220894290e71ab4784470d924a25642f585e70d921c3448f46458c763a32271c4e30df61914378cfb112f9138e27189168c8b138c32289168dab0fc400980210abe16bc5e586f10b5e) (ReplayFast.packedGroup 6 0x1dd41e741b98c56196a0c9c175141506060fc8e0682ff16842e240ff863608da07ace5503c903962d6875b0b020dc436e820b1d5e1e0205fc4ff1d9902961f08258810b22345bc405d81661f7407180e501fe05ac3e14057873637fa023cb0116fa14145ba403b8c021a2a01cc3c3000500ae1bf8af8805313e427f853f0a6206640f44015802a2c7c1718015163e00a40ed8015163e00a4147829d166a2cec1bf8bbf167100a600a8b1f0a7a14c45a6802900560a7415087588057005458f80490a7a14c41b7826b0c221d62014c015163e00e459d8029168a184484d402995f6005458f803916760a746e28b410a0a00ac56a802909f214ec29f85310c6e10ec2328a6b007606d40f2804715ca01141788267168e0d041ac80571671011e27c8a6b0b1a15f40678047159a12ac258814f0dda0c9a023c0df142900ee29d8531005618dc2328ad509f2264c584814f168500e60158ad515f600a400a8b1f09f214fc2988391037207a401c8279051e0a8459a8b4500aa188c2fc90af1682375421989f0807300ac56a81b9002a2c7c120858f0b1a13e429d853d1b8a2d0428289cb05020a3459a8b450c220bfc3178301066600e45a584d113f227d435689f28057005458f82e30056005458f853d0a623b747d580318c361d62015c015163e00ac1b48d46805700541718b1e802b00540428afa802b00ac5a680150e922cea015c03b00620b1c01a80f5168a17f41aa825d102237d40158015167602fc5a0805d166a0a9c07a8b450c4609fc0238f8f15e5011e0158041002a011c59d405d8056010400a8b3b053201740ee80a4817f00c4163803501ea2d142fe835504ba206470e88170fda00ac00a8b3b0a0a370c1ad8433054e121427c89b3015a42540da818101b63c845724085805600f4463404783ba3f7a01cc6e90dbe210a015c01516761d4c56a802b168a17f414580bf1032206c3ea8877032604940238433007201e45a18ae50fee05fc5798b47010a18fc31188e6810b1b2c36684ed09862d2a023cb4515aa00ac14580bf103621dc2fe8047169618843214047968a064c0928ad500560a2c05f88190faa164429f804715e6014c0428b09036a08d4182822a808f2d1456a802b051602fc4088df5008d064e56a802b051602fc40c87d50fba00c41638b4303ae2d2c0c986e515aa10cc01c8ae50402121407180b315e604f46e842018866080427741d795aa00ac2fe828b017e20643ea881b10ee2d0c4088df50c42075c0bf890483af020c029804715e5064e041805300aa239c579417f89f210cc21d8b41093a104205fc031058e005459d8d810c0e17f45a6874d1689011e18382ff1696189c59a403b862e00c201cc4f911ed00c600a8b3b00620a4c59a82a9168a00e456a82970c0e00ac02380bf0806096a018c031008e28e40bf8ae50076064c193403b828e2d0a01cc04700620a5c303801516760a9c51c817f15ca050401d8327089a1b8c5798b4b007208e446b8fa1166905fe167878f168d011e02380f5802a1d4c59d404780621e3c5a38297002a2cec2c684f90afa2d1413f828b166a2b540238afb007200ec0208ae5168212c41678505091229b201cc0151676017401c404789f213fc1b581d702fd00c60188b42807319a45844031807200c45a3853b0de61ed40238ae5059e000a023c047028e127c07a8fe509d500e60188b47002a2cec3a98b450d720a5c3038b4100722d0c37987b509f60a243e886831e8a174a018c01516761d4c5a280310dd61ed435184fb090a1f3c5a08b430fa3005459d86b9052e181c4098e1d1032226c724864315f610cc21d87d115a9204e6e181cf07fe2bec56a84330fa30a9c0a681d701591f3e37586a3093a2d0a35cc6230c422cd41808b4a8ba7005459d8e491e3e2bec572836b0f2513ee2c7853d04fe0ccc59a44138876209a14bcb4d002a104c59d4295828608da144cb4100722d1400a8b3b14723604153829310222b5487c8b3483bb0774584423986820d543c98afa817f0d041a580be806313e401c803116821ae45724201829e2c220c9c6f316850056584801511a62cd42c8853f02860bfc17e822b0465005627d88d3166a2b94018828915aa0a1c00a8b451c0220643ea819315f606e43fb820083272d1456a819304030bfc579419389f213fc84387f7087606d45a0804b032500561448ad5050e2b94018801509f6234c59a84f9052e0bfc5798053016608043fb81b503722bec7ba8f98840308e43e787d11026096c10085d3169a1edc1b183771672055457d428991a62cd414a828905362d1214ac8d3166a0a541808ae50486163427c857d161205244618afb11fe2d143178f7f1f5a210c5a084b1168e183424488f514a923fe4698b3506022d2c14a88ff168e0bac375832691ff00c427d8e01103621dc31085fd11fd23de219843b168240045a148f58a0a2d3200ac01515aa23dc57d803509f6234c59a830116960a6c5a285fd05123804310881b10ee23d43098905968e23fe366863e802b23dc57d84fb11a62cd41c8853f0a6201a414381b903d2271c00a829711eb0e4429e85310eb1005627d853111ee0e4429f806903d22bec0dc8287138e00d44698b350c262d1c80f88190faa23d457282ff15e6014c0428b4305d20a5c00a8b4508762d0247ac4fb050e184c5a3901f1032))))) (q (q (q (ReplayFast.packedGroup 6 0x5e00b81a90d75224636380131121242636e8908923b0c1c216491b80d2435a144c1f705121d8c1d54919883a3b52487c17b1e6522ce08988b2921b216433f8e7b0a0a22da484cd8d214a22ba483c3e50859214e0b48db68f9b191403e87cd10a524160d681ea91ff0dc42f646698cd2237247bc0db211123d606f83328e5319fc39448e78dba0dc487448d983ee3ffa2b7c55b083a1ab4396856e90ef081c21fce7902610cc652b8330820710fc08188d910ee2a942d088e711ea1c4444088f708821b7455e8bcd0e061d8c3c1867706e207dc1058165041a033c0d585670e6623fc53b839d21ae1d647bf8f95095923fe1d18341079d23de3d788e691eb20d4473ce9f157d22365de87118b42172221fc103087e239c001443f8f62040c3d9843f111a0b1c36581f70b422af455f8f151d2a237441f86dd1b1a0ea41888783065e198c2ff871091cf0c7c7c489b291b3040c2d08a2d115236e452948d78a5a2afa446c3db157d21de08189e310ee223455d8e131106379444086dd0f5e2af43b18e5d0006235c4d9817d062a292246bce1311021b743b188d39cba231e18b8002911b278c0818ea1157d21de4f181031d421ec455f486b83ee171a34ac6b10cbe13a221fc7650ec62b3a081ca0b02062a32203c6b109d1040e2038103087e28b46e7843907c243bc4d980fd0b4217244458e77037e00e221fc43f145a373c21c83e121de168407e8121155e1a541f081ab03fe17042b3873320aa1aa418585c90baa21fc82681c510173be42a6469595762afc84885c88d1f1a3c34a443f8d961ec43d9895d12c2256c4af8a2d157a2afc0ff81ab1b9e10e41f090ef136603f40908aaf20ce222c73b843f14ee058c052835d83120d7486b443fa0ce21fc83086b10d5e220436e875d0b4241043c18707219e13a20cbc1c506e23bc42ba85c6806318440184103880e2a940d2896112ba07c42d08567087e21dc13d87b10e662aec82a86a90d821b1c55781970ad217244058881020a040c1b8886b073a21b45e8486b957a257c4ad8a77041608340bb81690f6e1f647db80e2887f21ac2d0872d1ea229742ab86a915321ecc21f8abb0d5a2aba43bcabf1bbe2af242ac4d10025118623b86c71cda4152203c87710aa278c5468aa5141622340ff85a11c26220c7558de5157a0f8411288c7080d039e0738e92880f07fc1f082250a96152429c895d12c22afc13d848d1b4a229c55786c1157621b47e98891080e015c524440782fa191443389b3153201a4270840708c1231e2a48e131106379444086dd10fe1d5c2d0872d0eba1e6c35488c71492234c55d81351cbe2aba469d04f0cab152c29c839b0caa1d62463c6a902fa26cc2668aaf0d5a0c7c55d488d94162af4463888d11a6384c44086dd10fe071455f87b1157609ec3ba896112ba1ccc1cd87ad0d521b1c3608aaf10da106418a8a9900063f442b98e5c91a7231c4468e13110a22c44418de5157e29243ba817d13660c7c3998abb0f5a0c5c3548fb7000522361eb83e31119231e6c88a2c9187152478248978b8e15dc72e488d9c7e28da43bc855078a2a32435c7af157d215650589e31c26220c6f28f2514ed209e06c820690373c1c37f851f1db11bfe78388d91b4518ce3ae86330e7915be726856f10a919162ad807d0c8908e62e0833b066e413437f90e6832708e40c989c090330b345e4463d872a272228bc5171aa218f41648d228037006c7b04817985e0d3460c46bd8afe160c06646b58876095226ec3f307ea004c26e8f2881f31af400986b48037006c00780f890270d4c64f47f79b520842005c017001606623fac00119b906c608b81b08fdb010c02282a48fbb15841624205801a08123e8c3f9091d1e960008cbe858b16c446d83d30be909be16287a504dd1f3e76187699d6a1fe23a6c01b001e03c2006c00d1abd1ce606180648e2f0d1c59145dd83a200f40c842c58bba177c6e482c48d8b07e443588a884ff00fc133427b8d8a1ce482a421384f6084c652427b84fe336c13d8c9884ff09fc1418c908ddb1b345f9460798c2318c3668c5e806b181c01a8db68dd7235440082068dd3325c66c834319951b960d68dae866b0cd438046df8b5e157c5e546b98d3a16cc82144e98bfe13a2315c62b143d19a641f8d8c8c5727f45258a4103e2377c528862b0f622932315c8a91b7221fc40386dd07b207c42d68ee71ef620dc41d8a4514863d5c524461b8cfe0bc20a8c5950b0603ac26b8113095601040a845fd88ee3ab2050c39b014238da12bc76104ae1e0a1fdc3fb1b1117b6440907a8bab1dd41e044958b423aa46c440c9819212522e9ccd119ca0e2465745cf9916324c1c48c8e8b97172c2e78d09059a30022e7c2cf0596303a2e5cc291a520b246aa45178c7a0b341678d0689f7030403244eb8732434a265c5ad112d0ffe300803307fd127609c813d162e153212ac28504a9124638b870084ab009c12a441180022fd465f82c91935100e2d7851486ff157c2a642a18c220a8432d436f8b6612aa1b4c56308c10d6e2ea8bf086b3355c61582c91a590cce2d089a7040d0bc62ba85770fea1242153cf4d03290a661b88e58852f173c7734289a06a132a135c5510bd9097633f8ac081cb0394796423982f605c44f14201801a3c0a04fc09f0a2d0796440906683bb172c46a41d78ed2) (q (ReplayFast.packedGroup 6 0x27be0b28e1b03251fde280817313dd0fe61fc81730fee1ee25a1c1f914052d0675586448dd71bac5074b3f9d2a2ab259dc76507512ce61ba8fb48c83190410841d98aaa05cc0ec8206966b0e5c5224b238aaa3a3c0b981d8964316943858310887f036421f461b8b5a186a179c4a905e612aa32bc5b90cad2c7e06f8f18962b0e545004b0b9d2a276a584c55502e607644574afb83e2289257cd09d19a60d5464745a98b5227a2579cb9f17da049c61d4ae587b6276a56ec2ff05592b561ef8a32893327045098a010932280a569c9df13ee2772207c40f03633cd40d84ad1833e07c45c442b38b4e05cc1594acf82e63da47234acd862e0f42542c3f7116f216436e88b695071a0c6154a819cfe28ca536c8611389206640c8b8683932e7c0e48cda903320645dd4a5797062e2c1658b84947b0b3c60f4a39989a049c6164401805a100250cc15f066d08560fc8f370429204629f81e8894f0b2c25342df81860b7c734457185ca39a2253c4a7102215c2078c2c701e102b602a80ac942f160470249ef8326273a068c58301a1260e0d5822a87e717bc1fa889107e50dfe27c837e83bf02cc0938982839b077c0e6854c90ab3b2411540ad804e020a054c0a9015a159c21543f387e621523edc663059a27ba070c027024e3e443ed80e09347053427749838bee12246e547f181ba2862375d02914251af616383268ceb280c1ed8a128cd30afc35e41cb839616622b5c9a31321153e514867f1465097612e8aa68967000463044799d2a0f6c33442c5883a1b3a0dac6eb154d006653c8a3d00322b140b883950ad628bc2a782c707aa0f2c0da878d0f221ecc56082c50eaa11e455c855509e215ac51781a10e5a16e472387f10fe61d5c4378371083639d4103813501be2ac44598aa688f305c41ca856b145e06d44c142c5858e0f543d98ac10f221e3c3c683cb03fe1704562876f058a065457e8c7f0b321a0c553847708f22ac43568c810d92252439a862909650b1616383d50f221e341e581ff0b82157c1628f4d075e285a162c2c707960f543b7878d0f1e16c427c82c7058a2f2c00485168a9f17041ca81a1058e0f2c1ea876f02e206d44da823701b2081c3fe8de50d2e391c2a78ab90e3a0b1407b8a6c8ad70f7c2b543d38ac2236c1e981b6803319d45178a79158a28e400c8ab8947319d45178a57150119d654089e5158a28f453c8a8314f21ecc51c8ac1045a26d486a85e301fa19d45584a839e2a373c5474a81947a0b1c1ea4a6d8f1e29ae5f28bf908220d2c1da8bea94cf01445574a6182ba3d8252fc86114f9297652e86810d062aaa52ecac70d0e2aa245fc0d901be26ba17bc2f71dc915ae0cf81f110fa22fc2b58e9694b3386c53b4a579c36059456281f114ae39443fc8e7494af0f7c7ae401983e2006230dc61b151129564fc81ea934729544d1807d1359295603c80771485294e7af8a8a947f1d5c09a46958e0e1a5251eca37000629e456283c714711316262854c946f28dc0014a399e2a2a3a51bc3190f69288678a8a348b5319fc4ef42f18b520bc47ff4a17835e07ec1124a15863608ca490c1ff014903ee06c80fb040d03de07b85af18f51b6e1fb87b88b4705cc2d1468f8d1e12a2301c22d0db500de01b860280af1c8c02b4873859638aa200c5fb08011a7e1dc869e8eef04f443940f987e603e239cc77512410b86170873887ff12241ff43358eee0cd2248c73109211ee62d387b88f9715843e540d3804e034a20fc3ef083d27fe2b290708b5316a47ea43a58e6a0e924fcc5451c71269639989a48df316b437c49f79ce60ddc289440f831e103a4fac80710c63fca048c47b1ce6101426f81850121269e2368ef081eb06ac116880501e903e62f085ef01f11de64d38ffe83db1de40f685f293e7080c4de49f19ad6347c1a58d5a93b3339c649834b198d22b645689b293af1c644e848ad84e6040a20ac39d0ace1c940c684550d42078c29b841489271a1c06f90071df615d424947cb8316103a367c6cf0f9622b42b98ddc8e431c6439089d093ab015c4e9cfd313a3224482a49cd808202924dfc1ff07c226fa4e5d07b08ba09cc4e3888102ca15dc1fb86dd200a1e024e3c0db1b0a41ea4e1c55f0e4a0634350839d1385105620a87589387115469e49bfa16209624dec4f9043a16bc4cec7792145264e0c2818b022d263e39a8de30ef23ba24c4c9891e2d102e2058518931b3a1c2e445cd8b5e173230dc0db0c363fea4c5c58303de40524c1c9831c351bae06f86eb1fe9105e1168416931339bc2e449878ebe36da401ce731006144a4c2c8350f69260e7a68159129126060b287031bdd230e08988c31165168e2d385a281f703ec094497f8dba43622dbc5b714c103e607c83f51c8a004a203c41d1de243b47838471080d25c62828e0e92bf14e44a4495b819e3ff2212c7bd1b7e069c212852e92b3125c07b495582ca428221fc43f10d519d60df86ad20c21f8a240c4810ce91e162d387851bee142a4a3c17b128d178e09090d48b47178c2d1494983fe0f8411249478e16132a221c63b0885097e12f8945900e24261b8883f121124c606d8e7c87f701a41fd44eb831213aa30fc5a71c8e187c3dc492b8d360cea494c139046d24961f389231e6a004c0d8492387ce13dc090854b045124861f281ff0781247e24b84a10b31) (ReplayFast.packedGroup 6 0x3694709816502e6000c3548885157a22c48718903155504262ac806f01ca1ccc02d80b10786369400186a902122d3450741098e66369435483c30006156402d8e130a3a220444188850e4a157c41888e71bca22c43ac83911d660d5c871873914ba2aa452282af03420b4c368828b038502c62cf8a0314822a447098461072e3a041c388810e4a157c0b289f70a322a241fb867f116d01be03780b101db1ec44f340b180de27044f4805b13920e8c1e880e50e6602c44f1855109e227040fb87630b3e23b447882c70b6a13dc4f08d8910fe22044418885107a21041b886dd116211c4239883b0f0617fc38280ed0dae18e46f5882f1f4e0ea41d5832d071a08a40bc820a81db21042398471107a0f9c35486ab096a1eb46f58597105e08947d3819d07520eac1c6886e816327a43b1859f0e4a157c3ac8eb321c616a43c1888d11a901be1d183d101ca1ccc02d80b10f6201ba058c55907460f444bc8975168a293c50881bb034216840fb8e1302ca05cc4408883157a0dc46f284f90e4a157c5e9820d02fa070c3ac80cf137201f41ab8a9f1b82102c0578023021219a2037c559058e1ccc3b1806f0362283c50589fd052e281c076873309ee02c4504871b0eb236242b1888316822812076c559052e281c50587630e660d5c1b68737016323ec2cf84f707ce28246c486c31102220c4ca86dd1d5603b43c186450cee281473884e11122285c3d6406f8ab20d04392855f0eb20e44759835721c637040378a0f052e281a037c5010ec6167c2ac85b51c26310443f888111060e2c1b886dd1bca22bc41d878302de059c2ff80b1052e03542438a4d12d6219c5a3806f09ea3782058c51907e213e42ac8951148a253c0be81a1038601bc03e8a97015e102c01180b1111d0396399863701ca07044ed89e911de0f0c4538da50b3e000c4f387470d023f4c36c857f13b907063d880e50c6e1ccc02d81c1168a2a4c5088ac71d020f0c6d28e1302ca05cc00186a9110a2af445890e314ba1b420e0c0e50c6e1ccc02d859f0382147447d8a0f14060f0c6d280030e8e1a047e986d9140a15fe32788908a3b384c44083710dba11841e1800311ce040c0b98e751cba06ec526446194821fa454643879482224c54341c18e4a039439984f7038223ec5018a0913a63694327821d0d52281480c8a0683831ccc27b801307ce157c392859f0ea6039402d85bf1c2622041b8898b0382000c1e888e70eea36947e9827b2162009444889bd0c9e297459a84e71ae5070670988831bca0f0c520817d062e26aa072c7b101ca27040fb89e90ea6279c0e089e3138207dc2cf88ef11e618dc39984f707ce27846c48881110622141b886dd1d5622c441d83871d8a26921c3c5511dae27720e0c9e713d21ccc39281c109ee27820e0c59f0382147447041c18b3e155c2e2841d052e220c4ef8eab0dbd03963a983a307a2016c1a0855901ca25dc5a28a4f12e628440dd81a10b4207dc709816502e605bc0b3888111062af41b88de50e4a157c8718bd30a3208340a981c3155615fc4dc806f00fa03543db8a9f1172364c2278ab51aea2d8461e87670e1d03963d880e5036227f42cf86c3062e26520d8c5591c2622041b88871070d03962cf855901ca283c4fe81a1052e0e5c5038ebb21c627dc4418165140a37940e040e58e6613dc00983e70abe1c940fb8e1301ca22043d683710c5222bc0b285190c1e196c20581b10737091c120837a83630c5c11b81b0870f0bdc14b8aba86c3384c0918881157a239c08142f790e2040a02dcb73073627945618a0d06c228bc367805b0e061c941b38ab880b707c42d681a10e660e6c20c8a9b0ab61c0455c84f102e6168c568805b1d1e0bdc55383870ff203f4729846115611c067e9873312ca157c02b89d08d9f2834561825f951e0f4445483d904bd0d865b98ac3141a16b439989e512ca0d84381871b0e461c9455c850b0cd6234441d89d1151d0d864ea8b7306c22ae4399839b08322a6c50689e5151e0f440fb81a1164601e419089b486c32dcc5618a0d0b5a1ec4399839b08322a6c2af80570eb218dc4b489650c9a1dcc560873312ca0f9c27b87ad15621aa4448841d0e021b3c1b090e304b921c60fb887096e70c5400188c516e627a45498a111c2622041b8864716ea28cc4ea87030e4a142c55e4b7583e23b0c4388fff02ca2af48718aaa96e7231418a80030e662dcc4ed88ef16ea1c6c39189d096eb27042cf8733073610643d889dd13ce3df42ab86810aba21fc440824d1322071436e89df0f0615cc82a904b0d52403a5b9c3150e660f445b987030e361c8c39289d112ba048c47d4b73862a0f444ea85590b3e1ec439990551d7622041b886a900060c6c5b98a0f136e1be45184b738ab22d362cf8ebb169722144588fb693ab0f8c3ba873303fe2524858853913a9231618a8b928dbf157c46286de92e33624484888089e7371c1b5884a88b706342b0845b17aa0fbe1fb89c715110e2e1f784f3168d08a641e884108e2109441582b707560ea41c590230a5d089e11382290a72262a1f6c07912e20fb22f6c8e70bd9093634380df0b5a3aec44088590dba093477d4897963e2a9a2aec5ad112d102e2ae840a912f1c4444083710dba225a5a4c8a91515168e0f885a285ef07c417b4b478ec607dc4204a6794ce26ca5a2c397149d))) (q (q (ReplayFast.packedGroup 6 0xe742b3805d20aa01f4354872300621d64012864f0c1e1a842e4816711020dc403780a903e2083410580cf02ca0dec1da8411013a08ca054ca0f02de282a04ec59f0b922214458888106e20f0c00181f1049a0834067814f1f6e12b4554406f946205bc516405780720e7402e8057048225d4489893f00de23ea02bc03900ba2b34119841500ae2a4c51981a507b202da02bc03900ba034456683d100ae08cc31584150e660e742b3809d0eb21c0c38d872306ee0d8c1ba8891042604ec16c82eb05fa0bfc62c8c93196e338c1288cc6813b1d1c31b859f04661054399809d0d521e9c36380a901da36e443f8d891416299c08140ed96921a4482240a99462208c515409d846642f4399839d0ace16fc054809d06e6098416e82ef03c62404389842b0c9641a40118481025d027620a839d02120274501908d151902761ce81f901da0dec4148329033a0272084ca2513f625c451640a9846642f420a8733073a159c2df83d7134a1eb40b385810b1e1d6c2c9877120760cfc33b80a906e6098438940a98c6e08cc85e8415073a159c1bd81891bf602a40f58549035a008c08d82e909da04241ad84b1151103461f889430fd6245c35083d901a1059e2a88f9e82770f5c3d6875b00b615448138a2c825f098c1af87370be504262cf85c911063aac44086dd06e221fc6dc883b115227ec5138a2b145a22bc2ab891881db05940c686a5106e282a04ec763042a167c4fd89090ed9015e04e87330072159c02b896500fa0274506803900ba28bc561839904bd01be1ec806e813b00e41cc88c501da090c120897512da24fc2cf83c3000623ec340855d11d2027415686370cb21b644a540ed862a1ccc01c856700ae01f41e840d1906e2582063c56706e62ce40f140b7942228cc55e81f1104101f639989d10e36274a037c945115101761f380390356159c399839d00de1d641bb90d70e461c6c359805d016241bc4e1807d13a2224405b87ad20b2111c2c4406f80721acc02e80b120de06ac39989c3073a159c03e806f03d206240c190f304b216440ff80af1bf602da037c03900ba02c403e86b320de01bc0d5873313863dfc05b83c3064d02de1e88a0315262a444d5861b05d20bac256406f80ba00e43598567035613ac0378a8f02c61dd44df40b1848e091405b406f8072159c0d584eb00ba1acc399839d07ce02c43ac837706c6365c6e0806f21e602de39c893e816311041f38567035613ac39980570a661acc2df865909da02c40b28377030602dc47d89d3140502de2d085c910fe22040e28371041607bc2ba822b04b203f44a58ef112ad02c632c864d073a435c4148d97053610c40e68b71166e0e0c5b1406f848a031c43c405d807211041f386b303561ccc4e1806f09e20e8c1e8805d158625945068ac1156216940fb8435154e01f417482eb142e034470887ac80fb20d422083e70d661ccc1ce8567035613b403e875906ee0d8c86b8dc10dca0264879407d8e6616fc22489a50c9e13f4448405d807220d422083e70d6606ac39989c300de0e8c1e885670b7e166c6c4888111160dc473b805d142226e40fb893104162aac0b290d700d204bc07e822b0b0616442ca85970a9a1eb4318844b1f9e0bca02ecd89110a22c42a8844107ce1acc399839d0ace06ac2df8fd900ba1c0c47d8a0f0eb218dc36b86a90f5a26942c785970b123b8c09d822a80bb07dc3b1859b0aa216d427882c70e660e742b381ab1b123f6443f888111161c0c41e884107160dc436e8e770eb20834457878304ae02dc0b28179090e435c034829b05b20b8c1bd8db506520eac7d38795105a11d402e812e80df2ae4505895d03ee41bc456405b8b3e174201cc05b00722b0c0378a2f13ca292c1cb8a0d15a207c455c87b1158201f454783c300061a0439289650e66274c10e889680fb16b451783d9115221f440381650dba438c7738aa680df016c01c89e512d22594561873300de2a3c1e188a700062b04340807d1536158c3998da503fe0f943ba827b0d8221b44e9864f0eb20d5c17d83c080fb292c2ad807d0c7611fc27b8ab080df1ec41d1803913ca016c5258397034225945618a0d07a216b40fb806f062e26d411b807716123adc55c81650e4a102c492406f95822794525839703421ccc54d855b09ee1f34558403980b601bc01c89e9138227144e480ed03e2167c39980b113b60f0c001868120a6039456981031b1220dc44283d71162042433040e58d022c7a058c1f1034a22a41ec8807056a20dc36e816513c63b9c87189de807301bc0588a111466384c71f888107b20dc45498b75007102c63d8806f0ab23d3c44288b111021b742cf873300b603944fd8a0f030202c41e1877500061a043c18f7307ae1eb4084c6a91f6d039603785591e9e220436e83710b3e08c4399805b0b7e0394058851d07861c942af869f00063f4c0d9898b02121e0c72e8a5d12da09ec4de410980061ccc2bb8e75041a059406790e30d46104417d905481cb15647a788810dba0dc443f8db90b3e1d8c45781b10f06059487180e5115228c2072c1810a9d01be399805b01ca01bc08489db13d227041e188a71b4a000c4f386a902ce278c0b7cb4b1b11059e45389e70786000c340859f0e661c942af87591d66438c4ef80df05e10426037873300b61ec40848a4f1526284456381bb0786) (ReplayFast.packedGroup 6 0xe401a812f01a20b1c1e8839d0ace25944b48e67035607fc0b18a0d136a16b406c90d50bc6029407e8ab1031207a40348099153604a43f181970fc900e601c80351419015e1ee8a2e807f069439684f10b72039470a4039807200d401f80d103ee16b41a083db1d2a11e446e832f06e220fc36e8ec716763b2c82880b50de900fe01a803901a207dc15989e480731d7401a80a9058e27941e8803f136a00e406c896912ca06840358ab90e4a015a035c78502e607645678703040e01a403b807907221ff45258a9b0cd61b6c71b403f858e0f4401a875d015200fc01cc039145d00fe4f2803f0e061c943c28ab8807f25a44b2875d007e2ae402bc55f00d62a9c6f7836b00ad01ae2d680df1df6124c46a83f71002437a02bc55f09f207fc2e085af043a263c19a87590c9226f201fc9e50eba05cc0da89e5034200fc1cb8155149500fe2d68acf0c3e391c06783f70fe625fc7fe4035804a04bc01a803f146a0274509800300ae02a418f89bb04661be420a83710d262afa02bc02500ae00fc01a8a35142627ac1e180030b3e170c44088e700ba2ab202bc06b007f00fc1e1800300ae01bc2cf88610e9e18cc505868708aa281a037c03f00ae00d405489fb07861d742cf839d00de28b42a88d8900b6220438183710dba0c7c82882331342000406c83b5040e059429b80c706f501be22a86a114520fdc249403f806a04bc01f8a2510c201ba02bc035023603ec1e1800302de00d42cf8a6d1c2622041b888e700ae017437c89ae80af268451480d9040e05940b98056823727ec6c889c080df01bc00140fb806a04bc5128d9113b500fe16383d0806b00fc08d83c3006a009450984391376000c06c81ab0b3e17b45568455157e3624440888b06e239dc103816521ae01a41f08618807f009401a89eb007e26ec08d83c30006009401a8a1301b2384c2f680fb110221ec081403f804a00d44f5803f157e03ee39284f90236009401a8a130ab20f0c001897d12f607fc2e080a91c26220444188e71d562ab403f90e30b5e27dc10e8ab706d6263c07d8aa0807f009401a811b13d6284c1e18003015205cc2cf8e1311020dc432386dd11ce39d4556803f0f05046e01a806b825e009454a4041873a06ac392818d0d42435c1cd804104b100d601a855f0e4a01ac0ff811b03560e740b1818d0d4207a41cd83f11399046e03580350e4a04bc054816f046e046c4ca89c10e5a15648548f4f07ae220c6c58de50caa054c4fe411b846e0f0c001855f0276046c1d782f9085904ee1e1800311de23cc2f689df1b2a103a07dc41d0dbd01ae01a87250abe04bc2cf80a9140601ac4d5845b13b61564709888111060dc46f2898b1e72054c1eb8a410caa0892035c0a9064a0f4201fc677027500d60b7803503060f0c001803f00d6282a01fc16303fe06ac2a88d89111639dc01f80fb11f623f479c83d7085a029407e835c81f700fc6c48881111639dc1b8875d0aa2016c38183c30006159c1ce81ab01b2081c0b290d701f60f5c1d68e4306f61cac59c40fb83560f0c0018567073a10b407e80fa807f167c6c488810dba414433b875d0aa2016c381887f09e20f0c001816303fe0e740d588e911d61cb479c83d7085a178c05289b10312435c2268099007e26b41bd8e53076a0e1428b4183815205bc3ae812f0b3e2a3450183d1135615441638f4f00b621fc44087050eae1b74828872d0f36060c544845d0a0a271a0c1c65f127a2504365848509b213a43588a8a806b05bc3ae812f015208dc0c180351382282c4ca85591b123ce402d888307ae1c0c6f28d8b02fa19544fe40358786000c01a806b8bda040a01ac3c300061d742cf84f10aa2362402d887f1102220c44587030e0a0dc441886dd1bca39dc828867d00020abc1d783b51b163cfc0ce854b0caa03f4184830b006a05cc4448207037a0e4406c88510ad500d63ae805b0b3e16d44c888ed11e2272406c85c70e5a174c10382d103e607d4094886f0c4a01ac01a4183846e167c36589db128224f45468a0307a226ac09181731c260b1c382845d10fe22044418a89038a0dc432386dd1bca1a6474782070f7241440f780cf07ee12b426a84df15162a1c1f68f59080d060621c893f128641ba0b7c31f0151055632a8948827705cc3dc820707ee256a097c12f00060c64054412f858e2e4a08dc59f1c26000445d410980f210fa076c4cd156103960d284f103f2154c20e852f0af2202425b821a81a3000c1e18a8e815300943da409d87862a5202ec1f10b8622041b88e8f00ba3b0a037c3c3140501760b28057a1c6040a01cc3df208d00be21c89ba804b1ec40128ac3141a16b401780250072259402b8733073a159c3ac872300f9015e0128ac1158618dc1e180030d021ccc4b2905500fa1aa4363864f15620b1454d402f804a2b0c506803900ba0f445478a2f07b222a4403883f1b1a0cbc0f885ad06e2082c0aa87630d8a3b1c05a802f0dba202416385bb1582258c4b38bcd0f0609742ff867908aa2ae42788503056e20ac6df872f084900960128057158e25d401c839d0ace1ccc82a807d0d521b1c3918ab50eb215a45e7402580ae0f0c0018039073a01742cf802512da244c47d81f101ca254422a895d00de3624381888105320e6a012c02500ad01be34080e50efe19bc08140258b3e0f0c00187330072)) (q (ReplayFast.packedGroup 6 0x1d6080843c80e708b409b406f8f96024200bc4ff002d01b62ce898880af16b42e3403f8242004c08b403981fa168406c861c806b037c54140078072001c506402588ee135c79d851503fa07ec0a88022800f00943d980250f5e009401c8ac1000e1c9c55c85a709e20f1454781f70792000c56285b90eca00d455380df11b21a0c3fc87ff0b6e21043f3885b11622ac423587d1153615942138ecf136a3dbc0df848f00d203f41fb846509a218dc3694035807200945628ac1000e1c9c55c85a7078a2a3c1e48003006a00fc4da886b0ff236e40e2806d145e015c37080c51b362ac2036c0250792000c01c80070e4e2ae42d383c5151e21ac3fc87570eca3a6455886ad0f8900fe0038035007200941e28a8f158a1d9456084f31c3228bc55886ad010d00d62428039004a0f145478ac50eca16e456080070e4e2ae42d384f103ee0f24001896312ce2a6c01a89b510d610fc3fc87ff00ea01b441e875710821f9c0df80bb0eca0f6c39683a716761e8c19682b10d5a1f1a01ac02500722a6c1e28a8f158a1d9400387271572169c01a8a2f00ae021c01f80bc806b00e4003896512d241ba003c06f004a1ebc0128039158227941e28a8f0792000c1a08ac50eca00d455388d90ff21ffc6dc87570fce20cc42d892f145e01e454d8007136a04446cc87c4800f1a0c06f85ab1fde04b47b782d5091e11b42378053020e01cc03b8609000e096a03cc0250792000c1e28039151e23643ff885b0d06037c4f281f707f22ae424783f7099100d601283c500722a3c56287650b7227940fb8079046e00d44fb84e1157213c42d38e8f0ff21ff4420866b08d61ee41fb814306dd00d603c823700722b1454d8039158200942d983c500722a3c3b289e50792000c4b289690f1e026455c8e1b030e00d405b4079804a00e456289e5078a2a3c0fb83c9000601e44fb8ab91d1e3ef43fe87ff0e0619ac3f387b907ee02944da80d9064e1c3409840a5807202944f24079804a00e45628ac113ca0f145478079136a02a45178057125e203c47287650f3e1c5405ec6a901d901e6012803915360f1454783c90006036403c81090b4e21dc7418ab8815300e45628ac1007200941e28a8f0792000c4f281f712ca25a40528ab91c3605940c78ec10152190455340a9804a0f1401c89e5151e1d944fb8a9b015202de2b78ab081530c1426640a5804a0f2400183c500722a3c04cc1730aaa169c27883db0eca16e40fb89631d2a195c46e8371107e191c42b8211041e0ea41d3850b0f7211ac33380bd154e033c19783f70c0a16cc255841f204100e601287af004a00e404c87271416166c2a883c5140601ac50940998072009404c8a07078a02943d78a12814b16742878a02813302a401c8a13004a0f1401c8a030132282c4fb8a051d3a3dea04cc025007227042ac83c51406166c035405d8e4e2aea01cc0390b4200941e48003078a026451281f100ba1de4544405d807200941e28a2500ba1c9c5468d8910fe36e43d78ea5152901762428039004a0f1451285a100ba276a04cc0250792000c01c81f701321c9c05280b70a5a1ebc55685d9157d02de51485d91459029604c80250f5e1c9c242810300723624052887f14b628d2052c0250e4e121408185510b4201aa04cc02500720f240018099138a027629687af13d502667098da7013100e601280390e4e0f1404e8a8d0aa206ac2d083c9000606044d580d91d76220444583711cee081c09881651235027604e81f70072009439385a10792000c4568d8911020dc443580a501531ebc01240a58aa201ac4dd409d804a00e439384f302ce08b40fb81ab0b423aec440837112aa082a04cc1f70b4223641058e8305ed01be3d98024807300941e280390f5e01ba01cc025013a08dc38f85a10792000c1e2803913b626ac2ac8e1301b21cb430e88810666026407e837102e60f5c1138a8c813b00941e287af00de168404e8433004a0f1401c89db06360e1a050c4f102e61ee443784370379027601283c50f5e0274037c06f1529027601283c900060f1404e803913b6384c44083710142386c83181651f722a22050ce131102191c012871f078a118454686db014100e67508038813b00942d083c513ba2a1c2ac806a80df07dc2d089eb1c2622041b8887104163a0c55f40418eca171475188830e5614a47558f0e8073009439683c513b61d9457281f70b420f240018ea3161623744718371177a3aec2a889e31c360ff4569403588ee135c7a38f3b01cd009601a8ac3007200d40128aca807300e401a804100de0f0c0018a11146607c456a81a51b0e201c1b88fff1556115405b4041807200d403783c303fe10e40b190d507c2000c50889b901fa03644bc81ab12ea09640c4804121ae0fec55e406f806a28440b789b9152601bc01c409990fe22043ab837121ca1e72037c1f70b4201ac13985511556115455e4039806a27a40d08a110ab200e456a8a33150207c46c382b5157a36e40b2887f21c6047c5554039806a28442d089e9015200e454983c31292000c04c8a4f00de1b0c4dc406f929201bc50840998caa1c0c392836080df15244f481a10b4215645278b4511262a7c32984e5218a01a42bd8e12807300d401c89e880d71e2c74a40399d42284201ac039004a00d4562403f8aa600fa01cc035007228bc4308a0c8073) (ReplayFast.packedGroup 6 0x11cc0d381a301ae015c3de87c3114614ac3be803b0a0d01b605d803f0ace00840d585c1152629bc4878a8d09f2048c83d817f151201b454341238042243c546803f0ace06ac2d0887f11021d5c1b886dd20821c0c4c58eb907ae08ac4c98bd507de146208dc3f71102146436e90cc822f3bc4203857500ad03e653a890f156901be00387b5004200fc037802f152901be05d803f00de435421c89a91372243c4d9899301f2044e2f189b081f300fc3ae90d501fa10e42b385a101f226b473989af0b92220447383ea81f3155c2e2805b10fe1c0c0e28bd5134e26ba037c021063e26aa036c06d00dd026e2ba805707d501c655d8a7b121e2b1a010c07103ee044c04d8021000e24dc78a827312f625443d7880312e9008601087b3000e026c0898071004207dc01f81ab0b8209cc07c84f90aca01b43d887e100de3c54556406f89be16bc202851300de1c6434740f994fa200c539409b81f2001c08d809a822703e40108007024501c601f802101f2001c03881230ac21ec42d081170aae05fc43f88810eae0dc45c781651c36168408981f704e62cfc5ea87031fb23c545654117822e29c2091c9a91e2a1ec44dd4071800e03e401087b100e1046e3d88020822f3c5455040f9863e008601087af074602f2010c02103ee168400387b5022e026c70d906302ca03e4105409b83ee168404d88ad0aa205ec08941178b421724440837100e2406c70d407183ee16840b3811300e222b2089c06b14fd042627c871d099211143ac40f98ff20dc43ab888120f62cfa06ac7410ff5026e2d0820b033622b2010c03f106a00844bd8f150083001c49b402181aa00fc0d5822d100a17042d0856721d6010401087e101f2105c2c185910b2a07ec11c8e5501ea026c78a832b14a21d0c3a9854d049e2edc68b8cfd050a2eba07cca7b14fe3a5439683db0eca238c7518bbd14e203e453a80fb8226119a07cc52108da3624539906314ed00862b3822d035638bc0f3809300423f040fd8416804300841f884c9033101062b3822d082a0e7438f906f12c2212c717897d129a154403483db008103564c2803e812b06ac04a409b86f237cc0248c74812b088c033846880db1cd4745403f807e156485b809a807f01b44c88007007e075c04d82370b8202840ff85091c82241c45387af0d5214fc07e89e713d21c44487872910fe278c4ef81c50b5e02542cc89e108d612f2050c7af017901364138002807f026c85c80a113d603e404d806d132208dc003890f13c6157c01f845d13be16bc833887f11021d5c2658eb90e060f5c79a8f4c807f026c036890f13c6157c78a89db132223bc11b85a102ca419c43f88810eae1b7475c831107ae1c0c1aa842d1e6a37bc28c803f1eb6277c02680db17c9028604d90b900da08dc4f589e70e2221fc3ab8b0b1dfa03f4090908f13c1026e04d87b10141026e003806d046e028406a83e5120e142418780fb01fa39042a486a91352273c70988831bca05f451d887f038a24dc49d8923124a225453a90b521da026c53840fb939e06840ca8a770fee22241178c5881ab001c4e7811702510286003806d046e26a44e78e1310fe29fc08d80a114f6220c6f2817d063a28ea050cefd01fa04848478a74812b13e4201407182f61252036c06d2172042439984f711e223b4084873300da001c0eb85a113c201c43d789e90f62279c05081ff07ca3694354856920ce21fc44081c506e21b7404a89df0b5203ec8458adb119e22dc3bf87610ebe39d401980d50bf2108c2108852812b157c27c88f311de170424285af0b3211ac23d84bd1fa203f44ee88e10d36215427080950e8e1022050c1090f5e27a44ed806d06560494833887f110220f41b886dd051101c603681090b42064c4f185510f5e27a43858daa80db0424003812d03fe01b42468a7480db001c084812d114e29ec3998da50d521ebc53e89cf1c26221445880a114e62b6c31b867f07ca220442c887f038a16840368071203211b446780fd14ee29c4245841b1e7e3c142af83f71e7a052c22f40a1800e0424399812d1b4a1aa43d78a7d07ca07fc0eb85c10142230c53a40a1939e384c43f81c500e229dc27c855f0b5e16642358fd1097229c420d84e10a26101444e4071939e068470988831bca2204323887f038a222c2ac8935127216d43fb812311121ee43848705037606f43818391005a28ec20c8a7101423f44038872f070215d4238847302ae36da096c007139e042408b87b10251045e53781f71c2622041b88116825329ec5378e1311021b741b88a7d179a22bc77381b10e0605946f78a7282130c7c084411b939e29fc7508a6e822f1684096820a821304242ac80071c26220c6f2811702361a5c70988810dba001c0948a7d025a06ec18d8a3a825b05940b98a5882531d74469411b8d2e29ea08bc69714fd042600389cf13d6279c78a89db1292152408483c7000627bc08889e1116623d44ef41118b42172443f88810eae0dc473a8134821316844f4875d01f622cc83389e1147e21fa083c8cd151103ee4f485a903ba1e0a07cc7b313d101be1fa806e81db001c31a40e784fa129a072c0070031034639387dc818f001c1ea40c5800e0f2a05ec007079d02ee2f880f8816f1dac24840a9800e184a052c0070f25026600390aa8123001c17640878b3a206a03cc53d131d)))) (q (q (ReplayFast.packedGroup 6 0x3344be406b80260fc42f885e111fa24ec4bc86a112c225a42a8801d122e1d3c4be833100f9004e1f884c912d2004c48b89610f5e033a009c9690df61dec00986b3003a242c37b855100d6178c47c40cf94ca25f203ec07d1285033639989d08177007447d40b1848a0b02057c3170189027e0a788a081372b9c57140218042315a04ac34b1921023e2d781b6805f17c401740878ac237cc7a98fdb036d01e669f8d71050a2f1a038c08f120901be06a90d080db007400c405b8bbe0cea026c559033e37a42e1402f8026045401740418efe1c0c01fc165150a146201dcc8f068a324201cc1650f9d00be2f083f2804b05040f1402186a2313a00ec02500760084453897b0f660072010c03b03fe00bc092803f0ace06ac01085c10072010449987af0e66241c0588da506fe03f4354841b1bce131c31885cd009a2b1c01b8aa8809b1c4443f81c5097e2ad43948aa2808300e401d802f0f6a386c0b2871111020dc41e3804c807300e43d7800700e200e439984f7005e00e43d7804102061ca455e404180760f940ff802f024a241c07e8711111639dc0df8003057a175443f81c5007e001c3998da50d521ebc0d585670b8203e425f841b209a153201cc025157e15443da803b005e00fc1e390d50072000a01dc0250042028454a402f804a008401f802f007607fc02084c91c3603cc3d7804b030a25ec02d89ba808300fc0108025005e00ec0d585c10b4201043998ebd120e36941bf80fd0d52131c20d898d136100be01f802500da01bc3d7802e80df01b401280210f5e2a52036c03f004a008401d80411d7a26cc4dc890f00d3001c4d44041804a25ec00e403b935620d454a4025807e0094020803b0ede07fc1f085e3216201a2020c03b007e178c0374025804a00fc01d80410206435407e88f6808300946c480790aa21e6400e89750eba1a9c020402580761e6401f806d004901ee0bd88cc80d300fc01d806900dd01e64458e77007600fc1e390d5000603f40df406f8b42172443f803b0f3200fc00e895721aa03f484780c7063225b2036c43911d101a600981ab0992386c0258185124100ee010893f0f32007401d8069151a132438e8e1b07ee05940368a870a2638d4544406d804224fc3cc801d00d22a3470d816509920fdc01f818b030a01bc01d85a10b8a220444183711c623aac4138a89000601b423b8557127e250c08c8079148201ec01182bf03fa03a4066407b885e09d203cc07b088501a6037803b007e06ac0108d8910fe22043ab8371010e01a4537817b02423a6454480791cc101a6043803b1b12222c73b888106e221fc3ab806f007e159c01081ab073a048474c8a890e5a01a40b28e6103de15dc793822a80d300fc0d581e900d23dba043c03b1b1222041b8887f0eae01bc0928021127e1e6400e803f035616845438121000e29bc0bd88271db6233400183f715121a742d982712086033c104807983de15dc11583d71f9101be01d8021127e1e6400e85a11516172443f8881038a1d5c42c8079151a13241fb90dd1512418c037407980422a2c49f8799003a001c537817b022201b2037ca87043201b63d98a908077008449f8799003a250c01f81ab0b4226ac012822d100a386c0c2818b0c06105c4c980231caa165401d8a8b085e0c3404a403b845a06ac402872d127e250c30183d71c3606140c58023103a13e42b3803b0e8602ba01dc799150e1ecc2ab8f5f08b1009601f80250bc60074012803f007626cc4d890d501fa146c3d989b68077009421c803e804b00fc2b3803b003a00840d585a1128626ac5468a6f045a05ec20b85830b22165c0fd80f503323d8403680fb004a041c543406d8e5a16542a88a8b00da2a1c8638a89023e21fc086831f0eae0f5c52987a080db23342e28a8910fe392c0e2875704322a4202dc1ab045a027a01dc01d0ef6008401f85a1030226ac81e87b3136e1cb408985510a361ab407e845907ae10b200ec0070f6a00fc2b38021035617042d0806f003a2a544be8acb14fe07fc4878abf006e2ab403f85af043a2adc03c837f0b92106c43f888121aa071436e80fd132612ec5ea8573094900de2d089ca803b01bc00387b5007e159c2d080bb00da43542f180fd006e264c00e8ab50b9221fc440888b038a0dc473b803b0ca639cc02d8aaa807700fc2f18ab521aa03f42d08a9f1de215d42e383ea803b00fc05d806d21aa00dc4c980fd0bc61b2c2b385a10076021c739809b1546253c4a9801d0b921ac435788810dba4144820870700ae13a204dd07b0236271a043c5a10b9221fc44081c506e21b7482890410e061c1c28c8bd507ee271c551894f12a6045c54b403b807e02ec86a899301fa178c2b385a114ea172443f8881111607141b88e770076194c7398a7300b7036c0958069010d00ee01f85e314ea435407e8a7101363bc201bc03714fa2af40bd8d8911020dc441383ea806f00fc86a80fd0bc60f842b381ab0b4200dc557810320f6036c43f8881111607141b888591cee269c30c8a9900d2194c37f40378eba00fc86a80fd0bc61b2c6c4890f10fe24e449a8a7520c21ac4357872d0076243c6c488810dba24d449c85510eba168402d90510e121c146df88a301ae117401b89c681af1b2c3458057858e031a01dcd8911021b74323837110fe07142a884f10b423bc44d38e530aea) (q (ReplayFast.packedGroup 6 0x8ca10cc4e3046508561cf810e84232ff41a38c06841f074411b407b807201ec4fe420d95f2217c6324209817e044a04accdf012a3312103c1031571045e01c800700da045a101ccf319b20d4464b41fb800e0edc0b0833683f307e46368d3106a634820fcc1f9190e0d4463e41f9869e0d546ba41f59af6349c1a58d6083e7163c82683c083df2ad45048ab710c228aa0f6c03914d2040a0e6c7190a25072e00081e7012200e4062805721ee0eec1de83b50b6607b40f785990396325c0e6834918b907360e68cca83df2c1457a8349161907b65838af706922c3a0f5c11f0f69079e18d81eb031219dc00082df03ce0e7c0c482fb00ae1ecc3d7803900ba27bc30341eb85521e5c0f3c1890072000401d81dd876a03120bcc1791a1a0b3c609417985960b34602416b9a9e35dc1668c2082571b9c09540a1806205da03ac77b017900e601c800714f100e6003807514fe079c00e81dd00723d0c53b407583ce00740ee81f10b42001c03a81eb14ed01d60f380070aa21ec453d801d03ba069439981f10b4224d449c80a10f5e29f402b8d891dc222041b886dd1d86083482d817902d629d44868074807300e40f3801d03ba07c42d0800703d71ebc53e87b103d6082c0f2c37103c907ae0b280070f5e29f42af80a114f607ac5398041808207920f5c733002208744eb8dee80831b7433f80408073079c00e81dd000e29fc0f581ed0072386a0f6c00714ee29fc0f38551003a3bfc0ee41eb800e29fc0f3801d14be07720f3c0071401028600381eb03ce028453f852d140107ae0ee8007003a28020f3c00714dd07760038a2283b72c544e041d9803a2b0a0c1c815021d05fe2b3802103c614dc136875880bb060c5078ac902fe28c40ec8ac103e236441ef883700ba279a0ecca0f02fe28c456481d90936238a0eccac9158e1d740bf873d146105fe0bf8a0e809f0b1c02741cd858e0d9207cc2c701f1017e1638f6a80270b1c02f40038026000a077c0ef0005072e163895883870b1c80b41c1858e0f4a068c2c701a106fe1638f0a81ef0b1c07b41bd858e09fa00dc2c7003506ee16384fa836b0b1c73441b38d72000a0d8c2c70e99032616380c8835b0b1c1dc41a7858e380a0d1c2c703b50686163844c80130b1c004419f858e236a0cec2c71c3d066e1638886832f0b1c7b14193858e3bb2032c2c700c9032e16380ca831f0b9c001418d85c6000a0c5c2e5000506261748002830f0b5c001418585b6000a0c0c2d9000505de163826882d30b1c13341558646000a062c2c7018904161908002809f3c2c052800d0b5e030201fca7b0022159c0c08ac103061ebc3998ac70b3e283c0f8896b12de09ac55d81a50dfa2a44027906d1dc221fc44081c506e23b0c106816502ee05a4059905b20aa055455986a917aa041455488cf007e1d14210867b0d0a261a027ca0f15822b1c0f8859f0e66075c2ab8a9d009e26dc34882731566134c554404f8aae2a7428f8a7b0dfa2a440f8826b15761ccc008804f1552133c559906710fe071482b88ce830706043da8ac114f6060c70d902b143a299450d41839582059450786a507be2b220c0ca0f146205fe00e8ac082fb000464d40f581ea341468783471a0d05ce1408626816319c409a4013802602c2077c01301dd05be009899c82cf004c4f94163802607b20abc01307490556009889482a7004c4fc4073802601ca03fc01300fd0546009884c8277004c101413780261afa09ac0130be5008e0098022826314c429f81ea81d7004c0a080eb14a904be2588147095104b60c88195009617d2095c78f0f69031e3c780c682530af4001412386820062090c3930c79047e39986608043008408f834f1025047e66f8355192100ee08f85470075047e62a8c570686313a010c02118c901ee08b8a4b149201ec521411b87c602f208bc1171495031e17580c682330e4c4fe4117820629a450f411587c61ed2089c111164e2db41a58b508223044438b8b3082230d0c1a88b5a821f159c3ac410d9e6a0cec39c4107820e309c1a58c16820f0d0c1a88c1a81f702fc0e540f581ea354c1a18d4881eb0d441a58d4481e703cc07a8d5d069a35e207cc00704dd03d60798353068a359a079cc8918f20d1c63f40e986a20d5463f40d981b2319a06dc0d71a1d036663782cd17bd035e69b82cd180d03565958b2d0b3102ee68a8d31068e348201ec99b01b21fc200fc03d2059004600f801112ea24dc4b288fb003a244c43086fd12f6417449f401f92ca00444ba859f12ae02ec489801f0e66075c34888e9019b0c5c063401f92ca00444ba80bb122625ec43088fa80232594008895d003e1ebc4bd401f91f6154400e8eff1225004600888fb12ca0074489871d0f5e03543b4897a802323ec4b2801d122624dc00f80110486091c0c889ef0462033462a838918a103568058e4e819f0a145d640cd91f624dc00f8011032223bc853852712ea386c4ae407d862a000a035c3c700050136217810f00cd00be11984108027004c4b486fb11fa007448b87af0de1004e02687b5005e004a026c4dd0027004c47988eb009a01ac47e40778f6a1cec82d406b82ca0fc40b9817112c2128c49d404d91fa01ac4938077009901ae47e8825009b25a437d801d009a245a009c06b002625e447e85ef0be217844b4801d122e1bf40f889431bbe) (ReplayFast.packedGroup 6 0x226444d88470faa073c06e80ac805717ec2fc85f71af900a60148039132a007401589a1137229a41ef86d5136500ae0148995003a21844d040298f3203944cc4015847200c400a829f028242542b84015806201140cb80150286001c0148236802b2c5c0cb8131006213e427f81472012065c018818b008a00ac00a813109f2278c2298228806313e411c8dd5002a00ac042858d0afa12c455280470b0a14ec29e853f0a6213bc273849d09a200c431482a0806314fc298853b0a7a161411c84f91baa00ac00a858d0afa12c45528047032e0214277849d029e268c09884e709a2090427e80310eb204dc3da871f13c606547ee8b1309122b82042c4f90b1a15f42588aa50de6011e0428aec802b0054015c007031e14f42988197033a02a43ac4015802a13f427f8007067500560cb801516d22d6401c818d02e60d1c0c98b7c802b011c01582f5002a0a3c01c818d035a185c1668246805713e427f802b0092001c0cc402b813216342be84f90472375402384b1031a065c08884f9047237540038039033a00ac5af8aeb15b22bf45b38489087605d44f6402b872a00ac0488ae880570d14015409189f208e46ea8b5515ae2d5c244843b13d9011e0c58797032e14f4298804703261d62023c18b008a13e411c8dd50122069c0234091832e024404c81e702220a520cbc197053a02420cbc29d09f208e46ea85910b1a13f429f857d000e065c2588039031a185c0e1824f048a0944166801517620ebc17c8243045612245528a29154e29a45034251807213f427f833b048d091627e84ff06760912127c1c3007213f427f833d0bd6091412382cd0029065e0cb818e849b001c1264239800e08e4126c19f031908e60038238848f2b7c578834d15d109165808b7d069a2d62121cb7715fe0d345aa42398a7614c404c8465033a06320aac8430c5e0c4a083c155020e2ffa117cd11164a009a114c0011fb9085e3768bf6830f322c1408b9680b705a40bb800f00b504361f2810c81f3001c1d040b1848a02c2045c0f9030d0136045804c841f29ac01c4201818206d20cdcdf300be065c25640b98cca02e415d417396b20d1458041118a622042071cd8914c6284a070c1ff018902c631480b08167085c0dd404f809e43da055c233193d027e4da801d132900f60138347044a0d0402b803d00eb076c3d7806c807b08c464f4027844a009c01e8149191d00f6013822507220a941078c8e804f0e4411280bb044a2ebc03a8c4507220d041528027013e055409380ab0166031c68c86f3007a22fc3418996816702ac1a08391054a009c04f8075044a1bcc02b8485175e31141c88155024e02cc2d980c7018a1af460583bd075e0eec17a82fb04f21cfc2168cfd1a3642d44d089b503da0382055c225029e323a04fc147037e43dc0068201093e023a03ac02705f20e4409e80750fda066a03ac0c71815009e1c8802703120552013c2251a3a031c68c8391030203d40558d17004e346c366862100ea0e4c0638d190cc608f42ff863f11322174344870712de3bba03ac3910de602ea013c6e3044a02ac68b8391030203d405a80c71a3202ec013848509121ddc6898c451f4e20ac3e98075013e323a03ac43308a22ebc1469086804f08940638181072203d40558d171a3202ec01380b50cc634742ff82a500ea038a013cd19004e00cc5d78d13029a0c042288cfd09da0a0c31184c30fb63112071c0b501c502ae0638181072203d41128d191a3a0a940888229045e1b2c12380ab1a36090c11c40ab8d9602d43318f93105620bc3df88490f9237c4689860f089e1d442888cfd02e62ebc15580ab00dd08e605a824d1a2600cc071c0e3024a0c1c622812704710936307844f1bfa041415584ed175e130c0138c45024e038a123c391044a02ea121c391044a031c68c8229030203d405a86631a3a17fc03ac7d90fbe374c3e482b900ea1a3211fc66d026908be1c88225018e34640c080f5016a198c11782b684530a942428489045108be68e85ff054a20ac41788490f921a2c6f8822e8473323c1078bae845f1214114cd1308ae02ea113c39102aa0d0c1a882a5044e2f14114814d1ac908a61078cd2844f031c11488c0844b0e4411281550422060411380f480eb0e8c03a4229850e21ca113c0c711820e4c4394225831208461a8834307220a94108811100ae03143b780c711820b2c6a4879107760b842cc84971ac9085e2d8801a84230d0c1a8839102aa0b3c0638d66835306a41a8834316b906a6599834716490556083821081df2dbc1a58b2881471b1c08f407783e216841df803880e300e4752880706e220fc406807103e23a240b28a3700d6386c546407183e2082c76185ad151e01ac561403b800e086c0aa8071073e00ec35b823f219101c60aa8703000e004401c878d017a1ed403889c1141a1d2c1118a0a80e302f43818007002201c451789e506ce088c55c4071817a1c0c0038011007201c44e28a690446278a038c039042e05c4709900d146500ee0c6821b000e004401d82270e3a089405e403b8072086c01d8747000e00442b3807101460c6c37484ef09da01dc2de8477014a03bc250815b0b32075c3c487b4814742fc05181a91c463f0a03bc21b007200ec0638ef5036612b405e807709d9089e01c8007032a00ea112c7b504471ccc390421b820a))) (q (q (ReplayFast.packedGroup 6 0x6c03380a5022603cc1088d2b0156426405d8e0d029e05340c340a580d6019c1da83b701ae00240498025813e050c0124009800e029400440d7800e00440178053027a0c4c0aa90988013298400484c880cf00e40d483b50136019c597835116fd019e2c58587008603540a3809e80870d441658b4e8037033c3a387510ea6010409587b5014601ac3c38791001600e404780431652006c16583b51679010e0358043076a145c04f81430fe9010e496803913e2044c152806b000e004404f80b305ea0be41dd82c304a6058c3168ee302b23bdc15380670046010c08d8106816700441e0851702b602cc07582a6814701ac3c38791007221d41d683af007a145c047809f0286000201ec03901ea02bc0898007002200f4079821101ae02ac07580b280831d0482a87af0f56010402b804c8007000c1da8736809b231c48e40418d521ebc02b87410c6e231c82d81010dae22ac45a8db9038a2ef401c80410146419c5178ff31561007e085842709b6004400f8191009a008a067c0cf031903be25683690a82109c24140e78d9216f42628598806700cc30084891149037601c81f701ba28b46c48da71d11037601c8a6911ad033e003819c815f06a400d4095812a03cc64f83430352009a049c0390462008200dc0ef16a5005e1f48f9713e1002e00586ef0c1e183430885df0c9e005c05e87af017a03140c48039000e0ce405781b3114207d406e8f96802f193c32887530ea2002c08686ef0c1a18442ef800701ce027c00b889f0676057c03940178c1e1844305860d0dde002c3a887410ea6194432780e700ae1e4404f80170bfa16f43c380070072044c15290990166041c00d80f3004e08441be8d2a8037015c0988038802f043400586510c22182c306860f0dde1d443a9864f01ce027c02b85f50f0e1e442ef8039000e005c2a2858700e604bc44f801b09ce06a406740178bb61bbc308860b0c1a183c086800b0ea21d043a986510c9e039c02b87af0bea1e1c3c8809f000e177c01c80170676044c1529099003606640838093022a04c6129808f13e2046e1678389045d045601c80f3023208445da80df022e0a0468140e7807201ac3da811f118e0c1c363842d09da08cc101407383d20524414400b82360434377860f0c1a182c30885df0bb6001c00880390ea604c40058115018a02f40c481810f2204cc3a886510c9e1ebc039827700da3e948218119060622840734133817a1ebc1f441158ea60f84003811b0bbe18443068131001a00e41d783ad01ea182c099811500d6023c28b82cb037e051c05d41158dde045200dc007001a00440c4801b01d606fa099c11b000e177c308860d026200e41d783ad01ea0ecc08686ef0c16004407981a9004e0d0c05583e30f6a1d443c8806b01ae006c075c14301d5046e08686ef0c1e18342b085f502361ed2086c60f0c1a18442ef80070ea60434098819502d204da098c039000e21d40b5410d807204c400387530282183c306860b0c22177c01c810d00ae031409982a5032a257c2fa4133818a001c1da892b0a2e04cc0d8833a821b001c3a981410dde183430885df0072060409b8195054a05b4495806b0f6a24a4086416d8c1a18442ef8039000e05ae19c82a4826f0504307813703021bbc307860d0bbe001c03587b50e72227c3f741418c1a18442ef8039000e08c43a980210282227c04a41698992015a0a0c131007104de26480bc8263194409041118722179c1a9834718ed040656089b71566417c51840a39586284400e8a3301462ad40808fb281472b0c50885a102222a7c2e2887f1b72007451981f11d4a38244548acb07ae028c54941119586284400e8a330b4204447d88aca8223134c5558ac311fe134c5558a11158600748708a3281cf09946a68d3f1a4231240738d7281e70d441a3822e80a70d6407982cf00a500c621d803081ef30541658c2e81e7300c61582cb182102e604f829d00ae03143b78039000e0e7c3aa8237000205f405c8cf906aa065463040f1863603c403e40298052267a054c58d0a4a02a481f40e9818a015c047c76f0072001c5b58b691a461e343c88d7901d20d2c6ae83b502ba0edc28b800901663d840478e24813f024435e406980d2010607b89b9132a027c4d081f1136a09ac37e89b3135604c408889b9136e0594079855f136a23a41118bd5008226ba098c9b5013e26844ca89b903ca3b0a088c7b101e503de3d780f3813e26844da89950b423ec44dd40dd80da19d2069c3930071033e6908a3d1ae5032607d80c8817300042088b1b01ed02b640b8be2810b28d45908a2c810302140408179059a033c67d409187d61ecc02b40859a0234cc1428bb2810330145fd828514ad014e68582cd1805011e28b816b008e026440c4047808e021428b802d0876024405682cd07fe34e4427828f0fae00e40d68c7305fe311c093805303be05c404040ad9812303414780070072068c0d6817702d2309c5f085df001e0d342eb82ff182e21141808bd9067a374c61283a30171024602383cd010b145c04282cd049a352a042c517049a3072023c5171aa2308c11e80390132093440c8d6f087617ec0238d790c2e064c13c828f18fe350402a823b103e034c423816d0801011e1268d6f0bf600e40038703008e06b402d80f2808f10ec13c828f1a8200c631186430876) (ReplayFast.packedGroup 6 0x1ecc3d7805d00420ed4000800f024a004c3c7878d000600e4003820d1c36067c04c82f506360bec10b8607000a03e429a80a700f6007c366863b17520954657401f99ee0d3466640058072001c0bf88c900f604840e44001818a1e443c3801300360014000878d00720eec00f8b05160e08340dd891f192d007e00980010186001c02f804501e1003e009878d0072003c00f8001018606fc0da820c803f003c00d80130f0e1e44002c0070002007c1da8005160e032c07d400f80261e34001800f0002027c147829d01320be40038001003e067c01c806915e6008c1a38bab196233dc1e68cec80472fac5ce81271871003e04f801b00261e1c3c8878d007200045828b07001e025414980c5075e173a007c007001d00860008012803f0ed4045401b8f1a1e3c00982cf003e006c124820f0189006e165801b0042030c0df81ca80430b2c1248039017203d200fc0c500260b2c01c824b04921e3c3c690cb00361e941d789d906361ebc706401b818a0ed43d2401380261e3c3c387910f1a00e40038cf916362c6464d83550696318466781dd08220304530801b00ca031428690128037001c53081b71c4d004e3c787870f221e340018007033e004c13c8cf516362c64675802b003633741518291174e32b400f80450042049430a84850825008602a843b005a43ec041401f974e00c45fa401b99f2001c0cf803906a60d1c6308ccf009205740f040138f1e000c00d801319e9006e092809e8027001c02d800700be06f40d6819f0f1e1e3401c80ad0036007c35a878f195a0bd40d6878f00721e34003819f003e017c056879100261dec011802101be05ec1034023835a1e3c259402199f21f04667401f9afa32141a68d6280372f5c5ca834d1785005e69686cd1a5d003e1da80cb019100364e0801d13c9002e00581f715f5002e5a189fa8013036c07b82c9059e3562001c6ef0ea61d443a380cf000e0034001800b001e1e3c3c887870f5e009403583b5001206ac03680a303b6006c04785170286079a004c025076e0ed4035815f002e00241558a1503c500262a28009038e104200bc007025a024a007c00f0019002e006800b001f015c03e400b800600343a987410ea21d1c067800b000e1e3c3c88787001e01ac00f8bb9002d007e0358007177201ac05585c10a9a196432680070022007c6cb81e90862025c010816103fa008a010c0390b3213040fc401f820a006e01c82370041003e32c864d018a0eb40078d8b1e0a006c15581e91251006e06283ad1e0a17041da80070022057409683071086178c08e86ba801f03141db83b50072001c00b815d001e04b42c3809b005243ac0a280d516ca010c5bd401781260864414400f818a0edc1da8009063600ba001c00d0cb219343a987510e8e033c0058007002200e41528113015e000c3c787910f0e02dc0a8807d018a003c07083bb076200f428b80b3009d003e00380110b3205bc339847d09ce014a001c64d017a015c3da80030e72086c04a8038801b1d4c3a88747019e00e4003801b017a1e443d78067001a15140ac80a3054e010419b80171f2e03cc01383431a55003606787470ea6006c0558067017a03143a08751001600e4003801f001a02bc00780a500de196c6d688c70465003600f80cf0e8e1d4c00d80ab00ce02f43c38791018a031c0058007001a231c014c03904662c745838351162100367f485e50cb617a43a987410ea201bc0848445089200341028a6101dd007e06787470ea6006c055806700161d443a080bd0f221e1c3d7801f0ef603140638039000e1704036800f014a196c084884b001a00a403789ff117a1114224826500663fa453085e901de087c3758a388067031c0038011125a04d432e8033030a41946bf4033807202ec0638107030203d411380b51ada00cc6b940ab8072001c10440a58072001c2f28ee31fd2044a007c12d032a003c27f84c9021206e2033c00b019e1d1c3a887410ea6006c01c8007054a02fc03380a50b823b8c32d844903f1029606787470ea6006c03380390ea2024c41481e90466052c0fc406780720a94012c0071431007e01c80070c52007c15280bf004a019c50c80e680cf00e415280070bd20ce2012c03903f60a9200fcdfd0c5202f4003801f0b22162c0ad82a703f60094020810913fe0884102404183560fa2012c039004a071c04a40258b16164405e8039000e0424224820500da19d408c8d68803f001c5dc8007002200e4089892d015e08fa00dc7530e821d443a380cf0016001c020812b0f6a1e443c3806b003618a403383b7075a007c03680250b820edc1da8039129214fc6d98119081a0a5428b4025860e260a00fc067076e0ed4314806b003e15142c2809b01ce17a4012813f01250096003889e803f019c1d683b7076a001c0f98067075a0edc1da8dfd0c5201ac00380ed1b66039c0af9099013e007c04980250b96145c0698e0c80cf18a40358007002200e41528113125a02bc05881350cda03841d8803d0166027a00dc0410f6a01ac3c3879102561d4c3a087510e8e033c0058007002200e400d85c101c201b408c8067054a044c49680a31dc6196c0b1816f08920ebc029c1bb00a5028e0d781ab054d019e00383b5075a413428b909915de027a00dc0410f6a01ac3c3879102561d4c3a087510e8e033c00580390146)) (q (ReplayFast.packedGroup 5 0xe42d0871111020dc400981f114d21a4476188ad04e6059482d8039148e2a8c7a4839317aa1d2466c40138e66159c2df8233002228cc50f8729121e28a408185af09f2021c82e827b0446018c85a8cee801f0004066400d800202f41f08057012201340f5400b945a19bc04240058002015c4638004801300ec10a4005800a28344ca8001142202f42cf800920ce21fc0e280bd120e03f43998da50d5206ac1f281ff0ace16fc02b80070bc604a450481f310150026399800703ae28344fd869120b62822002c00101221ed2000c039000e0004035800500121ebc0368a13141a280c33a8e950e5a022419588df0ada20e41c785231e8100260028001031a01ac3c680030072001c3d7806d1406076c1c885c103060cac0134005800201ac01c800b0f5e00140078a02800b00243d7800100d61e3401c800d02ca05ec7278004801f0224509400d800e006403680391f2e1a945108a2480130024000806b000e1ebc24c4009800201ac0048a8f13b6007403b8a24801300e400481d50f5e0392004c00d138a02744f24005800e282c5468ab900da0372000c00500021e3c3c387910f1a000c003800f002600540238009045a01d2004c0030f1a1e3c0008005001e004c3c88787002a002404c80e1018a08dc04f80d107c206ac00383c1203a3baa004c04701c2031401c800700120d440798353075a03640ae85dd002e04e4116822b0a7204b200bc09f15ba10b200ac5c1018a00e40038143013e013c00a8875085a068456e4015802a0802009c00f01c2031400287910f1a001c1d7801305f210b4115831b0a72152c0504013875e0ed401c8007054a0be411585390145003e062800500021e3c3c680030466053c0a1800f002e006c00982330286011c0a4814f000e067c17a846300f201ea00dc017001e000411981490286053c11880050f1e1e34001801b003e06b42b3810f0a9601ca00fc039000e00241a880f306a603640ae81990096118c03d87bb0101006e00780010466053c062878d076a006c01c81ad0221006e06283b50002053c002878d007203cc0d482111a61005e00082330286053c11880c5000a1e3c3c387910f1a000c01c80070382393c2b080130f6600fc08785430e62227c079803d044a34d417d8016802700e402380e9076a041c1678d20801f28540004005800a0e7c00280ff00010016000809f029e050c002822d01f100163d9878d0002074c1188e4f0f1e00e400387af007e0014091803503da045c0818a29049605ec0cd8c6c800b27ec50580e314190006062800f21961ecc3d7805d0042003c00d80130006000418d81ad19320bec3668c9c8003) (ReplayFast.packedGroup 4 0x1000a03e4004807c8003002403e8009031a003400280010006024446387b5046a1ccc00390550602084c50f8a4b13fa01dc4e440098002015a003c0010179001600080070022000c01c8005017a00242e081ab03b201b400e8e411d7a0f944da890701fa003c2b3803f023e1ccc39486a9154e002c55c817b1f9a1c2c4a3851f0aa6218c54d8013117a3d2c2be8059015207445814013897e2ac2005c73309f20dfc3e5800b085201840e68166801f002400380050f6201b2005c7a91fed00260008005018e02f40038011001e01a400487b50032159c00981ef0b7a005c519800b006e13e400a8a28802f16f42b38007003201a402b80c7017a004401c81f114d209cc45684f900e22ab400ac5af0f96087403f84d5095e055c2cb813b02a63f9a009c6cb000e006402b8039002616842e488810dba21fc3ab8db9011a28cc48a8911146a00dc3968f111d961a548284013800e0064005805103d9002e00380190072002c5194009800a003c0348001017a00e400387b10e6600fc0048ac3145e16b439481f1034a2a9c82d905515621aa4434886513ea15cc3fc88cb128e1e0410589811571002600180050002015c3998009000e1ec401f856703ae003c0348233017a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27822 : (runProg 6 (evenMask 217) (s27822,get4 s27822 0) p27822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h40 h64 h78 h87 h88 h91 h94 h96 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z663 109),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1755,Z6938,Z1755,Z1755⟩,(R u49 Z2528 49)⟩,⟨⟨Z163,Z3759,Z163,Z163⟩,⟨Z997,Z5617,Z997,Z997⟩,⟨(R u109 Z1936 109),Z7254,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2749⟩,⟨⟨Z309,(R Z4166 u78 78),Z309,Z309⟩,⟨(R u88 (R u87 Z1181 87) 88),Z6218,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2155,Z7407,Z2155,Z2155⟩,Z2942⟩,⟨⟨Z485,Z4616,Z485,Z485⟩,⟨(R u27 Z1364 27),(R Z6715 u16 16),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u109 Z2316 109),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z753,(R (R Z5212 u32 32) u96 96),Z753,Z753⟩,⟨(R u43 Z1801 43),Z6996,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2576 49)⟩,⟨⟨Z186,Z3811,Z186,Z186⟩,⟨(R u88 Z1028 88),(R (R Z5760 u32 32) u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1984,(R Z7307 u16 16),Z1984,Z1984⟩,Z2782⟩,⟨⟨(R u87 Z346 87),Z4246,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u88 Z1239 88),Z6300,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u43 Z2213 43),(R Z7447 u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4774 u32 32) u96 96),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z6772 u16 16),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,(R u45 Z2333 45),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5363 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1862 u40 40),(R (R Z7062 u16 16) u40 40),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2651⟩,⟨⟨(R u65 Z225 65),Z3848,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1077,(R (R (R Z5779 u32 32) u96 96) u112 112),Z1077,Z1077⟩,⟨Z2023,(R Z7329 u16 16),Z2023,Z2023⟩,(R u87 Z2828 87)⟩,⟨⟨(R u88 Z391 88),(R (R Z4515 u32 32) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1307,Z6422,Z1307,Z1307⟩,⟨(R u107 Z2235 107),Z7527,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z589,(R (R (R Z4911 u32 32) u78 78) u96 96),Z589,Z589⟩,⟨Z1518,Z6834,Z1518,Z1518⟩,(R u109 (R u107 Z2421 107) 109),Z3324⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z926,(R (R Z5467 u32 32) u96 96),Z926,Z926⟩,⟨Z1885,(R Z7184 u16 16),Z1885,Z1885⟩,(R u49 Z2687 49)⟩,⟨⟨Z269,Z3884,Z269,Z269⟩,⟨(R u94 Z1129 94),(R Z6038 u16 16),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2088,(R Z7370 u16 16),Z2088,Z2088⟩,(R u128 Z2874 128)⟩,⟨⟨(R u65 Z449 65),(R (R Z4568 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1339 94),(R Z6545 u40 40),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2272 107),(R Z7706 u40 40),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3113 45)⟩,⟨⟨Z611,(R (R Z5014 u32 32) u96 96),Z611,Z611⟩,⟨(R u87 Z1612 87),Z6907,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2509 113),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R (R (R Z5150 u32 32) u78 78) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1770,Z6949,Z1770,Z1770⟩,(R u49 Z2532 49)⟩,⟨⟨Z167,Z3763,Z167,Z167⟩,⟨Z1004,(R (R Z5709 u32 32) u96 96),Z1004,Z1004⟩,⟨Z1962,Z7288,Z1962,Z1962⟩,Z2756⟩,⟨⟨Z328,(R Z4184 u78 78),Z328,Z328⟩,⟨(R u87 Z1186 87),(R Z6242 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2177,Z7415,Z2177,Z2177⟩,Z2963⟩,⟨⟨Z499,(R Z4676 u112 112),Z499,Z499⟩,⟨(R u27 Z1371 27),(R Z6725 u40 40),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u109 Z2320 109),(R u94 Z3191 94)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z775,(R (R Z5269 u32 32) u96 96),Z775,Z775⟩,⟨(R u107 Z1818 107),Z7012,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2602 113)⟩,⟨⟨Z190,Z3823,Z190,Z190⟩,⟨(R u88 Z1033 88),(R (R Z5764 u32 32) u96 96),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1990,(R (R Z7314 u16 16) u40 40),Z1990,Z1990⟩,Z2787⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4329 u32 32) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1254,Z6312,Z1254,Z1254⟩,⟨(R u43 Z2222 43),Z7464,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2997⟩,⟨⟨(R u107 Z542 107),(R (R Z4828 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1490 u30 30),(R Z6776 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 Z2337 45),(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R (R Z5376 u32 32) u96 96),Z883,Z883⟩,⟨Z1869,(R Z7131 u40 40),Z1869,Z1869⟩,(R u124 Z2659 124)⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1101,(R (R Z5785 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2043,(R Z7346 u16 16),Z2043,Z2043⟩,Z2834⟩,⟨⟨(R u88 Z396 88),Z4548,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1315,Z6436,Z1315,Z1315⟩,⟨(R u107 Z2239 107),Z7586,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z593,(R (R Z4942 u32 32) u96 96),Z593,Z593⟩,⟨(R u94 Z1563 94),Z6844,(R u94 Z1563 94),(R u94 Z1563 94)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3328⟩⟩,⟨⟨⟨Z141,Z3688,Z141,Z141⟩,⟨Z931,(R (R Z5472 u32 32) u96 96),Z931,Z931⟩,⟨Z1889,Z7191,Z1889,Z1889⟩,(R u113 Z2708 113)⟩,⟨⟨Z283,(R (R Z4010 u32 32) u96 96),Z283,Z283⟩,⟨(R u94 (R u88 Z1135 88) 94),Z6058,(R u94 (R u88 Z1135 88) 94),(R u94 (R u88 Z1135 88) 94)⟩,⟨(R Z2097 u112 112),(R (R Z7377 u16 16) u40 40),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u88 Z2879 88)⟩,⟨⟨Z465,(R (R (R Z4572 u32 32) u96 96) u112 112),Z465,Z465⟩,⟨(R u94 Z1344 94),Z6554,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u45 Z2299 45),(R Z7742 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z615,(R (R Z5019 u32 32) u96 96),Z615,Z615⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z6919 u16 16),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,(R u113 Z2515 113),Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5155 u32 32) u78 78) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1778,(R Z6965 u40 40),Z1778,Z1778⟩,(R u113 Z2552 113)⟩,⟨⟨Z176,Z3769,Z176,Z176⟩,⟨Z1017,(R (R Z5713 u32 32) u96 96),Z1017,Z1017⟩,⟨(R Z1967 u40 40),(R Z7297 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2764⟩,⟨⟨(R u87 Z334 87),(R (R Z4213 u32 32) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1194 87),(R Z6256 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2201,Z7434,Z2201,Z2201⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z506 u78 78),(R (R Z4741 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1413,(R Z6748 u16 16),Z1413,Z1413⟩,(R u109 Z2324 109),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z5273 u32 32) u96 96),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1833,(R Z7037 u16 16),Z1833,Z1833⟩,(R u113 Z2613 113)⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1051,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1051,Z1051⟩,⟨Z1994,(R Z7318 u16 16),Z1994,Z1994⟩,Z2804⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4340,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1279,Z6342,Z1279,Z1279⟩,⟨(R u107 Z2226 107),(R Z7477 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u107 Z556 107),(R (R Z4861 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 Z1495 94),(R Z6787 u40 40),(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u109 Z2361 109),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z898,(R (R Z5381 u32 32) u96 96),Z898,Z898⟩,⟨Z1876,(R Z7174 u16 16),Z1876,Z1876⟩,(R u124 Z2669 124)⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨(R (R Z1116 u24 24) u30 30),(R Z5965 u16 16),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2048,(R Z7350 u16 16),Z2048,Z2048⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z401,(R (R Z4558 u32 32) u96 96),Z401,Z401⟩,⟨Z1322,Z6494,Z1322,Z1322⟩,⟨(R u43 Z2243 43),Z7593,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z602,Z4982,Z602,Z602⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R Z6870 u40 40),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,(R u49 Z2492 49),Z3352⟩⟩,⟨⟨⟨Z150,Z3719,Z150,Z150⟩,⟨Z936,(R (R Z5608 u32 32) u96 96),Z936,Z936⟩,⟨(R u45 Z1904 45),Z7200,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4083 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,Z6094,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7384 u16 16) u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u88 Z2885 88)⟩,⟨⟨Z471,(R (R Z4576 u32 32) u96 96),Z471,Z471⟩,⟨Z1349,(R Z6606 u40 40),Z1349,Z1349⟩,⟨(R u45 Z2308 45),(R Z7754 u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z622 45),Z5030,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6926 u16 16) u40 40),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2520 113),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),(R Z5168 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,Z6988,Z1782,Z1782⟩,(R u113 Z2556 113)⟩,⟨⟨Z182,Z3794,Z182,Z182⟩,⟨Z1023,(R (R Z5755 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1976,(R Z7302 u16 16),Z1976,Z1976⟩,Z2776⟩,⟨⟨Z341,Z4220,Z341,Z341⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z6278 u16 16),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2205,Z7440,Z2205,Z2205⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z510 u78 78),(R (R Z4763 u78 78) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1453,(R Z6765 u16 16),Z1453,Z1453⟩,(R u109 Z2328 109),Z3211⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5317 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1851,(R Z7057 u16 16),Z1851,Z1851⟩,Z2635⟩,⟨⟨(R u1 Z206 1),Z3842,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1067,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1067,Z1067⟩,⟨(R Z2017 u40 40),(R Z7325 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u88 Z387 88),(R (R Z4431 u32 32) u96 96),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R Z1302 u91 91),Z6406,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2230 107),Z7491,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z579,(R (R Z4866 u32 32) u96 96),Z579,Z579⟩,⟨(R u94 Z1499 94),(R Z6800 u40 40),(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z906,(R (R Z5454 u32 32) u96 96),Z906,Z906⟩,⟨Z1880,(R Z7180 u16 16),Z1880,Z1880⟩,(R u124 Z2674 124)⟩,⟨⟨Z261,Z3880,Z261,Z261⟩,⟨(R u94 (R u88 Z1123 88) 94),Z5990,(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,⟨Z2081,(R (R Z7356 u16 16) u40 40),Z2081,Z2081⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z4564 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z6518,Z1335,Z1335⟩,⟨(R u43 Z2249 43),Z7628,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 Z3102 124)⟩,⟨⟨Z606,Z4989,Z606,Z606⟩,⟨(R u27 Z1584 27),Z6891,(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u49 Z2505 49),Z3372⟩⟩,⟨⟨⟨Z159,Z3737,Z159,Z159⟩,⟨Z989,(R (R (R Z5612 u32 32) u96 96) u112 112),Z989,Z989⟩,⟨(R u109 Z1924 109),Z7244,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2736⟩,⟨⟨(R Z298 u78 78),(R Z4148 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z6178,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7393 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2916⟩,⟨⟨Z477,(R (R Z4584 u32 32) u96 96),Z477,Z477⟩,⟨Z1353,(R Z6658 u40 40),Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z7764,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z634 45),Z5046,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1742,(R Z6930 u16 16),Z1742,Z1742⟩,(R u49 Z2524 49),Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u109 Z664 109),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1756,(R Z6940 u40 40),Z1756,Z1756⟩,(R u49 Z2529 49)⟩,⟨⟨Z164,Z3760,Z164,Z164⟩,⟨Z998,Z5619,Z998,Z998⟩,⟨Z1939,Z7255,Z1939,Z1939⟩,Z2750⟩,⟨⟨Z315,(R Z4168 u78 78),Z315,Z315⟩,⟨(R u88 (R u87 Z1182 87) 88),Z6226,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2171,Z7409,Z2171,Z2171⟩,Z2946⟩,⟨⟨Z488,Z4636,Z488,Z488⟩,⟨(R u27 Z1365 27),Z6716,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u109 Z2317 109),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z772,(R (R Z5237 u32 32) u96 96),Z772,Z772⟩,⟨(R u43 Z1802 43),Z6997,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2579 49)⟩,⟨⟨Z187,Z3813,Z187,Z187⟩,⟨Z1029,(R (R Z5761 u32 32) u96 96),Z1029,Z1029⟩,⟨Z1987,(R Z7309 u16 16),Z1987,Z1987⟩,Z2784⟩,⟨⟨Z348,Z4248,Z348,Z348⟩,⟨(R u88 Z1240 88),Z6306,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u43 Z2214 43),Z7449,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z4789 u32 32) u96 96),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1466,(R (R Z6773 u16 16) u40 40),Z1466,Z1466⟩,(R u45 Z2334 45),Z3237⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5373 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1863 u40 40),(R Z7066 u16 16),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R Z2652 u60 60)⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z5781 u32 32) u96 96) u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2032,(R Z7330 u16 16),Z2032,Z2032⟩,Z2830⟩,⟨⟨(R u88 Z393 88),(R (R Z4516 u32 32) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1309,(R Z6426 u40 40),Z1309,Z1309⟩,⟨(R u107 Z2236 107),Z7529,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R Z590 u16 16),(R Z4913 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u94 Z1550 94),Z6835,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R (R Z2456 u40 40) u64 64),Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z927,(R (R (R Z5468 u32 32) u96 96) u112 112),Z927,Z927⟩,⟨Z1886,(R Z7185 u16 16),Z1886,Z1886⟩,(R u49 Z2688 49)⟩,⟨⟨Z270,Z3885,Z270,Z270⟩,⟨(R u94 (R u88 Z1132 88) 94),Z6044,(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,⟨Z2091,(R Z7373 u16 16),Z2091,Z2091⟩,(R u128 (R u88 Z2875 88) 128)⟩,⟨⟨Z455,(R (R (R Z4569 u32 32) u96 96) u112 112),Z455,Z455⟩,⟨(R u94 Z1340 94),(R Z6546 u40 40),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7714,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u45 Z3115 45)⟩,⟨⟨Z612,(R (R Z5015 u32 32) u96 96),Z612,Z612⟩,⟨(R u87 Z1613 87),Z6913,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2511 113),Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5151 u32 32) u78 78) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1772,Z6960,Z1772,Z1772⟩,(R u113 Z2549 113)⟩,⟨⟨Z172,Z3764,Z172,Z172⟩,⟨Z1005,(R (R Z5710 u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z1964 u40 40),(R Z7293 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2757⟩,⟨⟨Z330,(R Z4188 u78 78),Z330,Z330⟩,⟨(R u87 Z1190 87),(R Z6244 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2178,(R Z7417 u40 40),Z2178,Z2178⟩,Z2965⟩,⟨⟨Z500,(R Z4704 u112 112),Z500,Z500⟩,⟨(R u27 Z1372 27),Z6727,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u109 Z2321 109),(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R (R Z5270 u32 32) u96 96),Z776,Z776⟩,⟨(R u107 Z1819 107),(R Z7023 u40 40),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2603 113)⟩,⟨⟨Z191,Z3826,Z191,Z191⟩,⟨(R u88 Z1034 88),(R (R Z5766 u32 32) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1991,(R Z7315 u16 16),Z1991,Z1991⟩,Z2793⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4330 u32 32) u96 96),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u27 Z1255 27),(R Z6326 u40 40),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u43 Z2223 43),Z7466,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2999⟩,⟨⟨(R u107 Z545 107),(R (R Z4849 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1491 u30 30),(R Z6777 u16 16),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 Z2338 45),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,(R (R (R Z5377 u32 32) u96 96) u112 112),Z894,Z894⟩,⟨Z1870,(R Z7159 u40 40),Z1870,Z1870⟩,(R u124 Z2662 124)⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,(R (R Z5788 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2044,(R (R Z7347 u16 16) u40 40),Z2044,Z2044⟩,Z2840⟩,⟨⟨Z397,(R (R Z4554 u32 32) u96 96),Z397,Z397⟩,⟨Z1316,Z6438,Z1316,Z1316⟩,⟨(R u107 Z2240 107),Z7590,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3092 124)⟩,⟨⟨Z594,Z4946,Z594,Z594⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R Z6857 u40 40),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3337⟩⟩,⟨⟨⟨Z147,Z3708,Z147,Z147⟩,⟨Z932,Z5475,Z932,Z932⟩,⟨Z1890,Z7192,Z1890,Z1890⟩,(R u113 Z2714 113)⟩,⟨⟨Z286,(R (R Z4012 u32 32) u96 96),Z286,Z286⟩,⟨(R u94 (R u88 Z1136 88) 94),Z6062,(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,⟨(R Z2099 u112 112),(R Z7379 u16 16),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R u128 (R u88 Z2881 88) 128)⟩,⟨⟨Z466,(R (R Z4573 u32 32) u96 96),Z466,Z466⟩,⟨(R u94 Z1345 94),Z6556,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u45 Z2300 45),Z7746,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z616,(R (R Z5020 u32 32) u96 96),Z616,Z616⟩,⟨Z1678,(R Z6921 u16 16),Z1678,Z1678⟩,(R u113 Z2516 113),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R (R (R Z5156 u32 32) u78 78) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,Z6966,Z1779,Z1779⟩,(R u113 Z2553 113)⟩,⟨⟨Z178,Z3773,Z178,Z178⟩,⟨(R u88 Z1020 88),(R (R Z5715 u32 32) u96 96),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1968,(R Z7299 u16 16),Z1968,Z1968⟩,Z2769⟩,⟨⟨Z335,(R (R Z4214 u32 32) u96 96),Z335,Z335⟩,⟨(R u87 Z1200 87),(R Z6266 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2202,Z7437,Z2202,Z2202⟩,Z2971⟩,⟨⟨(R Z507 u78 78),Z4745,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1415 27),(R Z6758 u40 40),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u109 Z2325 109),(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5275 u32 32) u96 96),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1837,(R Z7053 u16 16),Z1837,Z1837⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1063 u23 23),(R (R Z5770 u32 32) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1995,(R Z7321 u16 16),Z1995,Z1995⟩,Z2816⟩,⟨⟨(R u88 Z382 88),Z4356,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1286,Z6344,Z1286,Z1286⟩,⟨(R u107 Z2227 107),Z7479,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z559 u91 91),(R (R Z4862 u32 32) u96 96),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u94 Z1496 94),Z6789,(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u109 Z2363 109),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z899,Z5384,Z899,Z899⟩,⟨Z1877,(R Z7175 u16 16),Z1877,Z1877⟩,(R u124 Z2671 124)⟩,⟨⟨Z251,Z3877,Z251,Z251⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z5967 u16 16),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2076,(R Z7351 u16 16),Z2076,Z2076⟩,(R (R Z2863 u24 24) u40 40)⟩,⟨⟨Z406,(R (R Z4559 u32 32) u96 96),Z406,Z406⟩,⟨Z1323,Z6496,Z1323,Z1323⟩,⟨(R u43 Z2244 43),Z7595,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z603,Z4983,Z603,Z603⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z6871 u40 40),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,(R u49 Z2493 49),Z3353⟩⟩,⟨⟨⟨Z152,Z3722,Z152,Z152⟩,⟨(R Z959 u23 23),(R (R Z5609 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1905 45),Z7217,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4084 u32 32) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1141 94),Z6118,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7386 u16 16) u40 40),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u128 (R u88 Z2886 88) 128)⟩,⟨⟨Z472,(R (R Z4581 u32 32) u96 96),Z472,Z472⟩,⟨(R u94 Z1350 94),(R Z6630 u40 40),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u45 Z2309 45),(R Z7755 u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z625 45),Z5036,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6927 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2521 113),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z750,(R Z5179 u78 78),Z750,Z750⟩,⟨Z1784,Z6990,Z1784,Z1784⟩,(R u113 Z2557 113)⟩,⟨⟨Z183,Z3799,Z183,Z183⟩,⟨Z1025,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1025,Z1025⟩,⟨Z1979,(R Z7303 u16 16),Z1979,Z1979⟩,Z2778⟩,⟨⟨(R u87 Z342 87),Z4224,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z6280 u16 16),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2206,Z7441,Z2206,Z2206⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z511 u78 78),(R Z4764 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 Z1454 124),(R Z6766 u16 16),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u45 Z2330 45),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5342 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,(R Z7058 u16 16),Z1853,Z1853⟩,Z2647⟩,⟨⟨(R u1 Z207 1),Z3843,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1068 u23 23),(R (R Z5775 u32 32) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2018 u40 40),(R (R Z7326 u16 16) u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u87 Z2822 87)⟩,⟨⟨Z388,(R (R Z4432 u32 32) u96 96),Z388,Z388⟩,⟨(R Z1304 u91 91),Z6410,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2232 107),Z7512,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R Z586 u16 16),(R (R Z4867 u32 32) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u94 Z1500 94),Z6808,(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z907,(R (R Z5464 u32 32) u96 96),Z907,Z907⟩,⟨Z1882,(R Z7181 u16 16),Z1882,Z1882⟩,Z2677⟩,⟨⟨Z262,Z3881,Z262,Z262⟩,⟨(R u88 Z1124 88),(R Z6006 u40 40),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2082,(R Z7357 u16 16),Z2082,Z2082⟩,Z2867⟩,⟨⟨(R u65 Z437 65),(R (R Z4565 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1336,Z6526,Z1336,Z1336⟩,⟨(R u43 Z2251 43),Z7689,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩,⟨⟨Z607,(R (R Z5002 u32 32) u96 96),Z607,Z607⟩,⟨(R u27 Z1585 27),Z6897,(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2506 113),Z3375⟩⟩,⟨⟨⟨Z160,Z3739,Z160,Z160⟩,⟨Z991,(R (R Z5613 u32 32) u96 96),Z991,Z991⟩,⟨(R u109 Z1925 109),Z7246,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2742⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4150 u32 32) u78 78) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z6182,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7398,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z478,(R (R Z4586 u32 32) u96 96),Z478,Z478⟩,⟨Z1357,(R Z6660 u40 40),Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R Z7806 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3158⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1745,Z6932,Z1745,Z1745⟩,(R u49 Z2525 49),Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),(R (R (R Z5148 u32 32) u78 78) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1768,Z6941,Z1768,Z1768⟩,(R u49 Z2530 49)⟩,⟨⟨Z165,Z3761,Z165,Z165⟩,⟨Z999,(R Z5638 u112 112),Z999,Z999⟩,⟨Z1943,Z7274,Z1943,Z1943⟩,Z2751⟩,⟨⟨Z318,(R (R Z4172 u78 78) u112 112),Z318,Z318⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z6234 u16 16),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2175,Z7412,Z2175,Z2175⟩,Z2952⟩,⟨⟨Z489,Z4644,Z489,Z489⟩,⟨(R u27 Z1366 27),Z6718,(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R u109 Z2318 109),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨Z35,Z3506,Z35,Z35⟩,⟨Z773,(R (R Z5258 u32 32) u96 96),Z773,Z773⟩,⟨(R u43 Z1804 43),Z6998,(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u49 Z2587 49)⟩,⟨⟨Z188,Z3816,Z188,Z188⟩,⟨Z1031,(R (R Z5762 u32 32) u96 96),Z1031,Z1031⟩,⟨Z1988,(R Z7310 u16 16),Z1988,Z1988⟩,Z2785⟩,⟨⟨Z353,Z4252,Z353,Z353⟩,⟨(R u88 Z1243 88),Z6308,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u43 Z2216 43),Z7451,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4793,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1477,(R Z6774 u16 16),Z1477,Z1477⟩,(R u45 Z2335 45),(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5374 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,Z7071,Z1866,Z1866⟩,(R Z2653 u60 60)⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1093,Z1093⟩,⟨Z2034,(R Z7343 u16 16),Z2034,Z2034⟩,(R u87 Z2831 87)⟩,⟨⟨Z394,Z4524,Z394,Z394⟩,⟨Z1310,Z6430,Z1310,Z1310⟩,⟨(R u107 Z2237 107),Z7578,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z591 u16 16),(R (R Z4927 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u94 Z1552 94),Z6837,(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R (R Z2457 u16 16) u40 40),Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z929,(R (R Z5469 u32 32) u96 96),Z929,Z929⟩,⟨Z1887,(R Z7186 u16 16),Z1887,Z1887⟩,(R u49 Z2694 49)⟩,⟨⟨Z272,Z3886,Z272,Z272⟩,⟨(R u88 Z1133 88),Z6050,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2094,(R Z7374 u16 16),Z2094,Z2094⟩,(R u88 Z2876 88)⟩,⟨⟨Z459,(R (R (R Z4570 u32 32) u96 96) u112 112),Z459,Z459⟩,⟨Z1342,(R Z6548 u40 40),Z1342,Z1342⟩,⟨(R u107 Z2277 107),(R Z7721 u40 40),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z613,(R (R (R Z5016 u32 32) u96 96) u112 112),Z613,Z613⟩,⟨Z1614,(R Z6917 u16 16),Z1614,Z1614⟩,(R u113 Z2512 113),Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1774,Z6961,Z1774,Z1774⟩,(R u113 Z2550 113)⟩,⟨⟨Z174,Z3765,Z174,Z174⟩,⟨Z1009,(R (R Z5711 u32 32) u96 96),Z1009,Z1009⟩,⟨(R Z1965 u40 40),(R Z7294 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2759⟩,⟨⟨Z331,Z4196,Z331,Z331⟩,⟨(R u87 Z1192 87),(R Z6250 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2196,Z7418,Z2196,Z2196⟩,(R Z2968 u60 60)⟩,⟨⟨Z501,Z4716,Z501,Z501⟩,⟨(R u27 Z1373 27),(R Z6732 u16 16),(R u27 Z1373 27),(R u27 Z1373 27)⟩,(R u109 Z2322 109),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,(R (R Z5271 u32 32) u96 96),Z808,Z808⟩,⟨(R u107 Z1827 107),(R Z7024 u40 40),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2604 113)⟩,⟨⟨Z192,Z3827,Z192,Z192⟩,⟨Z1039,(R (R Z5767 u32 32) u96 96),Z1039,Z1039⟩,⟨Z1992,(R Z7316 u16 16),Z1992,Z1992⟩,Z2795⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4331 u32 32) u96 96),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u27 Z1266 27),(R Z6328 u40 40),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u43 Z2224 43),(R Z7475 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u107 Z547 107),(R (R Z4859 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 Z1493 94),Z6780,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u45 Z2339 45),Z3263⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z895,(R (R Z5378 u32 32) u96 96),Z895,Z895⟩,⟨Z1873,(R Z7160 u40 40),Z1873,Z1873⟩,(R u124 Z2663 124)⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1105,Z5790,Z1105,Z1105⟩,⟨Z2046,(R Z7348 u16 16),Z2046,Z2046⟩,Z2841⟩,⟨⟨(R u88 Z398 88),(R (R Z4556 u32 32) u96 96),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1317,Z6442,Z1317,Z1317⟩,⟨(R u107 Z2241 107),(R Z7591 u40 40),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3093 124)⟩,⟨⟨Z596,(R (R Z4956 u32 32) u96 96),Z596,Z596⟩,⟨(R (R u94 Z1567 94) u96 96),(R Z6863 u40 40),(R (R u94 Z1567 94) u96 96),(R (R u94 Z1567 94) u96 96)⟩,(R u49 Z2490 49),Z3339⟩⟩,⟨⟨⟨Z148,Z3710,Z148,Z148⟩,⟨Z933,Z5482,Z933,Z933⟩,⟨(R u45 Z1892 45),(R Z7196 u40 40),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2718 113)⟩,⟨⟨Z289,(R (R Z4081 u32 32) u96 96),Z289,Z289⟩,⟨(R u94 Z1138 94),(R Z6078 u40 40),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2100 u112 112),(R Z7381 u16 16),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u88 Z2882 88)⟩,⟨⟨Z469,(R (R Z4574 u32 32) u96 96),Z469,Z469⟩,⟨(R u94 Z1346 94),Z6562,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u45 Z2301 45),(R Z7748 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z617,Z5021,Z617,Z617⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6922 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2517 113),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),(R Z5159 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,Z6969,Z1780,Z1780⟩,(R u113 Z2554 113)⟩,⟨⟨Z180,Z3774,Z180,Z180⟩,⟨(R u88 Z1021 88),(R (R Z5716 u32 32) u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1969 u40 40),(R Z7300 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2772⟩,⟨⟨(R u87 Z336 87),(R (R Z4215 u32 32) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z6268 u16 16),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2203,(R Z7438 u40 40),Z2203,Z2203⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4758 u32 32) u78 78) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1416 27),Z6760,(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u109 Z2326 109),(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z5276 u32 32) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1840,(R Z7054 u16 16),Z1840,Z1840⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1064 u23 23),(R (R Z5772 u32 32) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2008,(R Z7322 u16 16),Z2008,Z2008⟩,(R u87 Z2817 87)⟩,⟨⟨Z384,(R (R Z4429 u32 32) u96 96),Z384,Z384⟩,⟨Z1287,Z6350,Z1287,Z1287⟩,⟨(R u107 Z2228 107),Z7481,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z565,(R (R (R Z4863 u32 32) u96 96) u112 112),Z565,Z565⟩,⟨(R u94 Z1497 94),Z6791,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u45 (R u43 Z2383 43) 45),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z904,Z5391,Z904,Z904⟩,⟨Z1878,(R Z7177 u16 16),Z1878,Z1878⟩,(R u124 Z2672 124)⟩,⟨⟨Z256,Z3878,Z256,Z256⟩,⟨(R (R Z1121 u24 24) u30 30),Z5978,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2078,(R Z7354 u16 16),Z2078,Z2078⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z4560 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z6506,Z1327,Z1327⟩,⟨(R u43 Z2246 43),Z7608,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z604,Z4985,Z604,Z604⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),(R Z6872 u40 40),(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,(R u49 Z2495 49),Z3357⟩⟩,⟨⟨⟨Z154,Z3733,Z154,Z154⟩,⟨(R u87 Z968 87),(R (R Z5610 u32 32) u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1913,Z7238,Z1913,Z1913⟩,Z2731⟩,⟨⟨Z296,Z4116,Z296,Z296⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z6170 u16 16),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7388 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2893⟩,⟨⟨Z475,(R (R Z4582 u32 32) u96 96),Z475,Z475⟩,⟨(R u94 Z1351 94),Z6638,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u45 Z2310 45),(R Z7757 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z627 45),Z5043,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6928 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2522,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z751,(R Z5189 u78 78),Z751,Z751⟩,⟨(R u43 Z1789 43),Z6994,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2558 113)⟩,⟨⟨Z184,Z3800,Z184,Z184⟩,⟨(R u88 Z1026 88),(R (R Z5757 u32 32) u96 96),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1981,(R Z7304 u16 16),Z1981,Z1981⟩,Z2780⟩,⟨⟨(R u87 Z343 87),Z4232,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z6288 u16 16),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u43 Z2210 43),Z7442,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u124 Z2984 124)⟩,⟨⟨Z512,(R Z4766 u78 78),Z512,Z512⟩,⟨(R u124 Z1455 124),(R Z6768 u16 16),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 Z2331 45),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5344,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1858 u40 40),(R Z7060 u16 16),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R Z2649 u60 60)⟩,⟨⟨(R u1 Z213 1),Z3845,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1070 87),(R (R Z5777 u32 32) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z2020 u40 40),(R Z7327 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u87 Z2823 87)⟩,⟨⟨(R u88 Z389 88),(R (R Z4513 u32 32) u96 96),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1305,Z6412,Z1305,Z1305⟩,⟨(R u107 Z2233 107),Z7517,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z587 u16 16),Z4870,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u94 Z1501 94),(R Z6812 u40 40),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z908,(R (R Z5465 u32 32) u96 96),Z908,Z908⟩,⟨Z1883,(R (R Z7182 u16 16) u40 40),Z1883,Z1883⟩,Z2681⟩,⟨⟨Z263,Z3882,Z263,Z263⟩,⟨(R u94 Z1126 94),(R Z6008 u40 40),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2085,(R Z7358 u16 16),Z2085,Z2085⟩,(R u88 Z2870 88)⟩,⟨⟨(R u65 Z440 65),(R (R Z4566 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,Z6528,Z1337,Z1337⟩,⟨(R u107 Z2270 107),Z7693,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z608,(R (R Z5012 u32 32) u96 96),Z608,Z608⟩,⟨Z1588,(R Z6901 u16 16),Z1588,Z1588⟩,(R u113 Z2507 113),Z3378⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨Z992,(R (R Z5615 u32 32) u96 96),Z992,Z992⟩,⟨(R u109 Z1930 109),(R Z7251 u40 40),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2743⟩,⟨⟨Z300,(R (R (R Z4152 u32 32) u78 78) u96 96),Z300,Z300⟩,⟨(R u88 (R u87 Z1179 87) 88),Z6194,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7400,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z483,(R (R Z4588 u32 32) u96 96),Z483,Z483⟩,⟨(R u27 Z1361 27),Z6694,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2314 109),Z7828,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5078 u32 32) u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1746,Z6935,Z1746,Z1746⟩,(R u49 Z2526 49),Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3462,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5149 u32 32) u78 78) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1769,Z6944,Z1769,Z1769⟩,(R u49 Z2531 49)⟩,⟨⟨Z166,Z3762,Z166,Z166⟩,⟨Z1003,(R (R Z5708 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1953,(R Z7281 u40 40),Z1953,Z1953⟩,Z2754⟩,⟨⟨(R Z326 u23 23),(R Z4176 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z6236 u16 16),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2176,Z7413,Z2176,Z2176⟩,Z2953⟩,⟨⟨Z495,Z4648,Z495,Z495⟩,⟨(R u27 Z1367 27),Z6721,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u109 Z2319 109),(R u128 (R u94 Z3188 94) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,(R (R Z5268 u32 32) u96 96),Z774,Z774⟩,⟨(R u107 Z1815 107),Z6999,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2588 49)⟩,⟨⟨Z189,Z3817,Z189,Z189⟩,⟨(R u88 Z1032 88),(R (R (R Z5763 u32 32) u96 96) u112 112),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1989,(R Z7313 u16 16),Z1989,Z1989⟩,Z2786⟩,⟨⟨Z354,(R (R Z4276 u32 32) u96 96),Z354,Z354⟩,⟨(R (R u88 Z1253 88) u96 96),Z6310,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u43 Z2219 43),(R Z7462 u40 40),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2991⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4803 u32 32) u96 96),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1489 u30 30),(R Z6775 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 Z2336 45),(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5375 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,Z7097,Z1867,Z1867⟩,(R Z2654 u60 60)⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R (R Z5784 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2041,(R Z7345 u16 16),Z2041,Z2041⟩,(R u87 Z2833 87)⟩,⟨⟨(R u88 Z395 88),Z4540,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1311,Z6434,Z1311,Z1311⟩,⟨(R u107 Z2238 107),Z7584,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z592,Z4939,Z592,Z592⟩,⟨(R u94 Z1554 94),(R Z6842 u40 40),(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R (R Z2458 u16 16) u64 64),Z3327⟩⟩,⟨⟨⟨Z139,Z3686,Z139,Z139⟩,⟨Z930,(R (R Z5471 u32 32) u96 96),Z930,Z930⟩,⟨Z1888,Z7189,Z1888,Z1888⟩,(R u49 Z2700 49)⟩,⟨⟨Z277,(R (R Z3934 u32 32) u96 96),Z277,Z277⟩,⟨(R u88 Z1134 88),Z6052,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2096 u112 112),(R Z7375 u16 16),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u128 Z2877 128)⟩,⟨⟨Z460,(R (R (R Z4571 u32 32) u96 96) u112 112),Z460,Z460⟩,⟨Z1343,Z6550,Z1343,Z1343⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7728,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u45 Z3124 45)⟩,⟨⟨Z614,(R (R Z5017 u32 32) u96 96),Z614,Z614⟩,⟨(R u87 Z1618 87),(R Z6918 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2513 113),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z696 u30 30),(R (R (R Z5153 u32 32) u78 78) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1775,Z6963,Z1775,Z1775⟩,(R u113 Z2551 113)⟩,⟨⟨Z175,Z3767,Z175,Z175⟩,⟨(R u88 Z1016 88),(R (R (R Z5712 u32 32) u96 96) u112 112),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1966 u40 40),(R Z7296 u16 16),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2763⟩,⟨⟨Z333,Z4212,Z333,Z333⟩,⟨(R u87 Z1193 87),(R Z6252 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2199,Z7421,Z2199,Z2199⟩,(R Z2969 u60 60)⟩,⟨⟨Z505,(R Z4733 u78 78),Z505,Z505⟩,⟨(R u27 Z1383 27),(R Z6742 u40 40),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u109 Z2323 109),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R (R Z5272 u32 32) u96 96) u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u107 Z1828 107),Z7032,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2605 113)⟩,⟨⟨Z193,Z3828,Z193,Z193⟩,⟨Z1042,(R (R Z5768 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1993,(R Z7317 u16 16),Z1993,Z1993⟩,Z2801⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4332 u32 32) u96 96),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u27 Z1267 27),Z6336,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u43 Z2225 43),(R Z7476 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨(R u107 Z551 107),(R (R Z4860 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 Z1494 94),Z6782,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u109 Z2360 109),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨Z896,(R (R Z5380 u32 32) u96 96),Z896,Z896⟩,⟨Z1875,(R Z7173 u16 16),Z1875,Z1875⟩,(R u124 Z2668 124)⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1114,Z5862,Z1114,Z1114⟩,⟨Z2047,(R Z7349 u16 16),Z2047,Z2047⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u88 Z399 88),(R (R Z4557 u32 32) u96 96),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1321,Z6444,Z1321,Z1321⟩,⟨Z2242,Z7592,Z2242,Z2242⟩,(R u124 Z3094 124)⟩,⟨⟨Z599,(R (R Z4981 u32 32) u96 96),Z599,Z599⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),(R Z6869 u40 40),(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,(R u49 Z2491 49),Z3351⟩⟩,⟨⟨⟨Z149,Z3716,Z149,Z149⟩,⟨Z934,(R (R Z5598 u32 32) u96 96),Z934,Z934⟩,⟨(R u45 Z1899 45),Z7198,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z292,(R (R Z4082 u32 32) u96 96),Z292,Z292⟩,⟨(R u94 Z1139 94),Z6088,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2101 u112 112),(R (R Z7383 u16 16) u40 40),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u128 (R u88 Z2884 88) 128)⟩,⟨⟨Z470,(R (R Z4575 u32 32) u96 96),Z470,Z470⟩,⟨Z1347,Z6564,Z1347,Z1347⟩,⟨(R u45 Z2306 45),Z7750,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z618,Z5023,Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6925 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2518 113),Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R Z5166 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,Z6982,Z1781,Z1781⟩,(R u113 Z2555 113)⟩,⟨⟨Z181,Z3793,Z181,Z181⟩,⟨(R u88 Z1022 88),(R (R Z5753 u32 32) u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1973,(R (R Z7301 u16 16) u40 40),Z1973,Z1973⟩,Z2774⟩,⟨⟨(R u87 Z340 87),(R (R Z4216 u32 32) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z6270 u16 16) u40 40),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2204,Z7439,Z2204,Z2204⟩,(R u124 Z2973 124)⟩,⟨⟨Z509,(R Z4760 u78 78),Z509,Z509⟩,⟨(R u27 Z1421 27),(R Z6764 u16 16),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u109 Z2327 109),(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z5302,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1841,(R Z7055 u16 16),Z1841,Z1841⟩,Z2628⟩,⟨⟨(R u1 Z201 1),Z3837,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1065 u23 23),(R (R Z5773 u32 32) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2012,(R Z7324 u16 16),Z2012,Z2012⟩,Z2819⟩,⟨⟨(R u88 Z385 88),(R (R Z4430 u32 32) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1301 u91 91),(R Z6378 u40 40),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2229 107),Z7484,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z568,(R (R Z4864 u32 32) u96 96),Z568,Z568⟩,⟨(R u94 Z1498 94),Z6795,(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z905,(R (R Z5433 u32 32) u96 96),Z905,Z905⟩,⟨Z1879,(R Z7178 u16 16),Z1879,Z1879⟩,Z2673⟩,⟨⟨Z258,Z3879,Z258,Z258⟩,⟨(R u88 Z1122 88),Z5986,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2079,(R Z7355 u16 16),Z2079,Z2079⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z429,(R (R Z4562 u32 32) u96 96),Z429,Z429⟩,⟨(R u94 Z1334 94),Z6514,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u43 Z2247 43),(R Z7619 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 Z3098 124)⟩,⟨⟨Z605,Z4987,Z605,Z605⟩,⟨Z1572,Z6879,Z1572,Z1572⟩,(R u49 Z2496 49),Z3359⟩⟩,⟨⟨⟨Z158,Z3735,Z158,Z158⟩,⟨(R Z986 u91 91),(R (R Z5611 u32 32) u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1918 109),(R Z7242 u40 40),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2734⟩,⟨⟨(R Z297 u78 78),(R Z4124 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z6172 u16 16),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7390 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨Z476,(R (R Z4583 u32 32) u96 96),Z476,Z476⟩,⟨(R u94 Z1352 94),Z6646,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u45 Z2311 45),Z7759,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z628 45),Z5045,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,(R Z6929 u16 16),Z1731,Z1731⟩,(R u49 Z2523 49),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z752,(R (R Z5198 u32 32) u96 96),Z752,Z752⟩,⟨(R u43 Z1792 43),(R Z6995 u40 40),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2575⟩,⟨⟨Z185,Z3810,Z185,Z185⟩,⟨(R u88 Z1027 88),(R (R Z5759 u32 32) u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1982,(R Z7305 u16 16),Z1982,Z1982⟩,Z2781⟩,⟨⟨Z344,Z4240,Z344,Z344⟩,⟨(R u88 (R u87 Z1237 87) 88),Z6298,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u43 Z2212 43),Z7445,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u43 Z519 43),(R Z4767 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1459 124),(R Z6769 u16 16),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u45 Z2332 45),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5346,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1859 u40 40),(R Z7061 u16 16),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R Z2650 u60 60)⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1071 87),(R (R Z5778 u32 32) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2021 u40 40),(R Z7328 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2827⟩,⟨⟨Z390,(R (R Z4514 u32 32) u96 96),Z390,Z390⟩,⟨(R Z1306 u91 91),Z6418,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2234 107),(R Z7525 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z588 u16 16),Z4879,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,(R Z6833 u40 40),Z1503,Z1503⟩,(R u109 (R u107 Z2420 107) 109),Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z920,(R (R Z5466 u32 32) u96 96),Z920,Z920⟩,⟨Z1884,(R Z7183 u16 16),Z1884,Z1884⟩,(R u49 Z2682 49)⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨Z1127,Z6034,Z1127,Z1127⟩,⟨Z2087,(R Z7360 u16 16),Z2087,Z2087⟩,(R u88 Z2873 88)⟩,⟨⟨(R u65 Z446 65),(R (R Z4567 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1338 94),Z6542,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7695,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u45 Z3111 45)⟩,⟨⟨Z609,(R (R Z5013 u32 32) u96 96),Z609,Z609⟩,⟨(R u27 Z1591 27),Z6902,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2508 113),Z3380⟩⟩,⟨⟨⟨Z162,Z3758,Z162,Z162⟩,⟨Z993,(R (R Z5616 u32 32) u96 96),Z993,Z993⟩,⟨(R u109 Z1931 109),Z7253,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2748⟩,⟨⟨Z307,(R Z4156 u78 78),Z307,Z307⟩,⟨(R u88 (R u87 Z1180 87) 88),Z6206,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7401,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z484,Z4600,Z484,Z484⟩,⟨(R u27 Z1362 27),Z6696,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u109 Z2315 109),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1754,Z6936,Z1754,Z1754⟩,(R u49 Z2527 49),Z3455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27822 ok27822)
